module

public import Core.Trusted.Platform.S.System
public import Core.Trusted.Platform.S.Contract

/-
  The program rules: for each form of the language a template, a short list of S instructions, each with
  the mark of what it realises, whose jump targets count from the template's own start. A program is
  translated by laying the templates of its forms one after the other and moving each template's targets by
  its offset. Every statement about S is a statement about the code these rules produce from a program, with
  the declarations and the host contract the trusted base reads from the program text, never about an image
  given otherwise, under every operating system that keeps that contract. The forms and their templates are
  the rules of M0. The split into forms is M0's choice and may be coarse (a whole program can be one form)
  only where no entry begins inside it: a declared entry line must be a form-start line (`EntryBound`), so
  the partition cuts at every entry line. Apart from that the image is tied to the program by `SRealises`
  (the exchanges and the marked operations of every run) and by the legs over S, never by the shape of the
  forms.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- An instruction with its jump target moved by `off`. -/
def SInstr.reloc (off : Nat) : SInstr → SInstr
  | .jmp t => .jmp (t + off)
  | .jcc cc t => .jcc cc (t + off)
  | i => i

/-- The rules of the translation to S over the forms of the language: pieces of the program text. -/
structure Rules where
  /-- The forms of a program text, in order: pieces of the text, which together make it up (`Rules.Splits`). -/
  forms : String → List String
  /-- The template of a form: its instructions with their marks, jump targets counted from its start, a
      function of the form's text. -/
  template : String → List (SInstr × Option SOp)

/-- The forms of the rules make up the program text `p`, one after the other: every piece of code comes from a
    piece of the text, and the line a form begins at is a line of the text. -/
def Rules.Splits (R : Rules) (p : String) : Prop := String.join (R.forms p) = p

/-- The templates of a list of forms laid one after the other from `off`, each moved by its offset. -/
def layout (template : String → List (SInstr × Option SOp)) : Nat → List String → List (SInstr × Option SOp)
  | _, [] => []
  | off, f :: rest =>
    (template f).map (fun p => (p.1.reloc off, p.2)) ++ layout template (off + (template f).length) rest

/-- The code the rules produce from a program text, starting at address `0`. -/
def Rules.code (R : Rules) (p : String) : List (SInstr × Option SOp) :=
  layout R.template 0 (R.forms p)

/-- Each form of the text from the line `line` and the address `off` on, with the line it begins at and the
    address its code begins at. -/
def formStarts (template : String → List (SInstr × Option SOp)) : Nat → Nat → List String → List (Nat × Nat)
  | _, _, [] => []
  | line, off, f :: rest => (line, off) ::
      formStarts template (line + (f.toList.filter (· == '\n')).length) (off + (template f).length) rest

/-- The lines of `p` at which its forms begin, under the rules' partition of the text. -/
def Rules.formStartLines (R : Rules) (p : String) : List Nat :=
  (formStarts R.template 0 0 (R.forms p)).map Prod.fst

/-- The context whose thread starts at the address `a.1` of the code of `p` with the number `a.2`, under the families
    the text declares (first context, line, how many): the `a.2`-th of a family (none beyond it), a declared
    context at the address of the code of the first form that begins at its line, and context `0` at address `0` where
    no declared entry matches it (the first thread of every start begins there, whatever entry context `0` declares).
    The rules choose the code, never which context it belongs to. -/
def Rules.ctxOf (R : Rules) (p : String) (entries : List (Nat × Nat × Nat)) (a : Nat × Nat) : Option Nat :=
  match (entries.find? fun e => ((formStarts R.template 0 0 (R.forms p)).find? fun f => f.1 == e.2.1).map Prod.snd ==
      some a.1) with
  | some (c, _, n) => if n = 1 then some c else if a.2 < n then some (c + a.2) else none
  | none => if a.1 = 0 then some 0 else none

/-- The image of a program text under the rules, with the declarations `d` and the host contract `c` (its classification
    of system calls, and what the loader maps with the image) the trusted base read from it. -/
def Rules.image (R : Rules) (p : String) (d : SDecl) (c : OsContract) : SImage where
  code a := ((R.code p)[a]?).map Prod.fst
  ann a := ((R.code p)[a]?).bind Prod.snd
  decl := d
  io := c.io
  loaded := c.loaded
  zeroesMaps := c.zeroesMaps
  clock := c.clock

/-- The statements about the code of one program on S, under every operating system that keeps the host contract `c`
    and on the hardware `hw`, one of those `hwOk` admits: within the declared fault envelope every run keeps every
    guarantee and every statement below on runs binds; the code
    is noninterferent at every level on hardware without memory faults (both as on A and B), without and with time and
    in probability, keeps its probabilistic guarantees, is deterministic where declared, sequentially consistent without
    plain atomic stores, portable across store-buffer depths, makes progress and keeps its shares under a fair
    scheduler, can always go on, refines the ideal run, makes only system calls the contract classifies and masks its
    declared faults. The contract backs persistently exactly the durable range the image declares, so the answers a
    crash keeps are those of the durable contents. -/
def ImageKept (img : SImage) (c : OsContract) (hwOk : SHw → Prop) (hw : SHw) : Prop :=
  (∀ x, c.persistent x = Taint.inDurable img x) ∧
  ∀ os, OsOk c os →
    (∀ tr s, SRun img os hw (SState.start os) tr s → OutsideKeeps tr img hw hw.confined →
      InEnvelope img tr → Guarantees tr img hw s ∧ Guarantees2 tr img hw) ∧
    (hw.faults = false → ∀ ℓ, Secure img os hw ℓ false ∧ Secure img os hw ℓ true ∧ ProbSecure img os { hw with freeTold
      := img.reveals } ℓ) ∧
    ProbGuaranteesS img os hw ∧ (∀ os' hw', OsOk c os' → hwOk hw' → Deterministic img os os' hw hw') ∧
    SeqConsistent img os hw ∧ Portable img os hw ∧
    Progresses img os hw ∧ SharesKept img os hw ∧ Continues img os hw ∧ RefinesIdealS img os hw ∧ EffectsFaithful img os
      hw ∧
    FaultsMasked img os hw ∧ Finishes img os hw

/-- The goal on S for the rules `R`: for every accepted program, with the declarations `declOf` and the host
    contract `contractOf` the trusted base reads from its text, under every operating system that keeps the
    contract and every hardware its selected rows admit (`hwOk`), the code the rules produce keeps every
    statement; and accepted programs linked into a system keep progress. It is a statement about that code
    alone and names neither machine A nor machine B. Composition holds under the S counterpart of the A/B
    composition gate (`faults = false ∧ cpuFaults = false` per composed program): a fault step may
    flip the word selecting the message. -/
def SGoal (R : Rules) (declOf : String → SDecl) (contractOf : String → OsContract)
    (accepts : String → Prop) (hwOk : String → SHw → Prop) : Prop :=
  (∀ p, accepts p → R.Splits p ∧ ∀ hw, hwOk p hw →
    ImageKept (R.image p (declOf p) (contractOf p)) (contractOf p) (hwOk p) hw) ∧
  ∀ (ps : List String) (oss : Nat → Os) (hws : Nat → SHw) (w : List SLink), (∀ p ∈ ps, accepts p) →
    (∀ k, k < ps.length → hwOk (ps.getD k "") (hws k) ∧ OsOk (contractOf (ps.getD k "")) (oss k)) →
    (∀ k, k < ps.length → (hws k).faults = false ∧ (hws k).cpuFaults = false) →
    SystemKept (fun k => R.image (ps.getD k "") (declOf (ps.getD k "")) (contractOf (ps.getD k ""))) oss hws
      ps.length w

end Gabbro.Core.S
