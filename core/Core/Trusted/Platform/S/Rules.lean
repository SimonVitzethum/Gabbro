module

public import Core.Trusted.Platform.S.System

/-
  The program rules: for each form of the language a template, a short list of S instructions, each with
  the mark of what it realises, whose jump targets count from the template's own start; and how the
  language's input and output use system calls. A program is translated by laying the templates of its forms
  one after the other and moving each template's targets by its offset. Every statement about S is a
  statement about the code these rules produce from a program, with the declarations the trusted base reads
  from the program text, never about an image given otherwise. The forms and their templates are the rules
  of M0.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- An instruction with its jump target moved by `off`. -/
def SInstr.reloc (off : Nat) : SInstr → SInstr
  | .jmp t => .jmp (t + off)
  | .jcc cc t => .jcc cc (t + off)
  | i => i

/-- The rules of the translation to S over the forms `Form` of the language. -/
structure Rules (Form : Type) where
  /-- The forms of a program text, in order. -/
  forms : String → List Form
  /-- The template of a form: its instructions with their marks, jump targets counted from its start. -/
  template : Form → List (SInstr × Option SOp)
  /-- How the language's input and output use system calls. -/
  io : SysIO
  /-- The context of the program whose threads start at each address of its code. -/
  entryCtx : String → Nat → Option Nat

/-- The templates of a list of forms laid one after the other from `off`, each moved by its offset. -/
def layout {Form : Type} (template : Form → List (SInstr × Option SOp)) : Nat → List Form → List (SInstr × Option SOp)
  | _, [] => []
  | off, f :: rest =>
    (template f).map (fun p => (p.1.reloc off, p.2)) ++ layout template (off + (template f).length) rest

/-- The code the rules produce from a program text, starting at address `0`. -/
def Rules.code {Form : Type} (R : Rules Form) (p : String) : List (SInstr × Option SOp) :=
  layout R.template 0 (R.forms p)

/-- The image of a program text under the rules, with the declarations `d` the trusted base read from it. -/
def Rules.image {Form : Type} (R : Rules Form) (p : String) (d : SDecl) : SImage where
  code a := ((R.code p)[a]?).map Prod.fst
  ann a := ((R.code p)[a]?).bind Prod.snd
  decl := d
  io := R.io

/-- The statements about the code of one program on S, under the operating system `os` and the hardware
    `hw`: every run keeps every guarantee; the code is noninterferent at every level, without and with time
    and in probability, keeps its probabilistic guarantees, is deterministic where declared, sequentially
    consistent without plain atomic stores, portable across store-buffer depths, makes progress and keeps
    its shares under a fair scheduler, refines the ideal run, realises its device sites faithfully and
    masks its declared faults. -/
def ImageKept (img : SImage) (os : Os) (hw : SHw) : Prop :=
  (∀ tr s, SRun img os hw SState.start tr s → Guarantees tr img ∧ Guarantees2 tr img) ∧
  (∀ ℓ, Secure img os hw ℓ false ∧ Secure img os hw ℓ true ∧ ProbSecure img os hw ℓ) ∧
  ProbGuaranteesS img os hw ∧ Deterministic img os hw ∧ SeqConsistent img os hw ∧ Portable img os ∧
  Progresses img os hw ∧ SharesKept img os hw ∧ RefinesIdealS img os hw ∧ EffectsFaithful img os hw ∧
  FaultsMasked img os hw

/-- The goal on S for the rules `R`: for every accepted program, with the declarations `declOf` the trusted
    base reads from its text, under every operating system and every hardware its selected rows admit
    (`hwOk`), the code the rules produce keeps every statement; and accepted programs linked into a system
    keep progress. It is a statement about that code alone and names neither machine A nor machine B. -/
def SGoal {Form : Type} (R : Rules Form) (declOf : String → SDecl) (accepts : String → Prop)
    (hwOk : String → SHw → Prop) : Prop :=
  (∀ p, accepts p → ∀ os hw, hwOk p hw → ImageKept (R.image p (declOf p)) os hw) ∧
  ∀ (ps : List String) (oss : Nat → Os) (hws : Nat → SHw) (w : List SLink), (∀ p ∈ ps, accepts p) →
    (∀ k, k < ps.length → hwOk (ps.getD k "") (hws k)) →
    SystemKept (fun k => R.image (ps.getD k "") (declOf (ps.getD k ""))) oss hws ps.length w

end Gabbro.Core.S
