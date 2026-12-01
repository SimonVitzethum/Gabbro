module

public import Core.Trusted.Model.State

/-
  What one instruction of a context does. A local instruction changes only the control of its context.
  An operation names exactly one `Ref.Step`, built from the registers of the acting context and the
  reference state, together with the control after it; it fails (an error step) when a register it
  reads holds no handle or answer, and it waits (no step now) while a join, a take or a held lock is not
  ready. Whether the named reference step is admitted is decided by the step relation, not here.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- The outcome of an operation: a reference step with the control after it, an error, or waiting. -/
inductive Outcome where
  | go (r : Step) (ctxs : Ctx → Option CtxState) (next : Ctx)
  | fail
  | wait

/-- Index of the last event in `es` that writes the address `l`, if any. -/
def lastWriteFrom : List Event → Nat → Loc → Option Nat → Option Nat
  | [], _, _, acc => acc
  | e :: es, i, l, acc =>
      lastWriteFrom es (i + 1) l (if e.kind.writes = true ∧ e.loc = l then some i else acc)

/-- Index of the last event in `es` that writes the address `l`, if any: what a read reads from. -/
def lastWrite (es : List Event) (l : Loc) : Option Nat := lastWriteFrom es 0 l none

/-- The answer an operation cites: none, or the answer in message register `q` (absent: no answer). -/
def citeAnswer (cs : CtxState) : Option Nat → Option (Option Msg)
  | none => some none
  | some q => (cs.msgs q).map some

/-- The context after its instruction, continuing at the next one. -/
def CtxState.adv (cs : CtxState) : CtxState := { cs with pc := cs.pc + 1 }

/-- The result of a local instruction: the control after it, or `none` while it waits. -/
def stepLocal (cs : CtxState) : Instr → Option CtxState
  | .set r v => some { cs.adv with regs := upd cs.regs r (v.eval cs) }
  | .add r a b => some { cs.adv with regs := upd cs.regs r (a.eval cs + b.eval cs) }
  | .sub r a b => some { cs.adv with regs := upd cs.regs r (a.eval cs - b.eval cs) }
  | .eq r a b => some { cs.adv with regs := upd cs.regs r (if a.eval cs = b.eval cs then 1 else 0) }
  | .lt r a b => some { cs.adv with regs := upd cs.regs r (if a.eval cs < b.eval cs then 1 else 0) }
  | .branch v t => some { cs with pc := if v.eval cs = 0 then cs.pc + 1 else t }
  | .goto t => some { cs with pc := t }
  | .take k =>
      match cs.inbox with
      | [] => none
      | cap :: rest => some { cs.adv with caps := upd cs.caps k (some cap), inbox := rest }
  | .op _ => none

/-- A reference step by context `c` whose control continues with `cs'`. -/
def Outcome.here (s : Sys) (c : Ctx) (r : Step) (cs' : CtxState) : Outcome :=
  .go r (upd s.ctxs c (some cs')) s.next

/-- A reference step through the handle in register `k`, the register emptied when `drop` holds. -/
def Outcome.viaCap (s : Sys) (c : Ctx) (cs : CtxState) (k : Nat) (drop : Bool) (mk : Cap → Step) :
    Outcome :=
  match cs.caps k with
  | none => .fail
  | some cap => .here s c (mk cap) { cs.adv with caps := if drop then upd cs.caps k none else cs.caps }

/-- A memory access through the handle in register `k` at offset `off`; `r` receives the old word. -/
def Outcome.access (s : Sys) (c : Ctx) (cs : CtxState) (k : Nat) (off : Val) (kind : AccessKind)
    (order : Order) (value : Nat) (r : Option Nat) (auth : Option Nat) (dur : Nat) : Outcome :=
  match cs.caps k, citeAnswer cs auth with
  | some cap, some m =>
      let l := cap.loc + off.eval cs
      let old := s.ref.word l
      let ev : Event :=
        { ctx := c, kind := kind, loc := l, order := order,
          value := if kind = .read then old else value,
          rf := if kind = .write then none else lastWrite s.ref.events l }
      .here s c (.access c cap ev m dur)
        { cs.adv with regs := match r with | none => cs.regs | some r => upd cs.regs r old }
  | _, _ => .fail

end Gabbro.Core.Model
