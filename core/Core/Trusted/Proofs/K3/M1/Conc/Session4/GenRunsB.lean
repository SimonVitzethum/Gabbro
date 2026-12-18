module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.GenRunsA
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.RunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session

/-!
  Machine-B invariant of the generalised session body (assignment K3-W5 r5):
  one invariant over the parameter `outFirst` (`SessGenFacts`) for all three
  session programs: at the head address `1` the body first asks (`p_sessA`,
  `p_sessB`) or first sends (`p_sessC`), then shares the loop at addresses
  `2 .. 5` (`take`, `msgPayload`, `send`, `jump`). With `outFirst = false` this
  is W5b's `SessBInv` of `Conc/Session3`; the thread classification, the ask
  properties and the B legs over this invariant are in `GenThreadB`,
  `GenAskB`, `GenGuaranteesB` and `GenLegsB`, generalised over `outFirst`
  instead of copied per program.
-/

/-- The control invariant of a thread of the generalised session body over
    machine B: registers other than `2` are `0`, label and held-answer
    registers are `0`, nothing is owed except the tick/touch of the body
    instruction at the current address (the head instruction by `outFirst`). -/
def SessGenBInv (outFirst : Bool) (t : TCtl) : Prop :=
  (∀ r, r ≠ 2 → t.reg r = 0) ∧ t.reg 2 < 2 ^ 64 ∧ (∀ r, t.lab r = 0) ∧
  (∀ r, t.msgLab r = 0) ∧ t.ctl = [] ∧ (∀ r, r ≠ 1 → t.msg r = none) ∧
  (∀ p m, t.msg 1 = some (p, m) → m.qid = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∧
  ((t.owed = none ∧ (t.pc = 4 ∨ t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7 ∨ t.pc = 8)) ∨
   (∃ p, t.owed = some p ∧ p.ins = (if outFirst then .send 0 2 0 0 false none else .ask 0) ∧
     p.ticked = false ∧ t.pc = 5) ∨
   (∃ p, t.owed = some p ∧ p.ins = (if outFirst then .send 0 2 0 0 false none else .ask 0) ∧
     p.ticked = true ∧ t.pc = 5) ∨
   (∃ p, t.owed = some p ∧ p.ins = .take 1 0 ∧ p.ticked = false ∧ t.pc = 6) ∨
   (∃ p, t.owed = some p ∧ p.ins = .take 1 0 ∧ p.ticked = true ∧ t.pc = 6) ∨
   (∃ p, t.owed = some p ∧ p.ins = .msgPayload 2 1 ∧ p.ticked = false ∧ t.pc = 7) ∨
   (∃ p, t.owed = some p ∧ p.ins = .msgPayload 2 1 ∧ p.ticked = true ∧ t.pc = 7) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 2 0 0 false none ∧ p.ticked = false ∧
     t.pc = 8) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 2 0 0 false none ∧ p.ticked = true ∧
     t.pc = 8) ∨
   (∃ p, t.owed = some p ∧ p.ins = .jump 5 ∧ p.ticked = false ∧ t.pc = 5) ∨
   ∃ p, t.owed = some p ∧ p.ins = .jump 5 ∧ p.ticked = true ∧ t.pc = 5)

/-- The starting control of every context of a generalised session text keeps
    the invariant. -/
theorem sessGenBInv_init {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) (c : Ctx) :
    SessGenBInv outFirst (TCtl.init (M.code txt) c) := by
  refine ⟨fun _ _ => rfl, pow_pos (show (0 : Nat) < 2 by omega) 64, fun _ => rfl,
    fun _ => rfl, rfl, fun _ _ => rfl, ?_, Or.inl ⟨rfl, Or.inl (F.entryEq c)⟩⟩
  intro p m hm
  cases hm

end Gabbro.Core.Goal.M1.Session4
