module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale310B
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale309Text
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread of context `0` for the stale execution over B (NV:310): the
  constant, the ask, the first take, the payload read, the second take and the
  store, each with its tick and touch, and the two answers arriving between
  the instructions.
-/

/-- The only receives of the stale execution are its two answers. -/
theorem recv310_cases {j : Nat} {m : Message}
    (hj : x310.event j = some (.recv 0 m)) :
    (j = 5 ∧ m = ⟨7, 0, 1⟩) ∨ (j = 10 ∧ m = ⟨7, 0, 2⟩) := by
  have hj16 : j < 16 := (List.getElem_of_getElem? hj).1
  interval_cases j
  · rw [show x310.event 0 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 1 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 2 = some askEv310 from rfl] at hj; cases hj
  · rw [show x310.event 3 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 4 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 5 = some recvAEv310 from rfl] at hj
    simp only [recvAEv310, Ev.recv.injEq, Option.some.injEq, Prod.mk.injEq] at hj
    exact Or.inl ⟨rfl, hj.2.symm⟩
  · rw [show x310.event 6 = some tickTEv310 from rfl] at hj; cases hj
  · rw [show x310.event 7 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 8 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 9 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 10 = some recvBEv310 from rfl] at hj
    simp only [recvBEv310, Ev.recv.injEq, Option.some.injEq, Prod.mk.injEq] at hj
    exact Or.inr ⟨rfl, hj.2.symm⟩
  · rw [show x310.event 11 = some tickTEv310 from rfl] at hj; cases hj
  · rw [show x310.event 12 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 13 = some accessEv310 from rfl] at hj; cases hj
  · rw [show x310.event 14 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 15 = some touchEv310 from rfl] at hj; cases hj

/-- The timing cell `0` is in state `0` before every event of the stale execution. -/
theorem x310_uarch0 : ∀ i, i ≤ 15 → x310.uarchAt i 0 = 0 := by
  intro i hi
  interval_cases i <;> rfl

/-- The thread control at the start. -/
noncomputable def tB0 {M : CodeModel} : TCtl := TCtl.init (M.code r309stale) 0

/-- After the constant. -/
noncomputable def tB1 {M : CodeModel} : TCtl :=
  (((tB0 (M := M)).atJoin (M.code r309stale).joinAt).put 3 7
    (((tB0 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab)).next

/-- After the ask. -/
noncomputable def tB2 {M : CodeModel} : TCtl :=
  ((tB1 (M := M)).atJoin (M.code r309stale).joinAt).next

/-- After the first take. -/
noncomputable def tB3 {M : CodeModel} : TCtl :=
  { (tB2 (M := M)).atJoin (M.code r309stale).joinAt with
    msg := fun r => if r = 9 then some (5, ⟨7, 0, 1⟩)
      else ((tB2 (M := M)).atJoin (M.code r309stale).joinAt).msg r,
    msgLab := fun r => if r = 9 then
        joinLabel (((tB2 (M := M)).atJoin (M.code r309stale).joinAt).lab 3)
          ((tB2 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab
      else ((tB2 (M := M)).atJoin (M.code r309stale).joinAt).msgLab r,
    pc := ((tB2 (M := M)).atJoin (M.code r309stale).joinAt).pc + 1 }

/-- After the payload read. -/
noncomputable def tB4 {M : CodeModel} : TCtl :=
  (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).put 4
    (Option.elim 0 (fun p => p.2.payload)
      (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).msg 9))
    (joinLabel (joinLabel
      (Option.elim 0 (fun p => p.2.label)
        (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).msg 9))
      (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).msgLab 9))
      (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab))).next

/-- After the second take. -/
noncomputable def tB5 {M : CodeModel} : TCtl :=
  { (tB4 (M := M)).atJoin (M.code r309stale).joinAt with
    msg := fun r => if r = 9 then some (10, ⟨7, 0, 2⟩)
      else ((tB4 (M := M)).atJoin (M.code r309stale).joinAt).msg r,
    msgLab := fun r => if r = 9 then
        joinLabel (((tB4 (M := M)).atJoin (M.code r309stale).joinAt).lab 3)
          ((tB4 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab
      else ((tB4 (M := M)).atJoin (M.code r309stale).joinAt).msgLab r,
    pc := ((tB4 (M := M)).atJoin (M.code r309stale).joinAt).pc + 1 }

/-- After the store. -/
noncomputable def tB6 {M : CodeModel} : TCtl :=
  ((tB5 (M := M)).atJoin (M.code r309stale).joinAt).next

end Gabbro.Core.Goal.M1.RefNamed
