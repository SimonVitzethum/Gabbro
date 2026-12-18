module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Deterministic286States

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The invariant of the fault-free runs of the determinism program (NV:312), stated and
  established at the initial state, in `Deterministic312Inv`; its preservation is in
  `Deterministic312InvStep`.
-/

/-- The invariant of fault-free reached states of `r286`. -/
def Inv312 (u : CSys) : Prop :=
  (∀ c, u.ref.started c = true → c = 0) ∧ u.ref.started 0 = true ∧
    (∀ c, c ≠ 0 → (u.ctl c).pc = 2) ∧ (u.ctl 0).ctl = [] ∧
    (∀ r, (u.ctl 0).cap r = noCap) ∧ (u.ctl 0).reg 2 = 0 ∧
    (u.ref.word 0 = 0 ∨ u.ref.word 0 = 1) ∧ u.ref.durable 0 = 0 ∧
    ((u.ctl 0).pc = 2 → (u.ctl 0).reg 0 = 0 ∧ (u.ctl 0).reg 1 = 0 ∧
      (u.ref.word 0 = 0 ∨ u.ref.word 0 = 1)) ∧
    ((u.ctl 0).pc = 3 → (u.ctl 0).reg 0 = 1 ∧ (u.ctl 0).reg 1 = 0) ∧
    ((u.ctl 0).pc = 4 → (u.ctl 0).reg 0 = 1 ∧ (u.ctl 0).reg 1 = 0 ∧ u.ref.word 0 = 1) ∧
    ((u.ctl 0).pc = 5 → (u.ctl 0).reg 0 = 1 ∧ (u.ctl 0).reg 1 = 1 ∧ u.ref.word 0 = 1) ∧
    ((u.ctl 0).pc = 6 → (u.ctl 0).reg 0 = 1 ∧ (u.ctl 0).reg 1 = 1 ∧ u.ref.word 0 = 1) ∧
    ((u.ctl 0).pc = 2 ∨ (u.ctl 0).pc = 3 ∨ (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨
      (u.ctl 0).pc = 6) ∧ u.ref.devPending = []

/-- The initial state of `r286` satisfies the invariant. -/
theorem inv312_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    Inv312 (M.init r286) := by
  refine ⟨?_, rfl, ?_, rfl, fun r => rfl, rfl, Or.inl rfl, rfl, fun _ => ⟨rfl, rfl, Or.inl rfl⟩,
    fun h => absurd h (by simp only [r286_pc_init hE]; omega),
    fun h => absurd h (by simp only [r286_pc_init hE]; omega),
    fun h => absurd h (by simp only [r286_pc_init hE]; omega),
    fun h => absurd h (by simp only [r286_pc_init hE]; omega), Or.inl (r286_pc_init hE), rfl⟩
  · intro c hc
    have h2 : decide (c = 0) = true := hc
    simp only [decide_eq_true_eq] at h2
    exact h2
  · intro c _
    show (Ctl.init (M.code r286) c).pc = 2
    simp only [Ctl.init, r286_entry_all hE c]


end Gabbro.Core.Goal.M1.RefNamed
