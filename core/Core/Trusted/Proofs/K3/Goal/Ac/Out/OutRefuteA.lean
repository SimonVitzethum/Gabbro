module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutClassC
public import Core.Trusted.Proofs.K3.M1.Model.Model
public import Core.Trusted.Proofs.K3.M1.Model.OutShareNV

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.OutNV

/-!
  Why the confinement leg is false at `p_out` (a finding, not a weakening): the
  outside party `1` may preempt context `0` at any point (`OutsideStep`), but
  confinement demands that a context force out only a context it spawned in this
  start, and this start spawns nobody (`spawner` is nowhere `some`). So the
  one-step run consisting of that preemption breaks `Confinement`, hence no
  `AGuaranteesFrom` for `p_out` holds. The two earlier counterexamples of this
  file are gone: the store width repair (`pOutS`, width `1` against
  `rawLayout`) and the recording rule for outside accesses (`OutsideStep`,
  `ExecutionOf`) remove their premises.
-/

/-- In a free-start invariant state of `p_out` no context has a spawner. -/
theorem out_refInv_spawner_none {hw : Hw} {s : State} (hs : OutRefInv hw s) :
    ∀ c, s.spawner c = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hspawner,
    -⟩ := hs
  exact hspawner

/-- The outside preemption of context `0` is a legal outside step in a
    free-start invariant state where context `0` has not ended. -/
theorem out_preempt_legal_free {hw : Hw} {u : CSys} (hu : InvOutFree hw u)
    (hended0 : u.ref.ended 0 = false) :
    OutsideStep (Decl.ofText p_out) hw hw.confined hw.faults hw.crashes u.ref
      (.preempt 1 0) := by
  simp only [OutsideStep]
  exact ⟨pOut_decl.1, out_outside0, hu.1.1 0, hended0⟩

/-- Confinement fails at the outside preemption in every free-start invariant
    state of `p_out`: context `0` has no spawner, let alone `1`. -/
theorem out_preempt_not_confinementAt_free {hw : Hw} {u : CSys} (hu : InvOutFree hw u) :
    ¬ confinementAt u.ref (.preempt 1 0) := by
  intro h
  change u.ref.spawner 0 = some 1 at h
  rw [out_refInv_spawner_none hu.1 0] at h
  cases h

/-- The outside preemption is the first step of a canonical run of `p_out`. -/
theorem out_preempt_first_step_canonical {hw : Hw} :
    ∃ v, CStep (elaborateText p_out) (Decl.ofText p_out) hw (M1.init p_out)
      (some (.env (.preempt 1 0))) v := by
  have hout : OutsideStep (Decl.ofText p_out) hw hw.confined hw.faults hw.crashes
      (M1.init p_out).ref (.preempt 1 0) := by
    simp only [OutsideStep]
    exact ⟨pOut_decl.1, out_outside0, rfl, rfl⟩
  exact ⟨_, CStep.env hout⟩

/-- The one-step emitted run of that preemption breaks confinement from the
    canonical start: its spawner map is `none` everywhere. -/
theorem out_preempt_run_not_confinement :
    ¬ Confinement (M1.start p_out) [.preempt 1 0] := by
  intro h
  have h0 := h 0 (.preempt 1 0) rfl
  change (M1.start p_out).spawner 0 = some 1 at h0
  have hsp : (M1.start p_out).spawner 0 = none := rfl
  rw [hsp] at h0
  cases h0

/-- Hence the canonical `AGuaranteesFrom` conjunct at `p_out` is false for the
    one-step preemption event list, on every hardware choice. -/
theorem out_not_aGuaranteesFrom_preempt {hw : Hw} :
    ¬ M1.AGuaranteesFrom p_out hw (M1.start p_out) [some (.env (.preempt 1 0))] := by
  intro h
  have hconf := h.1.confinement 0 (.preempt 1 0) rfl
  change (M1.start p_out).spawner 0 = some 1 at hconf
  have hsp : (M1.start p_out).spawner 0 = none := rfl
  rw [hsp] at hconf
  cases hconf

/-- There is a hardware choice satisfying the rows of `p_out` and a one-step
    canonical run of `p_out` whose `AGuaranteesFrom` fails. -/
theorem out_exists_run_not_aGuarantees :
    ∃ (hw : Hw) (es : List (Option CEv)) (u : CSys),
      M1.rowsHold p_out hw ∧
      ReachesBy (M1.step p_out hw) (M1.init p_out) es u ∧
      ¬ M1.AGuaranteesFrom p_out hw (M1.start p_out) es := by
  obtain ⟨hw, hrows, -, -, -, -⟩ := out_rowsHold_witness (M := M1) rfl
  obtain ⟨v, hstep⟩ := out_preempt_first_step_canonical (hw := hw)
  refine ⟨hw, [some (.env (.preempt 1 0))], v, hrows, ?_, out_not_aGuaranteesFrom_preempt⟩
  have hstepEq : M1.step p_out hw =
      CStep (elaborateText p_out) (Decl.ofText p_out) hw := by
    simp only [CodeModel.step, CodeModel.decl, out_code_eq (M := M1) rfl]
  rw [hstepEq]
  exact ReachesBy.cons _ hstep (ReachesBy.refl _)

end Gabbro.Core.Goal.M1.Ac
