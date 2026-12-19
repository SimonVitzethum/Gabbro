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
  Non-vacuity refuter for row `22` at `p_out`: without the row
  (`hw.noSignals = false`) the outside party `1` may preempt context `0`
  (`OutsideStep`), but confinement demands that a context force out only a
  context it spawned in this start, and this start spawns nobody (`spawner`
  is nowhere `some`). So the one-step run consisting of that preemption
  breaks `Confinement`. With row `22` an outside `preempt` step is not legal
  at all (`out_preempt_blocked_by_row22`), which is why the confinement leg
  of `p_out` holds (`OutLegsA`). That a host stops a single thread without
  row `22` yet without handing its handles to the outside party is open
  work of the model, not shown here.
-/

/-- In a free-start invariant state of `p_out` no context has a spawner. -/
theorem out_refInv_spawner_none {hw : Hw} {s : State} (hs : OutRefInv hw s) :
    ∀ c, s.spawner c = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hspawner,
    -⟩ := hs
  exact hspawner

/-- Without row `22` (`hw.noSignals = false`), the outside preemption of
    context `0` is a legal outside step in a free-start invariant state
    where context `0` has not ended. -/
theorem out_preempt_legal_free {hw : Hw} (hns : hw.noSignals = false) {u : CSys}
    (hu : InvOutFree hw u) (hended0 : u.ref.ended 0 = false) :
    OutsideStep (Decl.ofText p_out) hw hw.confined hw.faults hw.crashes u.ref
      (.preempt 1 0 (joinLabel ((u.ref.held 0).foldl (fun a h => joinLabel a (cellLabel u.ref h)) 0)
      ((Decl.ofText p_out).clearance 1))) := by
  simp only [OutsideStep]
  exact ⟨pOut_decl.1, out_outside0, hu.1.1 0, hended0, hns, trivial⟩

/-- With row `22` (`hw.noSignals = true`) no outside preemption of context
    `0` is a legal outside step, in any state. -/
theorem out_preempt_blocked_by_row22 {hw : Hw} (hns : hw.noSignals = true) {u : CSys} {shp : Label} :
    ¬ OutsideStep (Decl.ofText p_out) hw hw.confined hw.faults hw.crashes u.ref
      (.preempt 1 0 shp) := by
  intro h
  simp only [OutsideStep] at h
  have hsig := h.2.2.2.2.1
  rw [hns] at hsig
  cases hsig

/-- Confinement fails at the outside preemption in every free-start invariant
    state of `p_out`: context `0` has no spawner, let alone `1`. -/
theorem out_preempt_not_confinementAt_free {hw : Hw} {u : CSys} {shp : Label} (hu : InvOutFree hw u) :
    ¬ confinementAt u.ref (.preempt 1 0 shp) := by
  intro h
  change u.ref.spawner 0 = some 1 at h
  rw [out_refInv_spawner_none hu.1 0] at h
  cases h

/-- Without row `22`, the outside preemption is the first step of a canonical
    run of `p_out`. -/
theorem out_preempt_first_step_canonical {hw : Hw} (hns : hw.noSignals = false) :
    ∃ v shp, CStep (elaborateText p_out) (Decl.ofText p_out) hw (M1.init p_out)
      (some (.env (.preempt 1 0 shp))) v := by
  have hout : OutsideStep (Decl.ofText p_out) hw hw.confined hw.faults hw.crashes
      (M1.init p_out).ref (.preempt 1 0 (joinLabel (((M1.init p_out).ref.held 0).foldl (fun a h => joinLabel a (cellLabel (M1.init p_out).ref h)) 0)
      ((Decl.ofText p_out).clearance 1))) := by
    simp only [OutsideStep]
    exact ⟨pOut_decl.1, out_outside0, rfl, rfl, hns, trivial⟩
  exact ⟨_, _, CStep.env hout⟩

/-- The one-step emitted run of that preemption breaks confinement from the
    canonical start: its spawner map is `none` everywhere. -/
theorem out_preempt_run_not_confinement {shp : Label} :
    ¬ Confinement (M1.start p_out) [.preempt 1 0 shp] := by
  intro h
  have h0 := h 0 (.preempt 1 0 shp) rfl
  change (M1.start p_out).spawner 0 = some 1 at h0
  have hsp : (M1.start p_out).spawner 0 = none := rfl
  rw [hsp] at h0
  cases h0

/-- Hence the canonical `AGuaranteesFrom` conjunct at `p_out` is false for the
    one-step preemption event list, on every hardware choice. -/
theorem out_not_aGuaranteesFrom_preempt {hw : Hw} {shp : Label} :
    ¬ M1.AGuaranteesFrom p_out hw (M1.start p_out) [some (.env (.preempt 1 0 shp))] := by
  intro h
  have hconf := h.1.confinement 0 (.preempt 1 0 shp) rfl
  change (M1.start p_out).spawner 0 = some 1 at hconf
  have hsp : (M1.start p_out).spawner 0 = none := rfl
  rw [hsp] at hconf
  cases hconf

/-- Non-vacuity of row `22` at `p_out`: on hardware without the row there is a
    canonical run of `p_out` (the outside preemption) whose confinement fails;
    with the row the step is not legal (`out_preempt_blocked_by_row22`). -/
theorem out_preempt_without_row22_not_confinement :
    ∃ hw : Hw, hw.noSignals = false ∧
      (∃ v shp, CStep (elaborateText p_out) (Decl.ofText p_out) hw (M1.init p_out)
        (some (.env (.preempt 1 0 shp))) v) ∧
      ¬ Confinement (M1.start p_out) [.preempt 1 0 (joinLabel (((M1.init p_out).ref.held 0).foldl (fun a h => joinLabel a (cellLabel (M1.init p_out).ref h)) 0)
      ((Decl.ofText p_out).clearance 1))] :=
  ⟨hwZero, rfl, out_preempt_first_step_canonical rfl, out_preempt_run_not_confinement⟩

end Gabbro.Core.Goal.M1.Ac
