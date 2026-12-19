module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.GuaranteesMain2A
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The header facts of the A guarantees at `p_preempt`: the durable contents, the start
  state, disjointness of the emitted run and the device flag of context `2`, split out
  of `GuaranteesMainA` for size.
-/

/-- The durable contents of `p_preempt` are empty. -/
theorem pm_durable_preempt : durableOfText p_preempt = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
    pPreempt_declAt
  exact hd

/-- The start state under a model pinning is the empty state with no durable contents. -/
theorem pm_start_preempt {M : CodeModel} :
    M.start p_preempt = State.empty (domainsOfText p_preempt) none := by
  show State.empty (domainsOfText p_preempt) (durableOfText p_preempt) = _
  rw [pm_durable_preempt]

/-- The emitted run of a classified reaching run is disjoint from the start cells. -/
theorem pm_disjoint_preempt {M : CodeModel} {es : List (Option CEv)}
    (hallowed : ∀ st ∈ emitted CEv.emit es, PmAllowedStep st) :
    DisjointRun (M.start p_preempt) (emitted CEv.emit es) := by
  refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
  · have hnone := pm_cells_none_after (init := M.start p_preempt) (fun l => rfl)
      (run := (emitted CEv.emit es).take n)
      (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
    rw [hnone] at hcell
    cases hcell
  · have hnone := pm_cells_none_after (init := M.start p_preempt) (fun l => rfl)
      (run := (emitted CEv.emit es).take n)
      (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
    rw [hnone] at hb
    cases hb

/-- Context `2` is no device of `p_preempt`. -/
theorem pm_device2_preempt {M : CodeModel} : (M.decl p_preempt).device 2 = false := by
  show (Decl.ofText p_preempt).device 2 = false
  rw [p_preempt, decl_device_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne]
  simp only [pPreemptD, List.any_cons, List.any_nil, Bool.or_false]

end Gabbro.Core.Goal.M1
