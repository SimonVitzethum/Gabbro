module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.ActPcB
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.ActPcC

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Correspondence helpers for the replay of `p_preempt`, split out of `ReplayPm` for size.
-/

/-- The emitted steps of an acting step with a result step correspond under replay. -/
theorem pm_corr_emit_act_some {c : Ctx} {r : Step} {d cell w d' cell' w' : Nat} :
    PmCorrSteps (CEv.emit (some (.act c (some r) true d cell w false)))
      (CEv.emit (some (.act c (some r) true d' cell' w' false))) := by
  simp only [CEv.emit, Option.toList_some]
  exact PmCorrSteps.keep (Or.inl rfl)
    (PmCorrSteps.keep (Or.inr (Or.inl ⟨c, d, d', false, rfl, rfl⟩))
      (PmCorrSteps.keep (Or.inr (Or.inr ⟨c, cell, w, cell', w', rfl, rfl⟩))
        PmCorrSteps.nil))

/-- The emitted steps of a control-only acting step correspond under replay. -/
theorem pm_corr_emit_act_none {c : Ctx} {d cell w d' cell' w' : Nat} :
    PmCorrSteps (CEv.emit (some (.act c none false d cell w false)))
      (CEv.emit (some (.act c none false d' cell' w' false))) := by
  simp only [CEv.emit, Option.toList_none, List.nil_append]
  exact PmCorrSteps.keep (Or.inr (Or.inl ⟨c, d, d', false, rfl, rfl⟩))
    (PmCorrSteps.keep (Or.inr (Or.inr ⟨c, cell, w, cell', w', rfl, rfl⟩))
      PmCorrSteps.nil)

/-- The emitted steps of a cons are the emitted step appended to the emitted rest. -/
theorem emitted_cons_pm {Ev : Type} {emit : Option Ev → List Step} {e : Option Ev}
    {es : List (Option Ev)} : emitted emit (e :: es) = emit e ++ emitted emit es := by
  simp only [emitted, List.flatMap_cons]

/-- The address after a control-only acting step at a `const` address is the successor. -/
theorem pm_act_const_pc_val {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : PmInv u) {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 none false d cell w rd)) v)
    {n : Nat} (hpc : (u.ctl 0).pc = n) (hcase : (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 8) :
    (v.ctl 0).pc = n + 1 := by
  have h2 := pm_act_const_pc hf hc hu hs hcase
  rw [hpc] at h2
  exact h2

end Gabbro.Core.Goal.M1
