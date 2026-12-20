module

public import Core.Trusted.Proofs.K3.M1.Inout.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Reachable-state classification for the ask-once family over machine A (assignment
  K3-W2): by induction on the run, from `cstep_inout_class`.
-/

/-- Reachable-state classification for the ask-once family over machine A. -/
theorem a_class_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InoutInv base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    InoutInv base u ∧ (∀ e ∈ es, ∃ s, @InoutEvForm base s e) ∧
    (∀ st ∈ emitted CEv.emit es, AllowedStepInout st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_inout_class F hf hc hstable hs hstep
    obtain ⟨ihinv, ihevs, ihsteps⟩ := ih hinv
    refine ⟨ihinv, ?_, ?_⟩
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨_, hev⟩
      · exact ihevs e' he'
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hst | hst
      · exact hemit st hst
      · exact ihsteps st hst

/-- Reachable-state classification at `p_inout` under hardware satisfying its rows,
    for a model elaborating by `elaborateText`. -/
theorem a_class_p_inout {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_inout h) {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_inout h) (M.init p_inout) es u) :
    InoutInv 3 u ∧ (∀ e ∈ es, ∃ s, @InoutEvForm 3 s e) ∧
    (∀ st ∈ emitted CEv.emit es, AllowedStepInout st) := by
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hstable : h.stableHw = true := hrows.1 29 (by
    show 29 ∈ rowsOfText p_inout
    simp only [rowsOfText]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  exact a_class_inout F hf hc hstable (inoutInv_init F) hr

end Gabbro.Core.Goal.M1.Inout
