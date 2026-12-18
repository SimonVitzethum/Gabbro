module

public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreeSjClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Reachable-state classification at `p_spawnjoin` from a free start: by induction on the
  run, every reachable state keeps `SjInvFree`, every event is classified, and every
  emitted step is allowed.
-/

/-- Reachable-state classification at `p_spawnjoin` from a free start, by induction on
    the run. -/
theorem sj_a_class_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, SjInvFree s →
    ReachesBy (CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h) s es u →
    SjInvFree u ∧ (∀ e ∈ es, ∃ s, @SjEvForm s e) ∧
      (∀ st ∈ emitted CEv.emit es, SjAllowedStep st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_sj_class_free hf hc hs hstep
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

end Gabbro.Core.Goal.M1
