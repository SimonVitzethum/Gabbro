module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.StepsExistA
public import Core.Trusted.Proofs.K3.M1.Conc.Session.ClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Continuation over machine A for the session body (assignment K3-W5, the
  `ContinuesA` pattern of W2b): from every reached state context `0` reaches a
  synchronising ask or send within at most three further steps (the take,
  payload read and jump ahead of a send; the ask itself at the head address),
  with no crash, fault or register fault in between.
-/

/-- Continuation over A for the session body. -/
theorem k3m1_sessFam_continues {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base)
    (hff : ∀ h, M.rowsHold txt h → h.faults = false ∧ h.cpuFaults = false)
    {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) : M.Continues txt h := by
  obtain ⟨hf, -⟩ := hff h hrows
  intro es u c hr hstarted _ _ _
  have hinv : SessInv base u := (a_class_sess F hf hcpu (sessInv_init F) hr).1
  have hc0 : c = 0 := sess_ctx_eq_zero hinv hstarted
  subst hc0
  obtain (hpc | hpc | hpc | hpc | hpc) := hinv.2.1
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := ask_step_sess F hinv hpc
    refine Or.inr ⟨[], u, .ask 0 0, true, d, cell, w, false, v, ReachesBy.refl u,
      List.not_mem_nil, fun _ _ => List.not_mem_nil,
      fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
  · obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
      take_step_sess F hf hcpu hinv hpc
    obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
      msgPayload_step_sess F hf hcpu hinv1 hpc1
    obtain ⟨vv, d3, cell3, w3, v3, hstep3, -, -, -⟩ :=
      send_step_sess F hf hcpu hinv2 hpc2
    refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 true),
        some (.act 0 none false d2 cell2 w2 false)], v2,
      .send 0 ⟨0, 0, vv⟩ 0 false none, true, d3, cell3, w3, false, v3,
      ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl v2)), ?_, ?_,
      ?_, hstep3, rfl, True.intro⟩
    · intro hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim
    · intro l vv hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim
    · intro c' pc r' vv cap hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim
  · obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
      msgPayload_step_sess F hf hcpu hinv hpc
    obtain ⟨vv, d3, cell3, w3, v3, hstep3, -, -, -⟩ :=
      send_step_sess F hf hcpu hinv1 hpc1
    refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false)], v1,
      .send 0 ⟨0, 0, vv⟩ 0 false none, true, d3, cell3, w3, false, v3,
      ReachesBy.cons _ hstep1 (ReachesBy.refl v1), ?_, ?_, ?_, hstep3, rfl,
      True.intro⟩
    · intro hh
      simp only [List.mem_singleton] at hh
      cases hh
    · intro l vv hh
      simp only [List.mem_singleton] at hh
      cases hh
    · intro c' pc r' vv cap hh
      simp only [List.mem_singleton] at hh
      cases hh
  · obtain ⟨vv, d, cell, w, v, hstep, -, -, -⟩ := send_step_sess F hf hcpu hinv hpc
    refine Or.inr ⟨[], u, .send 0 ⟨0, 0, vv⟩ 0 false none, true, d, cell, w, false, v,
      ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
      fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
  · obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
      jump_step_sess F hf hcpu hinv hpc
    obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
      take_step_sess F hf hcpu hinv1 hpc1
    obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
      msgPayload_step_sess F hf hcpu hinv2 hpc2
    obtain ⟨vv, d4, cell4, w4, v4, hstep4, -, -, -⟩ :=
      send_step_sess F hf hcpu hinv3 hpc3
    refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 none false d2 cell2 w2 true),
        some (.act 0 none false d3 cell3 w3 false)], v3,
      .send 0 ⟨0, 0, vv⟩ 0 false none, true, d4, cell4, w4, false, v4,
      ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2
        (ReachesBy.cons _ hstep3 (ReachesBy.refl v3))), ?_, ?_, ?_, hstep4, rfl,
      True.intro⟩
    · intro hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim
    · intro l vv hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim
    · intro c' pc r' vv cap hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim

/-- Continuation over A at `p_sessA`, for a model elaborating by `elaborateText`. -/
theorem k3m1_sessA_continues {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessA h → h.cpuFaults = false → M.Continues p_sessA h :=
  fun h hrows hcpu => k3m1_sessFam_continues (sessFacts_p_sessA hE)
    (fun h hr => pSessA_rowsHold_faultfree hE hr) hrows hcpu

/-- Continuation over A at `p_sessB`, for a model elaborating by `elaborateText`. -/
theorem k3m1_sessB_continues {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessB h → h.cpuFaults = false → M.Continues p_sessB h :=
  fun h hrows hcpu => k3m1_sessFam_continues (sessFacts_p_sessB hE)
    (fun h hr => pSessB_rowsHold_faultfree hE hr) hrows hcpu

end Gabbro.Core.Goal.M1.Session
