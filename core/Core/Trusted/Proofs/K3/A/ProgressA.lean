module

public import Core.Trusted.Proofs.K3.A.StepsA
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Continuation and progress over machine A for `p0` (assignment K3-A5a): from every reached
  state context `0` waits for nothing and reaches its send within one jump (`k3_continues`),
  and on a fair infinite run it sends within two of its own acts after the last fault, glitch
  and crash (`k3_progresses`): the context is enabled at every state, so fairness acts it again
  and again, its acts alternate jump and send, and no other step changes its address.
-/

/-- Continuation over A for `p0`: every reached, started, unended context of `p0` -- only
    context `0` can have started -- reaches a synchronising send step within one extension
    step (the jump, at address `1`), with no crash, fault or register fault in between; it
    never waits for the outside. -/
theorem k3_continues {h : Hw} (hrows : M0.rowsHold p0 h) (hcpu : h.cpuFaults = false) :
    M0.Continues p0 h := by
  obtain ⟨hf, -⟩ := p0_rowsHold_faultfree hrows
  intro es u c hr hstarted _ _ _
  have hinv : P0Inv u := (a_class_p0 hrows hr).1
  have hc0 : c = 0 := p0_ctx_eq_zero hinv hstarted
  subst hc0
  obtain (hpc | hpc | hpc) := hinv.2.1
  · obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ := const_step_p0 hf hcpu hinv hpc
    obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_p0 hf hcpu hinv1 hpc1
    refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false)], v1,
      .send 0 ⟨0, 0, 0⟩ 0 false none, true, d, cell, w, false, v,
      ReachesBy.cons _ hstep1 (ReachesBy.refl v1), ?_, ?_, ?_, hstep, rfl, True.intro⟩
    · intro hh
      simp only [List.mem_singleton] at hh
      cases hh
    · intro l vv hh
      simp only [List.mem_singleton] at hh
      cases hh
    · intro c' pc r' vv cap hh
      simp only [List.mem_singleton] at hh
      cases hh
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_p0 hf hcpu hinv hpc
    refine Or.inr ⟨[], u, .send 0 ⟨0, 0, 0⟩ 0 false none, true, d, cell, w, false, v,
      ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
      fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
  · obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ := jump_step_p0 hf hcpu hinv hpc
    obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ := const_step_p0 hf hcpu hinv1 hpc1
    obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_p0 hf hcpu hinv2 hpc2
    refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 none false d2 cell2 w2 false)], v2,
      .send 0 ⟨0, 0, 0⟩ 0 false none, true, d, cell, w, false, v,
      ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl v2)), ?_, ?_, ?_, hstep,
      rfl, True.intro⟩
    · intro hh
      simp only [List.mem_cons, List.mem_singleton, or_false, Option.some.injEq,
        CEv.env.injEq, CEv.act.injEq, reduceCtorEq] at hh
      rcases hh with hh | hh | hh <;> cases hh
      rcases hh with hh | hh | hh <;> cases hh
    · intro l vv hh
      simp only [List.mem_cons, List.mem_singleton, or_false, Option.some.injEq,
        CEv.env.injEq, CEv.act.injEq, reduceCtorEq] at hh
      rcases hh with hh | hh | hh <;> cases hh
    · intro c' pc r' vv cap hh
      simp only [List.mem_cons, List.mem_singleton, or_false, Option.some.injEq,
        CEv.env.injEq, CEv.act.injEq, reduceCtorEq] at hh
      rcases hh with hh | hh | hh <;> cases hh

/-- Progress over A for `p0`: on an infinite run on which hardware and host are fair, context
    `0` sends after the last fault, glitch and crash -- its first act there is a send, or a
    jump whose next act (fairness again) is a send, since between its acts only receives,
    transient runs and noise occur and none of them changes its address. -/
theorem k3_progresses {h : Hw} (hrows : M0.rowsHold p0 h) (hcpu : h.cpuFaults = false) :
    ∀ state label, IsInfRun (M0.code p0) (M0.decl p0) h (M0.init p0) state label →
      FairRun (M0.code p0) (M0.decl p0) h state label → M0.Progresses p0 state label := by
  obtain ⟨hf, -⟩ := p0_rowsHold_faultfree hrows
  intro state label hinf hfair htail n c hstarted _ _ _
  obtain ⟨N, hN⟩ := htail
  have hinv_all : ∀ m, P0Inv (state m) := by
    intro m
    induction m with
    | zero =>
      rw [hinf.1]
      exact p0Inv_init
    | succ m ih =>
      rcases hinf.2 m with hstep | ⟨-, hwait⟩
      · exact (cstep_p0_class hf hcpu ih hstep).1
      · rw [hwait]
        exact ih
  have hc0 : c = 0 := p0_ctx_eq_zero (hinv_all n) hstarted
  subst hc0
  have henabled : ∀ n0, ∃ m, n0 ≤ m ∧ Enabled (M0.code p0) (M0.decl p0) h (state m) 0 :=
    fun n0 => ⟨n0, Nat.le_refl n0, p0_enabled_zero hf hcpu (hinv_all n0)⟩
  set a := max n N with hadef
  have hna : n ≤ a := Nat.le_max_left n N
  have hNa : N ≤ a := Nat.le_max_right n N
  obtain ⟨m1, ham1, r1, vv1, d1, cell1, w1, _rd1, hlab1⟩ := hfair 0 henabled a
  have hstep1 : CStep (M0.code p0) (M0.decl p0) h (state m1)
      (some (.act 0 r1 vv1 d1 cell1 w1 _rd1)) (state (m1 + 1)) := by
    rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
    · rwa [hlab1] at hstep
    · rw [hwait] at hlab1
      cases hlab1
  obtain ⟨-, hform1⟩ := act_form_p0 hf hcpu (hinv_all m1) hstep1 rfl
  have key : ∀ m0, ((state m0).ctl 0).pc = 4 → m1 ≤ m0 →
      ∃ m, n ≤ m ∧ (AdvancesAt (M0.code p0) (deviceCtx p0) (M0.decl p0).outside state label m 0 ∨
        (state m).ref.ended 0 = true ∨
          ∃ t, n ≤ t ∧ t ≤ m ∧ label t = some (.env .crash)) := by
    intro m0 hpc4 hm0
    classical
    have hex : ∃ m, m0 ≤ m ∧ ActsAt label m 0 := hfair 0 henabled m0
    set m2 := Nat.find hex with hm2def
    have hm2 : m0 ≤ m2 ∧ ActsAt label m2 0 := Nat.find_spec hex
    obtain ⟨r2, vv2, d2, cell2, w2, _rd2, hlab2⟩ := hm2.2
    have hpc_all : ∀ k, m0 ≤ k → k ≤ m2 → ((state k).ctl 0).pc = 4 := by
      intro k hk1 hk2
      induction k, hk1 using Nat.le_induction with
      | base =>
        exact hpc4
      | succ k hk1 ih =>
        have hk2' : k ≤ m2 := by omega
        have hih := ih (by omega)
        rcases hinf.2 k with hstep | ⟨-, hwait⟩
        · have hnoact : ∀ r vv d cell w rd, label k ≠ some (.act 0 r vv d cell w rd) := by
            intro r vv d cell w _rd heq
            exact Nat.find_min hex (by omega) ⟨hk1, ⟨r, vv, d, cell, w, _rd, heq⟩⟩
          have hnocrash : label k ≠ some (.env .crash) :=
            (hN k (Nat.le_trans hNa (Nat.le_trans ham1 (Nat.le_trans hm0 hk1)))).2.2
          have hpres := pc_preserved_p0 hf hcpu (hinv_all k) hstep hnoact hnocrash
          rw [hpres, hih]
        · rw [hwait]
          exact hih
    have hpc2 : ((state m2).ctl 0).pc = 4 := hpc_all m2 hm2.1 (Nat.le_refl m2)
    have hstep2 : CStep (M0.code p0) (M0.decl p0) h (state m2)
        (some (.act 0 r2 vv2 d2 cell2 w2 _rd2)) (state (m2 + 1)) := by
      rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
      · rwa [hlab2] at hstep
      · rw [hwait] at hlab2
        cases hlab2
    obtain ⟨-, hform2⟩ := act_form_p0 hf hcpu (hinv_all m2) hstep2 rfl
    rcases hform2 with ⟨hpc3, -, -⟩ | ⟨-, hr2, -⟩ | ⟨hpc5, -, -⟩
    · rw [hpc2] at hpc3
      cases hpc3
    · subst hr2
      exact ⟨m2, Nat.le_trans hna (Nat.le_trans ham1 (Nat.le_trans hm0 hm2.1)), Or.inl (Or.inl
        ⟨.send 0 ⟨0, 0, 0⟩ 0 false none, vv2, d2, cell2, w2, _rd2, hlab2, rfl, True.intro⟩)⟩
    · rw [hpc2] at hpc5
      cases hpc5
  rcases hform1 with ⟨hpc3, hr1, hvv1⟩ | ⟨-, hr1, -⟩ | ⟨hpc5, hr1, hvv1⟩
  · subst hr1
    subst hvv1
    have hpc_next : ((state (m1 + 1)).ctl 0).pc = 4 :=
      act_const_pc_p0 hf hcpu (hinv_all m1) hpc3 hstep1
    exact key (m1 + 1) hpc_next (Nat.le_succ m1)
  · subst hr1
    exact ⟨m1, Nat.le_trans hna ham1, Or.inl (Or.inl
      ⟨.send 0 ⟨0, 0, 0⟩ 0 false none, vv1, d1, cell1, w1, _rd1, hlab1, rfl, True.intro⟩)⟩
  · classical
    subst hr1
    subst hvv1
    have hpc_next : ((state (m1 + 1)).ctl 0).pc = 3 :=
      act_jump_pc_p0 hf hcpu (hinv_all m1) hpc5 hstep1
    have hex2 : ∃ m, m1 + 1 ≤ m ∧ ActsAt label m 0 := hfair 0 henabled (m1 + 1)
    set m2 := Nat.find hex2 with hm2def
    have hm2 : m1 + 1 ≤ m2 ∧ ActsAt label m2 0 := Nat.find_spec hex2
    obtain ⟨r2, vv2, d2, cell2, w2, _rd2, hlab2⟩ := hm2.2
    have hpc_all : ∀ k, m1 + 1 ≤ k → k ≤ m2 → ((state k).ctl 0).pc = 3 := by
      intro k hk1 hk2
      induction k, hk1 using Nat.le_induction with
      | base =>
        exact hpc_next
      | succ k hk1 ih =>
        have hk2' : k ≤ m2 := by omega
        have hih := ih (by omega)
        rcases hinf.2 k with hstep | ⟨-, hwait⟩
        · have hnoact : ∀ r vv d cell w rd, label k ≠ some (.act 0 r vv d cell w rd) := by
            intro r vv d cell w _rd heq
            exact Nat.find_min hex2 (by omega) ⟨hk1, ⟨r, vv, d, cell, w, _rd, heq⟩⟩
          have hnocrash : label k ≠ some (.env .crash) :=
            (hN k (Nat.le_trans hNa (Nat.le_trans ham1 (Nat.le_trans (Nat.le_succ m1) hk1)))).2.2
          have hpres := pc_preserved_p0 hf hcpu (hinv_all k) hstep hnoact hnocrash
          rw [hpres, hih]
        · rw [hwait]
          exact hih
    have hpc2 : ((state m2).ctl 0).pc = 3 := hpc_all m2 hm2.1 (Nat.le_refl m2)
    have hstep2 : CStep (M0.code p0) (M0.decl p0) h (state m2)
        (some (.act 0 r2 vv2 d2 cell2 w2 _rd2)) (state (m2 + 1)) := by
      rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
      · rwa [hlab2] at hstep
      · rw [hwait] at hlab2
        cases hlab2
    obtain ⟨-, hform2⟩ := act_form_p0 hf hcpu (hinv_all m2) hstep2 rfl
    rcases hform2 with ⟨hpc3, hr2, hvv2⟩ | ⟨hpc4, -, -⟩ | ⟨hpc5, -, -⟩
    · subst hr2
      subst hvv2
      have hpc_next4 : ((state (m2 + 1)).ctl 0).pc = 4 :=
        act_const_pc_p0 hf hcpu (hinv_all m2) hpc3 hstep2
      exact key (m2 + 1) hpc_next4 (by omega)
    · rw [hpc2] at hpc4
      cases hpc4
    · rw [hpc2] at hpc5
      cases hpc5

end Gabbro.Core.Goal
