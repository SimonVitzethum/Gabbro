module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.GuaranteesA
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Continuation and progress over machine A for the F1 family (assignment K3-W1a): from
  every reached state context `0` waits for nothing and reaches its send within one jump,
  and on a fair infinite run it sends within two of its own acts after the last fault,
  glitch and crash.  The classification used is the fault-allowing one of `RunsA`, so the
  legs hold also for `p_fault` on faulting hardware.  Adapted from `Proofs/K3/A/ProgressA.lean`.
-/

/-- Continuation over A for the F1 family: every reached, started, unended context of the F1 family -- only
    context `0` can have started -- reaches a synchronising send step within one extension
    step (the jump, at address `1`), with no crash, fault or register fault in between; it
    never waits for the outside. -/
theorem f1_continues {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    {h : Hw} (hc : h.cpuFaults = false) (hstable : h.stableHw = true) :
    M.Continues p h := by
  intro es u c hr hstarted _ _ _
  have hinv : F1Inv (M.decl p) K u :=
    (f1_class_prog hF.cases hF.entry hF.outside hdom hdur hc hstable hr).1
  have hc0 : c = 0 := f1_ctx_eq_zero hinv hstarted
  subst hc0
  obtain (hpc | hpc) := hinv.2.1
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := f1_send_step hF hc hinv hpc
    refine Or.inr ⟨[], u, .send 0 ⟨0, Ls, 0⟩ Ch false none, true, d, cell, w, false, v,
      ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
      fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
  · obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ := f1_jump_step hF hc hinv hpc
    obtain ⟨d, cell, w, v, hstep, -, -⟩ := f1_send_step hF hc hinv1 hpc1
    refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false)], v1,
      .send 0 ⟨0, Ls, 0⟩ Ch false none, true, d, cell, w, false, v,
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

/-- Progress over A for the F1 family: on an infinite run on which hardware and host are fair, context
    `0` sends after the last fault, glitch and crash -- its first act there is a send, or a
    jump whose next act (fairness again) is a send, since between its acts only receives,
    transient runs and noise occur and none of them changes its address. -/
theorem f1_progresses {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    {h : Hw} (hc : h.cpuFaults = false) (hstable : h.stableHw = true) :
    ∀ state label, IsInfRun (M.code p) (M.decl p) h (M.init p) state label →
      FairRun (M.code p) (M.decl p) h state label → M.Progresses p state label := by
  intro state label hinf hfair htail n c hstarted _ _ _
  obtain ⟨N, hN⟩ := htail
  have hinv_all : ∀ m, F1Inv (M.decl p) K (state m) := by
    intro m
    induction m with
    | zero =>
      rw [hinf.1]
      exact f1Inv_init hF.entry hdom hdur
    | succ m ih =>
      rcases hinf.2 m with hstep | ⟨-, hwait⟩
      · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hstable ih hstep).1
      · rw [hwait]
        exact ih
  have hc0 : c = 0 := f1_ctx_eq_zero (hinv_all n) hstarted
  subst hc0
  have henabled : ∀ n0, ∃ m, n0 ≤ m ∧ Enabled (M.code p) (M.decl p) h (state m) 0 :=
    fun n0 => ⟨n0, Nat.le_refl n0, f1_enabled_zero hF hc (hinv_all n0)⟩
  set a := max n N with hadef
  have hna : n ≤ a := Nat.le_max_left n N
  have hNa : N ≤ a := Nat.le_max_right n N
  obtain ⟨m1, ham1, r1, vv1, d1, cell1, w1, _rd1, hlab1⟩ := hfair 0 henabled a
  have hstep1 : CStep (M.code p) (M.decl p) h (state m1)
      (some (.act 0 r1 vv1 d1 cell1 w1 _rd1)) (state (m1 + 1)) := by
    rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
    · rwa [hlab1] at hstep
    · rw [hwait] at hlab1
      cases hlab1
  obtain ⟨-, hform1⟩ := f1_act_form hF hc (hinv_all m1) hstep1 rfl
  rcases hform1 with ⟨-, hr1, -⟩ | ⟨hpcj, hr1, hvv1⟩
  · subst hr1
    exact ⟨m1, Nat.le_trans hna ham1, Or.inl (Or.inl
      ⟨.send 0 ⟨0, Ls, 0⟩ Ch false none, vv1, d1, cell1, w1, _rd1, hlab1, rfl, True.intro⟩)⟩
  · classical
    subst hr1
    subst hvv1
    have hpc_next : ((state (m1 + 1)).ctl 0).pc = K :=
      f1_act_jump_pc hF hc (hinv_all m1) hstep1
    have hex2 : ∃ m, m1 + 1 ≤ m ∧ ActsAt label m 0 := hfair 0 henabled (m1 + 1)
    set m2 := Nat.find hex2 with hm2def
    have hm2 : m1 + 1 ≤ m2 ∧ ActsAt label m2 0 := Nat.find_spec hex2
    obtain ⟨r2, vv2, d2, cell2, w2, _rd2, hlab2⟩ := hm2.2
    have hpc_all : ∀ k, m1 + 1 ≤ k → k ≤ m2 → ((state k).ctl 0).pc = K := by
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
          have hpres := f1_pc_preserved hF hc (hinv_all k) hstep hnoact hnocrash
          rw [hpres, hih]
        · rw [hwait]
          exact hih
    have hpc2 : ((state m2).ctl 0).pc = K := hpc_all m2 hm2.1 (Nat.le_refl m2)
    have hstep2 : CStep (M.code p) (M.decl p) h (state m2)
        (some (.act 0 r2 vv2 d2 cell2 w2 _rd2)) (state (m2 + 1)) := by
      rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
      · rwa [hlab2] at hstep
      · rw [hwait] at hlab2
        cases hlab2
    obtain ⟨-, hform2⟩ := f1_act_form hF hc (hinv_all m2) hstep2 rfl
    rcases hform2 with ⟨-, hr2, -⟩ | ⟨hpcj2, -, -⟩
    · subst hr2
      exact ⟨m2, Nat.le_trans hna (Nat.le_trans ham1 (Nat.le_trans (Nat.le_succ m1) hm2.1)), Or.inl (Or.inl
        ⟨.send 0 ⟨0, Ls, 0⟩ Ch false none, vv2, d2, cell2, w2, _rd2, hlab2, rfl, True.intro⟩)⟩
    · have hcontra : K = K + 1 := hpc2.symm.trans hpcj2
      omega


/-- The Continues leg for `p_det`. -/
theorem k3m1_p_det_continues {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_det h) (hc : h.cpuFaults = false) :
    M.Continues p_det h :=
  f1_continues (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1)
    pDet_domains pDet_text.2.2.2.2 hc (hrows.1 29 (by rw [pDet_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (hrows.1 29 (by rw [pDet_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- The Progresses leg for `p_det`. -/
theorem k3m1_p_det_progresses {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_det h) (hc : h.cpuFaults = false) :
    ∀ state label, IsInfRun (M.code p_det) (M.decl p_det) h (M.init p_det) state label →
      FairRun (M.code p_det) (M.decl p_det) h state label → M.Progresses p_det state label :=
  f1_progresses (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1)
    pDet_domains pDet_text.2.2.2.2 hc

/-- The Continues leg for `p_fault`. -/
theorem k3m1_p_fault_continues {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_fault h) (hc : h.cpuFaults = false) :
    M.Continues p_fault h :=
  f1_continues (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1)
    pFault_domains pFault_text.2.2.2.2 hc (hrows.1 29 (by rw [pFault_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (hrows.1 29 (by rw [pFault_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- The Progresses leg for `p_fault`. -/
theorem k3m1_p_fault_progresses {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_fault h) (hc : h.cpuFaults = false) :
    ∀ state label, IsInfRun (M.code p_fault) (M.decl p_fault) h (M.init p_fault) state label →
      FairRun (M.code p_fault) (M.decl p_fault) h state label → M.Progresses p_fault state label :=
  f1_progresses (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1)
    pFault_domains pFault_text.2.2.2.2 hc

/-- The Continues leg for `p_share`. -/
theorem k3m1_p_share_continues {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_share h) (hc : h.cpuFaults = false) :
    M.Continues p_share h :=
  f1_continues (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1)
    pShare_domains pShare_text.2.2.2.2 hc (hrows.1 29 (by rw [pShare_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (hrows.1 29 (by rw [pShare_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- The Progresses leg for `p_share`. -/
theorem k3m1_p_share_progresses {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_share h) (hc : h.cpuFaults = false) :
    ∀ state label, IsInfRun (M.code p_share) (M.decl p_share) h (M.init p_share) state label →
      FairRun (M.code p_share) (M.decl p_share) h state label → M.Progresses p_share state label :=
  f1_progresses (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1)
    pShare_domains pShare_text.2.2.2.2 hc

/-- The Continues leg for `p_secret`. -/
theorem k3m1_p_secret_continues {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_secret h) (hc : h.cpuFaults = false) :
    M.Continues p_secret h :=
  f1_continues (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1)
    pSecret_domains pSecret_text.2.2.2.2 hc (hrows.1 29 (by rw [pSecret_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (hrows.1 29 (by rw [pSecret_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- The Progresses leg for `p_secret`. -/
theorem k3m1_p_secret_progresses {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_secret h) (hc : h.cpuFaults = false) :
    ∀ state label, IsInfRun (M.code p_secret) (M.decl p_secret) h (M.init p_secret) state label →
      FairRun (M.code p_secret) (M.decl p_secret) h state label → M.Progresses p_secret state label :=
  f1_progresses (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1)
    pSecret_domains pSecret_text.2.2.2.2 hc

/-- The Continues leg for `p_blind`. -/
theorem k3m1_p_blind_continues {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_blind h) (hc : h.cpuFaults = false) :
    M.Continues p_blind h :=
  f1_continues (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry pBlind_declFacts.1)
    pBlind_domains pBlind_text.2.2.2.2 hc (hrows.1 29 (by rw [pBlind_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) (hrows.1 29 (by rw [pBlind_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))

/-- The Progresses leg for `p_blind`. -/
theorem k3m1_p_blind_progresses {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_blind h) (hc : h.cpuFaults = false) :
    ∀ state label, IsInfRun (M.code p_blind) (M.decl p_blind) h (M.init p_blind) state label →
      FairRun (M.code p_blind) (M.decl p_blind) h state label → M.Progresses p_blind state label :=
  f1_progresses (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry pBlind_declFacts.1)
    pBlind_domains pBlind_text.2.2.2.2 hc

/-- The shares leg for `p_share`: context `0` never waits (its only instructions are the
    send and the jump), reaches a synchronising send within two extension steps from any
    reached state, and on a boundedly fair run with finitely many crashes it advances
    within `3 * k` steps. -/
theorem k3m1_p_share_sharesKept {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_share h) (hc : h.cpuFaults = false) :
    SharesKept (M.code p_share) (M.decl p_share) h (M.init p_share) (deviceCtx p_share) := by
  have hF : F1Facts (M.code p_share) (M.decl p_share) 4 0 0 :=
    f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1
  have hu0 : F1Inv (M.decl p_share) 4 (M.init p_share) :=
    f1Inv_init hF.entry pShare_domains pShare_text.2.2.2.2
  have hshare0 : (M.decl p_share).share 0 = some 3 := pShare_decl.1
  refine ⟨?_, ?_⟩
  · intro es u c n hreach hstarted _ _ _ hshare _
    have hinv : F1Inv (M.decl p_share) 4 u :=
      (f1_class hF.cases hF.entry hF.outside hc hu0 hreach).1
    have hc0 : c = 0 := f1_ctx_eq_zero hinv hstarted
    subst hc0
    have hdom : u.ref.dom 0 = 0 := hinv.1.2.2.1 0
    rw [hdom, hshare0] at hshare
    simp only [Option.some.injEq] at hshare
    subst hshare
    right
    rcases hinv.2.1 with hpc | hpc
    · obtain ⟨d, cell, w, v, hstep, -, -⟩ := f1_send_step hF hc hinv hpc
      refine ⟨[], u,
        .send 0 ⟨0, 0, 0⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.refl u, ?_, ?_, hstep, rfl, True.intro⟩
      · simp only [List.length_nil]
        exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 1))
      · intro e he
        cases he
    · obtain ⟨d, cell, w, v, hstepj, hinv', hpc'⟩ := f1_jump_step hF hc hinv hpc
      obtain ⟨d2, cell2, w2, t, hsteps, -, -⟩ := f1_send_step hF hc hinv' hpc'
      refine ⟨[some (.act 0 none false d cell w false)], v,
        .send 0 ⟨0, 0, 0⟩ 0 false none, true, d2, cell2, w2, false, t,
        ReachesBy.cons _ hstepj (ReachesBy.refl v), ?_, ?_, hsteps, rfl,
        True.intro⟩
      · simp only [List.length_singleton]
        exact Nat.le_succ 2
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨fun hcon => by simp only [Option.some.injEq, reduceCtorEq] at hcon,
          fun l v hcon => by simp only [Option.some.injEq, reduceCtorEq] at hcon,
          fun c' pc r v cap hcon => by simp only [Option.some.injEq, reduceCtorEq] at hcon⟩
  · intro k state label hinf hbounded hk _ _ i c n hstarted _ _ _ hshare _
    have hinv_all : ∀ m, F1Inv (M.decl p_share) 4 (state m) := by
      intro m
      induction m with
      | zero =>
        rw [hinf.1]
        exact hu0
      | succ m ih =>
        rcases hinf.2 m with hstep | ⟨-, hwait⟩
        · exact (cstep_f1_class hF.cases hF.entry hF.outside hc ih hstep).1
        · rw [hwait]
          exact ih
    have hc0 : c = 0 := f1_ctx_eq_zero (hinv_all i) hstarted
    subst hc0
    have hdom : (state i).ref.dom 0 = 0 := (hinv_all i).1.2.2.1 0
    rw [hdom, hshare0] at hshare
    simp only [Option.some.injEq] at hshare
    subst hshare
    have hex0 : ∀ m, Enabled (M.code p_share) (M.decl p_share) h (state m) 0 :=
      fun m => f1_enabled_zero hF hc (hinv_all m)
    obtain ⟨m1, hm1ge, hm1lt, hact1⟩ := hbounded hk i 0 (fun m _ _ => hex0 m)
    have hk3 : k ≤ 3 * k := by
      rw [Nat.mul_comm]
      exact Nat.le_mul_of_pos_right k (Nat.zero_lt_succ 2)
    have hk3' : k + k ≤ 3 * k := by
      rw [← Nat.two_mul]
      exact Nat.mul_le_mul (Nat.le_succ 2) (Nat.le_refl k)
    have hb1 : m1 < i + 3 * k :=
      Nat.lt_of_lt_of_le hm1lt (Nat.add_le_add_left hk3 i)
    obtain ⟨r1, vv1, d1, cell1, w1, _rd1, hlab1⟩ := hact1
    have hstep1 : CStep (M.code p_share) (M.decl p_share) h (state m1)
        (some (.act 0 r1 vv1 d1 cell1 w1 _rd1)) (state (m1 + 1)) := by
      rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
      · rwa [hlab1] at hstep
      · rw [hwait] at hlab1
        cases hlab1
    obtain ⟨-, hform1⟩ := f1_act_form hF hc (hinv_all m1) hstep1 rfl
    rcases hform1 with ⟨-, hr1, -⟩ | ⟨hpcj, hr1, hvv1⟩
    · subst hr1
      exact ⟨m1, hm1ge, hb1, Or.inl (Or.inl
        ⟨.send 0 ⟨0, 0, 0⟩ 0 false none, vv1, d1, cell1, w1, _rd1, hlab1, rfl, True.intro⟩)⟩
    · classical
      subst hr1
      subst hvv1
      have hpc_next : ((state (m1 + 1)).ctl 0).pc = 4 :=
        f1_act_jump_pc hF hc (hinv_all m1) hstep1
      obtain ⟨mb, hmbge, hmble, hactb⟩ := hbounded hk (m1 + 1) 0 (fun m _ _ => hex0 m)
      have hex2 : ∃ m, m1 + 1 ≤ m ∧ ActsAt label m 0 := ⟨mb, hmbge, hactb⟩
      set m2 := Nat.find hex2 with hm2def
      have hm2 : m1 + 1 ≤ m2 ∧ ActsAt label m2 0 := Nat.find_spec hex2
      have hm2le : m2 ≤ mb := Nat.find_min' hex2 ⟨hmbge, hactb⟩
      have hb2ge : i ≤ m2 := (hm1ge.trans (Nat.le_succ m1)).trans hm2.1
      have hle2 : m1 + 1 + k ≤ i + 3 * k := by
        calc m1 + 1 + k ≤ i + k + k := Nat.add_le_add_right (Nat.succ_le_of_lt hm1lt) k
          _ = i + (k + k) := Nat.add_assoc i k k
          _ ≤ i + 3 * k := Nat.add_le_add_left hk3' i
      have hb2lt : m2 < i + 3 * k :=
        Nat.lt_of_le_of_lt hm2le (Nat.lt_of_lt_of_le hmble hle2)
      have hpc_all : ∀ k1, m1 + 1 ≤ k1 → k1 ≤ m2 →
          ((state k1).ctl 0).pc = 4 ∨
            ∃ t, m1 + 1 ≤ t ∧ t < k1 ∧ label t = some (.env .crash) := by
        intro k1 hk1 hk2
        induction k1, hk1 using Nat.le_induction with
        | base => exact Or.inl hpc_next
        | succ k1 hk1 ih =>
          have hih := ih (Nat.le_of_succ_le hk2)
          rcases hih with hpc_k | ⟨t, ht1, ht2, htcrash⟩
          · rcases hinf.2 k1 with hstep | ⟨-, hwait⟩
            · by_cases hcrashk : label k1 = some (.env .crash)
              · exact Or.inr ⟨k1, hk1, Nat.lt_succ_self k1, hcrashk⟩
              · have hnoact : ∀ r vv d cell w rd,
                    label k1 ≠ some (.act 0 r vv d cell w rd) := by
                  intro r vv d cell w _rd heq
                  exact Nat.find_min hex2 (Nat.lt_of_succ_le hk2)
                    ⟨hk1, ⟨r, vv, d, cell, w, _rd, heq⟩⟩
                have hpres := f1_pc_preserved hF hc (hinv_all k1) hstep hnoact hcrashk
                exact Or.inl (hpres.trans hpc_k)
            · rw [hwait]
              exact Or.inl hpc_k
          · exact Or.inr ⟨t, ht1, Nat.lt_of_lt_of_le ht2 (Nat.le_succ k1), htcrash⟩
      rcases hpc_all m2 hm2.1 (Nat.le_refl m2) with hpc2 | ⟨t, ht1, ht2, htcrash⟩
      · obtain ⟨r2, vv2, d2, cell2, w2, _rd2, hlab2⟩ := hm2.2
        have hstep2 : CStep (M.code p_share) (M.decl p_share) h (state m2)
            (some (.act 0 r2 vv2 d2 cell2 w2 _rd2)) (state (m2 + 1)) := by
          rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
          · rwa [hlab2] at hstep
          · rw [hwait] at hlab2
            cases hlab2
        obtain ⟨-, hform2⟩ := f1_act_form hF hc (hinv_all m2) hstep2 rfl
        rcases hform2 with ⟨-, hr2, -⟩ | ⟨hpcj2, -, -⟩
        · subst hr2
          exact ⟨m2, hb2ge, hb2lt, Or.inl (Or.inl
            ⟨.send 0 ⟨0, 0, 0⟩ 0 false none, vv2, d2, cell2, w2, _rd2, hlab2, rfl, True.intro⟩)⟩
        · have hcontra : (4 : Nat) = 4 + 1 := hpc2.symm.trans hpcj2
          omega
      · exact ⟨m2, hb2ge, hb2lt, Or.inr (Or.inr
          ⟨t, (hm1ge.trans (Nat.le_succ m1)).trans ht1, Nat.le_of_lt ht2, htcrash⟩)⟩

/-- Every offset segment index is at least the offset. -/
theorem f1_idxFrom_ge (c : Ctx) : ∀ (seg bias : Nat) (l : List Ev) {i : Nat},
    i ∈ f1IdxFrom c seg bias l → bias ≤ i := by
  intro seg bias l
  induction l generalizing seg bias with
  | nil =>
    intro i hi
    cases hi
  | cons e l ih =>
    intro i hi
    cases hcrash : f1IsCrash e with
    | true =>
      cases seg with
      | zero =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte] at hi
        cases hi
      | succ m =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte] at hi
        have hge := ih (seg := m) (bias := bias + 1) hi
        omega
    | false =>
      cases seg with
      | zero =>
        cases hcand : f1CandEv c e with
        | true =>
          simp only [f1IdxFrom, hcrash, hcand, ↓reduceIte, Bool.false_eq_true, ite_false,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | hi
          · exact Nat.le_refl _
          · have hge := ih (seg := 0) (bias := bias + 1) hi
            omega
        | false =>
          simp only [f1IdxFrom, hcrash, hcand, ↓reduceIte, Bool.false_eq_true, ite_false,
            List.nil_append] at hi
          have hge := ih (seg := 0) (bias := bias + 1) hi
          omega
      | succ m =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte, Bool.false_eq_true, ite_false,
          show ¬ (m + 1 = 0) by omega, List.nil_append] at hi
        have hge := ih (seg := m + 1) (bias := bias + 1) hi
        omega

/-- The offset segment indices are sorted. -/
theorem f1_idxFrom_sorted (c : Ctx) : ∀ (seg bias : Nat) (l : List Ev),
    (f1IdxFrom c seg bias l).Pairwise (· < ·) := by
  intro seg bias l
  induction l generalizing seg bias with
  | nil => exact List.Pairwise.nil
  | cons e l ih =>
    cases hcrash : f1IsCrash e with
    | true =>
      cases seg with
      | zero =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte]
        exact List.Pairwise.nil
      | succ m =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte]
        exact ih (seg := m) (bias := bias + 1)
    | false =>
      cases seg with
      | zero =>
        cases hcand : f1CandEv c e with
        | true =>
          simp only [f1IdxFrom, hcrash, hcand, ↓reduceIte, Bool.false_eq_true, ite_false]
          rw [List.pairwise_append]
          refine ⟨List.Pairwise.cons (fun a ha => by cases ha) List.Pairwise.nil,
            ih (seg := 0) (bias := bias + 1), ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at ha
          have hge := f1_idxFrom_ge c 0 (bias + 1) l hb
          omega
        | false =>
          simp only [f1IdxFrom, hcrash, hcand, ↓reduceIte, Bool.false_eq_true, ite_false,
            List.nil_append]
          exact ih (seg := 0) (bias := bias + 1)
      | succ m =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte, Bool.false_eq_true, ite_false,
          show ¬ (m + 1 = 0) by omega, List.nil_append]
        exact ih (seg := m + 1) (bias := bias + 1)


end Gabbro.Core.Goal.M1.FamA
