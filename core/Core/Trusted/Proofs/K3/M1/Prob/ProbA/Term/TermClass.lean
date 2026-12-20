module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.TermInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermActA
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermActB
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermActC
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Step classification at `p_term`: every step of machine A from an invariant
  state keeps the invariant; an acting step takes the successor address
  (except at the two branches), increases register `3` exactly at the
  increment, and ends the context exactly at the stop; a receive, write-back,
  transient run and noise preserve the control and the ended flag.
-/

/-- An outside step at `p_term` is a receive of context `0`, a crash or a
    write-back. -/
theorem outside_term_class {hw : Hw} (hf : hw.faults = false) {s : State} (hs : RefCore s)
    {r : Step}
    (hOut : OutsideStep (Decl.ofText p_term) hw hw.confined hw.faults hw.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
      ∃ l, r = .writeBack l := by
  have hout := term_decl_outside
  have hqlab := term_decl_qlabel
  have hpend : s.devPending = [] := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases r <;> simp only [OutsideStep, hout, hf, Bool.false_eq_true, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · have hst := hOut.1
      rw [hs.1] at hst
      simp only [decide_eq_true_eq] at hst
      exact hst
    · have hl := hOut.2.1
      rw [hqlab] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · obtain ⟨c, ev, hm, -⟩ := hOut.2
    rw [hpend] at hm
    cases hm

/-- The invariant after a crash: the start phase. -/
theorem invTerm_crash {u : CSys} (hu : TermInv u) :
    TermInv ⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_term),
      u.uarch, u.timeline⟩ := by
  obtain ⟨hcore, -, -, -, -, -⟩ := hu
  refine ⟨refCore_crash hcore, fun c _ => rfl, fun c _ => rfl, rfl, rfl,
    Or.inl ⟨?_, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩⟩
  show (Ctl.init (elaborateText p_term) 0).pc = pTermD.length
  simp only [Ctl.init, term_entry_elab]

/-- Step classification at `p_term`. -/
theorem term_class {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : TermInv u) {e : Option CEv} {v : CSys}
    (hs : CStep (elaborateText p_term) (Decl.ofText p_term) hw u e v) :
    TermInv v ∧
    (∀ r vv d cell w rd, e = some (.act 0 r vv d cell w rd) →
      (r = none ∨ (∃ q, r = some (.ask 0 q)) ∨ r = some (.endCtx 0)) ∧
      u.ref.ended 0 = false ∧
      ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨
        ((u.ctl 0).pc = pTermD.length + 6 ∧ (u.ctl 0).reg 2 ≠ 0 ∧ (v.ctl 0).pc = pTermD.length + 10) ∨
        ((u.ctl 0).pc = pTermD.length + 9 ∧ (u.ctl 0).reg 6 ≠ 0 ∧ (v.ctl 0).pc = pTermD.length + 4) ∨
        ((u.ctl 0).pc = pTermD.length + 10 ∧ (v.ctl 0).pc = pTermD.length + 10)) ∧
      (((u.ctl 0).pc = pTermD.length + 7 → (v.ctl 0).reg 3 = (u.ctl 0).reg 3 + 1) ∧
        ((u.ctl 0).pc ≠ pTermD.length + 7 → (v.ctl 0).reg 3 = (u.ctl 0).reg 3)) ∧
      (((u.ctl 0).pc = pTermD.length + 10 → v.ref.ended 0 = true) ∧
        ((u.ctl 0).pc ≠ pTermD.length + 10 → v.ref.ended 0 = u.ref.ended 0))) ∧
    (∀ m, e = some (.env (.recv 0 m)) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      (m.qid = 0 → newestReceived v.ref 0 0 = some m) ∧
      (m.qid ≠ 0 → newestReceived v.ref 0 0 = newestReceived u.ref 0 0)) ∧
    (∀ l, e = some (.env (.writeBack l)) → v.ctl = u.ctl ∧
      v.ref.ended 0 = u.ref.ended 0 ∧ newestReceived v.ref 0 0 = newestReceived u.ref 0 0) ∧
    (∀ c pc n cell w sc ds, e = some (.spec c pc n cell w sc ds) → v.ctl = u.ctl ∧
      v.ref.ended 0 = u.ref.ended 0 ∧ newestReceived v.ref 0 0 = newestReceived u.ref 0 0) ∧
    (∀ cell w, e = some (.noise cell w) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      newestReceived v.ref 0 0 = newestReceived u.ref 0 0) := by
  have hu' := hu
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, hend, -⟩
    · have h := term_act_ask hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have h := term_act_const3 hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have h := term_act_const4 hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have h := term_act_const5 hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have h := term_act_take hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have h := term_act_msgPayload hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have h := term_act_branch9 hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have h := term_act_add hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have h := term_act_sub hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have h := term_act_branch12 hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have h := term_act_stop hu' hpc (CStep.act hfin hout hstarted hended hinstr hexec)
      refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact h.2 _ _ _ _ _ _ rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · rw [hend] at hended
      cases hended
  | env hout =>
    rcases outside_term_class hf hcore hout with (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      refine ⟨invTerm_of_ctl_received hu' rfl (fun c => rfl)
        (fun p hp => List.mem_append_left _ hp) (refCore_recv hcore hl hp), ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        cases heq
      · intro m' heq
        simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        refine ⟨rfl, rfl, ?_, ?_⟩
        · intro hqid
          have h := newestReceived_recv (s := u.ref) (c := 0) (m := m)
          rw [hqid] at h
          exact h
        · intro hne
          exact newestReceived_recv_ne hne
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact invTerm_crash hu'
      · intro r vv d cell w rd heq
        cases heq
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · refine ⟨invTerm_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp)
        (refCore_writeBack hcore l), ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        cases heq
      · intro m heq; cases heq
      · intro l' heq
        simp only [Option.some.injEq, CEv.env.injEq, Step.writeBack.injEq] at heq
        obtain rfl := heq
        exact ⟨rfl, rfl, rfl⟩
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨invTerm_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp) ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · exact refCore_spec hcore 0 pcS nS (hw.timingCell (u.ref.dom 0)) wS dsS scS
    · intro r vv d cell w rd heq
      cases heq
    · intro m heq; cases heq
    · intro l heq; cases heq
    · intro c pc n cell w sc ds heq
      simp only [Option.some.injEq, CEv.spec.injEq] at heq
      obtain ⟨-, -, -, -, -, -, -⟩ := heq
      exact ⟨rfl, rfl, rfl⟩
    · intro cell w heq; cases heq
  | noise htouches =>
    refine ⟨invTerm_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp) hcore, ?_, ?_, ?_,
      ?_, ?_⟩
    · intro r vv d cell w rd heq
      cases heq
    · intro m heq; cases heq
    · intro l heq; cases heq
    · intro c pc n cell w sc ds heq; cases heq
    · intro cell w heq
      simp only [Option.some.injEq, CEv.noise.injEq] at heq
      obtain ⟨-, -⟩ := heq
      exact ⟨rfl, rfl, rfl⟩
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1
