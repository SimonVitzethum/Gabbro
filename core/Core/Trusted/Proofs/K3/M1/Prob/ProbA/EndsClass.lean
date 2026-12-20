module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Step classification at `p_ends`: every step of machine A from an invariant
  state keeps the invariant; an acting step preserves the newest answer to
  question `0` and (except at the message payload address, respectively the
  two take addresses) register `2`, respectively the message register; a
  receive, write-back, transient run and noise preserve the control, the
  ended flag and, except for a receive of question `0`, the newest answer.
-/

/-- A received answer in a core state carries a word payload. -/
theorem refCore_payload_lt {s : State} (hs : RefCore s) {m : Msg}
    (hm : (0, m) ∈ s.received) : m.payload < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h17, _, _⟩ := hs
  exact (h17 (0, m) hm).2.2

/-- An outside step at `p_ends` is a receive of context `0`, a crash or a
    write-back. -/
theorem outside_ends_class {hw : Hw} (hf : hw.faults = false) {s : State} (hs : RefCore s)
    {r : Step}
    (hOut : OutsideStep (Decl.ofText p_ends) hw hw.confined hw.faults hw.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
      ∃ l, r = .writeBack l := by
  have hout := ends_decl_outside
  have hqlab := ends_decl_qlabel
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

/-- The invariant is preserved by a successor with the same control and ended
    flags and at least the same received answers, over a core reference state. -/
theorem invEnds_of_ctl_received {u v : CSys} (hu : InvEnds u) (hctl : v.ctl = u.ctl)
    (hended : ∀ c, v.ref.ended c = u.ref.ended c)
    (hrcv : ∀ p, p ∈ u.ref.received → p ∈ v.ref.received) (hcore : RefCore v.ref) :
    InvEnds v := by
  obtain ⟨_, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hctl0 : v.ctl 0 = u.ctl 0 := congrFun hctl 0
  refine ⟨hcore, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [hctl]
    exact hctlOther c hc
  · intro c hc
    rw [hended]
    exact hendedOther c hc
  · rw [hctl0]
    exact hreg0
  · rw [hctl0]
    exact hreg1
  · rcases hphase with ⟨hpc, hreg2, hmsg, hend, -⟩ | ⟨hpc, hreg2, hmsg, hend, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, -⟩ | ⟨hpc, hreg2, hmsg, hend, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, -⟩ | ⟨hpc, hreg2, hmsg, hend, hextra⟩ |
      ⟨hpc, hreg2, hmsg, hend, hextra⟩ | ⟨hpc, hreg2, hmsg, hend, hextra⟩ |
      ⟨hpc, hreg2, hmsg, hend, -⟩
    · exact Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2,
        by rw [hctl0]; exact hmsg, by rw [hended]; exact hend, True.intro⟩
    · exact Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2,
        by rw [hctl0]; exact hmsg, by rw [hended]; exact hend, True.intro⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2, ?_,
        by rw [hended]; exact hend, True.intro⟩))
      rcases hmsg with h | ⟨m', hm', hmem, hqid⟩
      · exact Or.inl (by rw [hctl0]; exact h)
      · exact Or.inr ⟨m', by rw [hctl0]; exact hm', hrcv _ hmem, hqid⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, ?_, ?_,
        by rw [hended]; exact hend, True.intro⟩)))
      · rw [hctl0]
        exact hreg2
      · rcases hmsg with h | ⟨m', hm', hmem, hqid⟩
        · exact Or.inl (by rw [hctl0]; exact h)
        · exact Or.inr ⟨m', by rw [hctl0]; exact hm', hrcv _ hmem, hqid⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact hreg2, by rw [hctl0]; exact hmsg, by rw [hended]; exact hend,
        True.intro⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact hreg2, ?_, by rw [hended]; exact hend, ?_⟩)))))
      · rcases hmsg with h | ⟨m', hm', hmem, hqid⟩
        · exact Or.inl (by rw [hctl0]; exact h)
        · exact Or.inr ⟨m', by rw [hctl0]; exact hm', hrcv _ hmem, hqid⟩
      · obtain ⟨m', hmem, hqid, hpay⟩ := hextra
        exact ⟨m', hrcv _ hmem, hqid, by rw [hctl0]; exact hpay⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact hreg2, ?_, by rw [hended]; exact hend, ?_⟩))))))
      · rcases hmsg with h | ⟨m', hm', hmem, hqid⟩
        · exact Or.inl (by rw [hctl0]; exact h)
        · exact Or.inr ⟨m', by rw [hctl0]; exact hm', hrcv _ hmem, hqid⟩
      · obtain ⟨m', hmem, hqid, hpay⟩ := hextra
        exact ⟨m', hrcv _ hmem, hqid, by rw [hctl0]; exact hpay⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2, ?_, by rw [hended]; exact hend,
        ?_⟩)))))))
      · rcases hmsg with h | ⟨m', hm', hmem, hqid⟩
        · exact Or.inl (by rw [hctl0]; exact h)
        · exact Or.inr ⟨m', by rw [hctl0]; exact hm', hrcv _ hmem, hqid⟩
      · obtain ⟨m', hmem, hqid, hpay⟩ := hextra
        exact ⟨m', hrcv _ hmem, hqid, by rw [hctl0]; exact hpay⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2, by rw [hctl0]; exact hmsg,
        by rw [hended]; exact hend, True.intro⟩)))))))

/-- The invariant after a crash: the start phase. -/
theorem invEnds_crash {u : CSys} (hu : InvEnds u) :
    InvEnds ⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_ends),
      u.uarch, u.timeline⟩ := by
  obtain ⟨hcore, -, -, -, -, -⟩ := hu
  refine ⟨refCore_crash hcore, fun c _ => rfl, fun c _ => rfl, rfl, rfl,
    Or.inl ⟨?_, rfl, rfl, rfl, True.intro⟩⟩
  show (Ctl.init (elaborateText p_ends) 0).pc = pEndsD.length
  simp only [Ctl.init, ends_entry_elab]

/-- Step classification at `p_ends`. -/
theorem ends_class {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvEnds u) {e : Option CEv} {v : CSys}
    (hs : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u e v) :
    InvEnds v ∧
    (∀ r vv d cell w rd, e = some (.act 0 r vv d cell w rd) →
      newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧ u.ref.ended 0 = false ∧
      ((v.ctl 0).reg 2 = (u.ctl 0).reg 2 ∨ (u.ctl 0).pc = pEndsD.length + 2) ∧
      ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = pEndsD.length + 1 ∨ (u.ctl 0).pc = pEndsD.length + 5)) ∧
    (∀ m, e = some (.env (.recv 0 m)) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      (m.qid = 0 → newestReceived v.ref 0 0 = some m) ∧
      (m.qid ≠ 0 → newestReceived v.ref 0 0 = newestReceived u.ref 0 0)) ∧
    (∀ l, e = some (.env (.writeBack l)) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      newestReceived v.ref 0 0 = newestReceived u.ref 0 0) ∧
    (∀ c pc n cell w sc ds, e = some (.spec c pc n cell w sc ds) → v.ctl = u.ctl ∧
      v.ref.ended 0 = u.ref.ended 0 ∧ newestReceived v.ref 0 0 = newestReceived u.ref 0 0) ∧
    (∀ cell w, e = some (.noise cell w) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      newestReceived v.ref 0 0 = newestReceived u.ref 0 0) := by
  have hu' := hu
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hstarted0 : u.ref.started 0 = true := by
    rw [hcore.1]
    rfl
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    rcases hphase with ⟨hpc, hreg2, hmsg, hend, -⟩ | ⟨hpc, hreg2, hmsg, hend, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, -⟩ | ⟨hpc, hreg2, hmsg, hend, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, -⟩ | ⟨hpc, hreg2, hmsg, hend, hextra⟩ |
      ⟨hpc, hreg2, hmsg, hend, hextra⟩ | ⟨hpc, hreg2, hmsg, hend, hextra⟩ |
      ⟨hpc, hreg2, hmsg, hend, -⟩
    · -- ask at `2` to `3`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc => (updAtOther _ _ hc).trans (hctlOther c hc),
        fun c hc => hendedOther c hc, hreg0, hreg1,
        Or.inr (Or.inl ⟨?_, hreg2, hmsg, hend, True.intro⟩)⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- take at `7` to `8`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg0A : ((u.ctl 0).atJoin (elaborateText p_ends)).reg 0 = 0 := hreg0
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inl ⟨?_, hreg2, ?_, hend, True.intro⟩))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_ends)).msg 1
          (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_ends)).reg 0)) 1 = none ∨
        ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_ends)).msg 1
          (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_ends)).reg 0)) 1 = some m ∧
          (0, m) ∈ u.ref.received ∧ m.qid = 0
        rw [updAtSelf, hreg0A]
        cases hnew : newestReceived u.ref 0 0 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inr (Or.inl hpc)⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- message payload at `4` to `5`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, hmsg, hend, True.intro⟩)))⟩, ?_, ?_, ?_, ?_,
        ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_ends)).reg 2 ((((u.ctl 0).atJoin (elaborateText p_ends)).msg 1).elim 0 Msg.payload % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 2)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_ends)).reg 2 ((((u.ctl 0).atJoin (elaborateText p_ends)).msg 1).elim 0 Msg.payload % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 2)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_ends)).reg 2
          ((((u.ctl 0).atJoin (elaborateText p_ends)).msg 1).elim 0 Msg.payload % 2 ^ 64) 2 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        rw [updAtSelf]
        show (((u.ctl 0).msg 1).elim 0 Msg.payload) % 2 ^ 64 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        cases hmsg1 : (u.ctl 0).msg 1 with
        | none => rfl
        | some m =>
          rw [Nat.mod_eq_of_lt]
          rcases hmsg with hnone | ⟨m', hm', hmem, -⟩
          · rw [hmsg1] at hnone
            cases hnone
          · obtain rfl : m' = m := by
              rw [hmsg1] at hm'
              simp only [Option.some.injEq] at hm'
              exact hm'.symm
            exact refCore_payload_lt hcore hmem
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inr hpc, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- branch at `5`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken _ _ hreg =>
        have hreg2ne : (u.ctl 0).reg 2 ≠ 0 := hreg
        refine ⟨⟨?_,
          fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
          fun c hc2 => hendedOther c hc2, hreg0, hreg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hreg2ne, hmsg, hend,
            ?_⟩)))))⟩, ?_, ?_, ?_, ?_, ?_⟩
        · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
        · rcases hmsg with hnone | ⟨m', hm', hmem, hqid⟩
          · rw [hnone] at hreg2
            exact absurd hreg2 hreg2ne
          · exact ⟨m', hmem, hqid, by rw [hm'] at hreg2; exact hreg2.symm⟩
        · intro r vv d cell w rd heq
          simp only [Option.some.injEq, CEv.act.injEq] at heq
          obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
        · intro m heq
          cases heq
        · intro l heq
          cases heq
        · intro c pc n cell w sc ds heq
          cases heq
        · intro cell w heq
          cases heq
      | branchNext _ _ hreg =>
        have hreg20 : (u.ctl 0).reg 2 = 0 := hreg
        refine ⟨⟨?_,
          fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
          fun c hc2 => hendedOther c hc2, hreg0, hreg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hreg20, ?_, hend,
            True.intro⟩))))⟩, ?_, ?_, ?_, ?_, ?_⟩
        · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
        · exact congrArg (· + 1) hpc
        · rcases hmsg with hnone | ⟨m', hm', hmem, hqid⟩
          · exact Or.inl hnone
          · refine Or.inr ⟨m', hm', ?_⟩
            rw [hm'] at hreg2
            exact hreg2.symm.trans hreg20
        · intro r vv d cell w rd heq
          simp only [Option.some.injEq, CEv.act.injEq] at heq
          obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
        · intro m heq
          cases heq
        · intro l heq
          cases heq
        · intro c pc n cell w sc ds heq
          cases heq
        · intro cell w heq
          cases heq
    · -- stop at `6` to ended
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        ?_, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpc, hreg2, hmsg,
          ?_, True.intro⟩)))))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inr rfl))) 0 _ false
      · intro c hc2
        show upd u.ref.ended 0 true c = false
        rw [updAtOther _ _ hc2]
        exact hendedOther c hc2
      · show upd u.ref.ended 0 true 0 = true
        exact updAtSelf u.ref.ended 0 true
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        refine ⟨rfl, hend, Or.inl ?_, Or.inl ?_⟩
        · rfl
        · rfl
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- loop take at `7` to `8`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg0A : ((u.ctl 0).atJoin (elaborateText p_ends)).reg 0 = 0 := hreg0
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hreg2, ?_, hend,
          hextra⟩))))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_ends)).msg 1
          (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_ends)).reg 0)) 1 = none ∨
        ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_ends)).msg 1
          (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_ends)).reg 0)) 1 = some m ∧
          (0, m) ∈ u.ref.received ∧ m.qid = 0
        rw [updAtSelf, hreg0A]
        cases hnew : newestReceived u.ref 0 0 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inr (Or.inr hpc)⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- send at `8` to `9`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 5) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hreg2, hmsg, hend,
          hextra⟩)))))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) 0 _ false
      · exact congrArg (· + 1) hpc
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- jump at `9` to `7`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hreg2, hmsg, hend,
          hextra⟩)))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · rw [hend] at hended
      cases hended
  | env hout =>
    rcases outside_ends_class hf hcore hout with (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      refine ⟨invEnds_of_ctl_received hu' rfl (fun c => rfl)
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
      · exact invEnds_crash hu'
      · intro r vv d cell w rd heq
        cases heq
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · refine ⟨invEnds_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp)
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
    refine ⟨invEnds_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp) ?_, ?_, ?_, ?_, ?_,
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
    refine ⟨invEnds_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp) hcore, ?_, ?_, ?_,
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
