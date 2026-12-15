module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Guess.GuessInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Step classification at `p_guess` (the clauses used by the schedule
  adversaries): every step of machine A from an invariant state keeps the
  invariant; an acting step preserves the newest answer to question `0`,
  the message register except at the takes, and moves to the next address
  except at the stop; a receive preserves control, the ended flag, and
  except for its own question the newest answers.
-/

/-- An outside step at `p_guess` is a receive of context `0`, a crash or a
    write-back. -/
theorem outside_guess_class {hw : Hw} (hf : hw.faults = false) {s : State} (hs : RefCore s)
    {r : Step}
    (hOut : OutsideStep (Decl.ofText p_guess) hw hw.confined hw.faults hw.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
      ∃ l, r = .writeBack l := by
  have hout := guess_decl_outside
  have hqlab := guess_decl_qlabel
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

/-- Context `0` has started in an invariant state of `p_guess`. -/
theorem guess_started0 {u : CSys} (hu : InvGuess u) : u.ref.started 0 = true := by
  have h := hu.1.1 0
  rw [h]
  rfl

/-- Step classification at `p_guess`. -/
theorem guess_class {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvGuess u) {e : Option CEv} {v : CSys}
    (hs : CStep (elaborateText p_guess) (Decl.ofText p_guess) hw u e v) :
    InvGuess v ∧
    (∀ r vv d cell w rd, e = some (.act 0 r vv d cell w rd) →
      newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
      u.ref.ended 0 = false ∧
      ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 7) ∧
      ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨ ((u.ctl 0).pc = 13 ∧ (v.ctl 0).pc = 13))) ∧
    (∀ m, e = some (.env (.recv 0 m)) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      (∀ q, q = m.qid → newestReceived v.ref 0 q = some m) ∧
      (∀ q, q ≠ m.qid → newestReceived v.ref 0 q = newestReceived u.ref 0 q)) := by
  have hu' := hu
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    rcases hphase with ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩
    · -- ask at `3` to `4`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inl ⟨?_, h2, h3, h6, h7, hm, hend, True.intro⟩)⟩, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
    · -- take at `4` to `5`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((4 : Nat) = 3) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg0A : ((u.ctl 0).atJoin (elaborateText p_guess)).reg 0 = 0 := hreg0
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, h7, ?_, hend, True.intro⟩))⟩, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_guess)).reg 0)) 1 = none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_guess)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_guess)).reg 0)) 1 =
            some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 0
        rw [updAtSelf, hreg0A]
        cases hnew : newestReceived u.ref 0 0 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inr (Or.inl hpc), Or.inl rfl⟩
      · intro m heq; cases heq
    · -- message payload at `5` to `6`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((5 : Nat) = 3) by omega, show ¬((5 : Nat) = 4) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h3, h6, h7, hm, hend, True.intro⟩)))⟩, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_guess)).msg 1).elim 0 Msg.payload % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 2)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_guess)).msg 1).elim 0 Msg.payload % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 2)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_guess)).msg 1).elim 0 Msg.payload % 2 ^ 64) 2 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        rw [updAtSelf]
        show (((u.ctl 0).msg 1).elim 0 Msg.payload) % 2 ^ 64 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        cases hmsg1 : (u.ctl 0).msg 1 with
        | none => rfl
        | some m =>
          rw [Nat.mod_eq_of_lt]
          rcases hm with hnone | ⟨m', hm', hmem, -⟩
          · rw [hmsg1] at hnone
            cases hnone
          · obtain rfl : m' = m := by
              rw [hmsg1] at hm'
              simp only [Option.some.injEq] at hm'
              exact hm'.symm
            exact priv_refCore_payload_lt hcore hmem
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
    · -- ask at `6` to `7`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((6 : Nat) = 3) by omega, show ¬((6 : Nat) = 4) by omega,
        show ¬((6 : Nat) = 5) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, h7, hm, hend,
          True.intro⟩))))⟩, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
    · -- take at `7` to `8`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((7 : Nat) = 3) by omega, show ¬((7 : Nat) = 4) by omega,
        show ¬((7 : Nat) = 5) by omega, show ¬((7 : Nat) = 6) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg1A : ((u.ctl 0).atJoin (elaborateText p_guess)).reg 1 = 0 := hreg1
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h3, h6, h7, ?_, hend,
          True.intro⟩)))))⟩, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · rcases hm with hnone | ⟨m', hm', hmem, hqid⟩
        · exact Or.inl (by rw [hnone] at h2; exact h2)
        · refine Or.inr ⟨m', hmem, hqid, ?_⟩
          show (u.ctl 0).reg 2 = m'.payload % 2 ^ 64
          rw [h2, hm']
          simp only [Option.elim_some]
          rw [Nat.mod_eq_of_lt (priv_refCore_payload_lt hcore hmem)]
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_guess)).reg 1)) 1 = none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_guess)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_guess)).reg 1)) 1 =
            some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 0
        rw [updAtSelf, hreg1A]
        cases hnew : newestReceived u.ref 0 0 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inr (Or.inr hpc), Or.inl rfl⟩
      · intro m heq; cases heq
    · -- message payload at `8` to `9`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((8 : Nat) = 3) by omega, show ¬((8 : Nat) = 4) by omega,
        show ¬((8 : Nat) = 5) by omega, show ¬((8 : Nat) = 6) by omega,
        show ¬((8 : Nat) = 7) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, ?_, h6, h7, hm, hend,
          True.intro⟩))))))⟩, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3
            ((((u.ctl 0).atJoin (elaborateText p_guess)).msg 1).elim 0 Msg.payload % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 3)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3
            ((((u.ctl 0).atJoin (elaborateText p_guess)).msg 1).elim 0 Msg.payload % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 3)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3
            ((((u.ctl 0).atJoin (elaborateText p_guess)).msg 1).elim 0 Msg.payload % 2 ^ 64) 3 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        rw [updAtSelf]
        show (((u.ctl 0).msg 1).elim 0 Msg.payload) % 2 ^ 64 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        cases hmsg1 : (u.ctl 0).msg 1 with
        | none => rfl
        | some m =>
          rw [Nat.mod_eq_of_lt]
          rcases hm with hnone | ⟨m', hm', hmem, -⟩
          · rw [hmsg1] at hnone
            cases hnone
          · obtain rfl : m' = m := by
              rw [hmsg1] at hm'
              simp only [Option.some.injEq] at hm'
              exact hm'.symm
            exact priv_refCore_payload_lt hcore hmem
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
    · -- const at `9` to `10`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((9 : Nat) = 3) by omega, show ¬((9 : Nat) = 4) by omega,
        show ¬((9 : Nat) = 5) by omega, show ¬((9 : Nat) = 6) by omega,
        show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, ?_,
          hm, hend, True.intro⟩)))))))⟩, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7 (2 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 7)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7 (2 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 7)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7 (2 % 2 ^ 64) 7 = 2
        rw [updAtSelf]
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
    · -- add at `10` to `11`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((10 : Nat) = 3) by omega, show ¬((10 : Nat) = 4) by omega,
        show ¬((10 : Nat) = 5) by omega, show ¬((10 : Nat) = 6) by omega,
        show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega,
        show ¬((10 : Nat) = 9) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, ?_,
          h7, hm, hend, True.intro⟩))))))))⟩, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6
            ((((u.ctl 0).atJoin (elaborateText p_guess)).reg 2 +
              ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3) % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 6)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6
            ((((u.ctl 0).atJoin (elaborateText p_guess)).reg 2 +
              ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3) % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 6)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · rfl
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
    · -- mod at `11` to `12`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((11 : Nat) = 3) by omega, show ¬((11 : Nat) = 4) by omega,
        show ¬((11 : Nat) = 5) by omega, show ¬((11 : Nat) = 6) by omega,
        show ¬((11 : Nat) = 7) by omega, show ¬((11 : Nat) = 8) by omega,
        show ¬((11 : Nat) = 9) by omega, show ¬((11 : Nat) = 10) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2,
          h3, ?_, h7, hm, hend, True.intro⟩)))))))))⟩, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6
            (((u.ctl 0).atJoin (elaborateText p_guess)).reg 6 %
              ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 6)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6
            (((u.ctl 0).atJoin (elaborateText p_guess)).reg 6 %
              ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 6)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show (((u.ctl 0).reg 6 % (u.ctl 0).reg 7) % 2 ^ 64) =
          ((((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64 % (u.ctl 0).reg 7) % 2 ^ 64)
        rw [h6]
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
    · -- send at `12` to `13`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((12 : Nat) = 3) by omega, show ¬((12 : Nat) = 4) by omega,
        show ¬((12 : Nat) = 5) by omega, show ¬((12 : Nat) = 6) by omega,
        show ¬((12 : Nat) = 7) by omega, show ¬((12 : Nat) = 8) by omega,
        show ¬((12 : Nat) = 9) by omega, show ¬((12 : Nat) = 10) by omega,
        show ¬((12 : Nat) = 11) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨?_, h2, h3, h6, h7, hm, hend, True.intro⟩))))))))))⟩, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) 0 _ false
      · exact congrArg (· + 1) hpc
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
    · -- stop at `13` to ended
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((13 : Nat) = 3) by omega, show ¬((13 : Nat) = 4) by omega,
        show ¬((13 : Nat) = 5) by omega, show ¬((13 : Nat) = 6) by omega,
        show ¬((13 : Nat) = 7) by omega, show ¬((13 : Nat) = 8) by omega,
        show ¬((13 : Nat) = 9) by omega, show ¬((13 : Nat) = 10) by omega,
        show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        ?_, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hpc, h2, h3, h6, h7, hm, ?_, True.intro⟩))))))))))⟩, ?_, ?_⟩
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
        exact ⟨rfl, hend, Or.inl rfl, Or.inr ⟨hpc, hpc⟩⟩
      · intro m heq; cases heq
    · rw [hend] at hended
      cases hended
  | env hfin hout =>
    rcases outside_guess_class hf hcore hout with (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      refine ⟨invGuess_of_ctl_received hu' rfl (fun c => rfl)
        (fun p hp => List.mem_append_left _ hp) (refCore_recv hcore hl hp), ?_, ?_⟩
      · intro r vv d cell w rd heq
        cases heq
      · intro m' heq
        simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        refine ⟨rfl, rfl, ?_, ?_⟩
        · intro q hq
          rw [hq]
          exact newestReceived_recv (s := u.ref) (c := 0) (m := m)
        · intro q hne
          exact newestReceived_recv_ne (fun h => hne h.symm)
    · refine ⟨?_, ?_, ?_⟩
      · exact invGuess_crash hu'
      · intro r vv d cell w rd heq
        cases heq
      · intro m heq; cases heq
    · refine ⟨invGuess_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp)
        (refCore_writeBack hcore l), ?_, ?_⟩
      · intro r vv d cell w rd heq
        cases heq
      · intro m heq; cases heq
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨invGuess_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp) ?_, ?_, ?_⟩
    · exact refCore_spec hcore 0 pcS nS (hw.timingCell (u.ref.dom 0)) wS dsS scS
    · intro r vv d cell w rd heq
      cases heq
    · intro m heq; cases heq
  | noise hfin htouches =>
    refine ⟨invGuess_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp) hcore, ?_, ?_⟩
    · intro r vv d cell w rd heq
      cases heq
    · intro m heq; cases heq
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1
