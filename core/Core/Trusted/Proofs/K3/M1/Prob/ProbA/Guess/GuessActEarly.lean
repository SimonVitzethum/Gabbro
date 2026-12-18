module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Guess.GuessInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Acting-step classification at `p_guess` for the early addresses
  `4` to `13`: the two `const`s setting the question registers, the
  two ask/take/message-payload segments, the `add` and the `land`.
  An acting step keeps the invariant, the newest answer to question
  `0`, and (except at the takes) the message register, and moves to
  the next address.
-/

/-- Acting-step classification at `p_guess` in the early range. -/
theorem guess_act_class_early {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvGuess u)
    (hpcr : (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 11 ∨ (u.ctl 0).pc = 12 ∨
      (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15 ∨ (u.ctl 0).pc = 16 ∨
      (u.ctl 0).pc = 17 ∨ (u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_guess) (Decl.ofText p_guess) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvGuess v ∧
    newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
    u.ref.ended 0 = false ∧
    ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 16) ∧
    ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨ ((u.ctl 0).pc = 27 ∧ (v.ctl 0).pc = 27)) := by
  have hu' := hu
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases hphase with ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩
    · -- const `7` at `4` to `5`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inl ⟨?_, h2, h3, h6, ?_, h8, hm, hend, True.intro⟩)⟩,
        rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 7)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 7)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7 (0 % 2 ^ 64) 7 = 0
        rw [updAtSelf]
    · -- const `8` at `5` to `6`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((11 : Nat) = 10) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, h7, ?_, hm, hend, True.intro⟩))⟩,
        rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 8 (1 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 8)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 8 (1 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 8)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 8 (1 % 2 ^ 64) 8 = 1
        rw [updAtSelf]
    · -- ask at `6` to `7`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((12 : Nat) = 10) by omega, show ¬((12 : Nat) = 11) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, h7, h8, hm, hend,
          True.intro⟩)))⟩, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
    · -- take at `7` to `8`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((13 : Nat) = 10) by omega, show ¬((13 : Nat) = 11) by omega,
        show ¬((13 : Nat) = 12) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg7A : ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7 = 0 := h7
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, h7, h8, ?_, hend,
          True.intro⟩))))⟩, rfl, hend, Or.inr (Or.inl hpc), Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_guess)).reg 7)) 1 =
            none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_guess)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_guess)).reg 7)) 1 =
            some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 0
        rw [updAtSelf, hreg7A]
        cases hnew : newestReceived u.ref 0 0 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
    · -- message payload at `8` to `9`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((14 : Nat) = 10) by omega, show ¬((14 : Nat) = 11) by omega,
        show ¬((14 : Nat) = 12) by omega, show ¬((14 : Nat) = 13) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h3, h6, h7, h8, hm, hend,
          True.intro⟩)))))⟩, rfl, hend, Or.inl rfl, Or.inl rfl⟩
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
    · -- ask at `9` to `10`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((15 : Nat) = 10) by omega, show ¬((15 : Nat) = 11) by omega,
        show ¬((15 : Nat) = 12) by omega, show ¬((15 : Nat) = 13) by omega,
        show ¬((15 : Nat) = 14) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h3, h6, h7, h8, hm,
          hend, True.intro⟩))))))⟩, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
      · rcases hm with hnone | ⟨m', hm', hmem, hqid⟩
        · refine Or.inl ?_
          show (u.ctl 0).reg 2 = 0
          rw [h2, hnone]
          rfl
        · refine Or.inr ⟨m', hmem, hqid, ?_⟩
          show (u.ctl 0).reg 2 = m'.payload % 2 ^ 64
          rw [h2, hm']
          simp only [Option.elim_some]
          rw [Nat.mod_eq_of_lt (priv_refCore_payload_lt hcore hmem)]
    · -- take at `10` to `11`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((16 : Nat) = 10) by omega, show ¬((16 : Nat) = 11) by omega,
        show ¬((16 : Nat) = 12) by omega, show ¬((16 : Nat) = 13) by omega,
        show ¬((16 : Nat) = 14) by omega, show ¬((16 : Nat) = 15) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg8A : ((u.ctl 0).atJoin (elaborateText p_guess)).reg 8 = 1 := h8
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, h7,
          h8, ?_, hend, True.intro⟩)))))))⟩, rfl, hend, Or.inr (Or.inr hpc),
        Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_guess)).reg 8)) 1 =
            none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_guess)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_guess)).reg 8)) 1 =
            some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 1
        rw [updAtSelf, hreg8A]
        cases hnew : newestReceived u.ref 0 1 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
    · -- message payload at `11` to `12`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((17 : Nat) = 10) by omega, show ¬((17 : Nat) = 11) by omega,
        show ¬((17 : Nat) = 12) by omega, show ¬((17 : Nat) = 13) by omega,
        show ¬((17 : Nat) = 14) by omega, show ¬((17 : Nat) = 15) by omega,
        show ¬((17 : Nat) = 16) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, ?_,
          h6, h7, h8, hm, hend, True.intro⟩))))))))⟩, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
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
    · -- add at `12` to `13`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((18 : Nat) = 10) by omega, show ¬((18 : Nat) = 11) by omega,
        show ¬((18 : Nat) = 12) by omega, show ¬((18 : Nat) = 13) by omega,
        show ¬((18 : Nat) = 14) by omega, show ¬((18 : Nat) = 15) by omega,
        show ¬((18 : Nat) = 16) by omega, show ¬((18 : Nat) = 17) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,
          h2, ?_, ?_, h7, h8, hm, hend, True.intro⟩)))))))))⟩, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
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
      · have h3f : RegFrozenQ 1 3 u := by
          rcases hm with hnone | ⟨m', hm', hmem, hqid⟩
          · refine Or.inl ?_
            show (u.ctl 0).reg 3 = 0
            rw [h3, hnone]
            rfl
          · refine Or.inr ⟨m', hmem, hqid, ?_⟩
            show (u.ctl 0).reg 3 = m'.payload % 2 ^ 64
            rw [h3, hm']
            simp only [Option.elim_some]
            rw [Nat.mod_eq_of_lt (priv_refCore_payload_lt hcore hmem)]
        exact h3f
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6
            ((((u.ctl 0).atJoin (elaborateText p_guess)).reg 2 +
              ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3) % 2 ^ 64) 6 =
          ((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64
        rw [updAtSelf]
        show ((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64 =
          ((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64
        rfl
    · -- land at `13` to `14`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((19 : Nat) = 10) by omega, show ¬((19 : Nat) = 11) by omega,
        show ¬((19 : Nat) = 12) by omega, show ¬((19 : Nat) = 13) by omega,
        show ¬((19 : Nat) = 14) by omega, show ¬((19 : Nat) = 15) by omega,
        show ¬((19 : Nat) = 16) by omega, show ¬((19 : Nat) = 17) by omega,
        show ¬((19 : Nat) = 18) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨?_, h2, h3, ?_, h7, h8, hm, hend, True.intro⟩))))))))))⟩, rfl, hend,
        Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6
            ((Nat.land (((u.ctl 0).atJoin (elaborateText p_guess)).reg 6)
              (((u.ctl 0).atJoin (elaborateText p_guess)).reg 8)) % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 6)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6
            ((Nat.land (((u.ctl 0).atJoin (elaborateText p_guess)).reg 6)
              (((u.ctl 0).atJoin (elaborateText p_guess)).reg 8)) % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 6)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6
            ((Nat.land (((u.ctl 0).atJoin (elaborateText p_guess)).reg 6)
              (((u.ctl 0).atJoin (elaborateText p_guess)).reg 8)) % 2 ^ 64) 6 =
          (Nat.land (((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64)
            ((u.ctl 0).reg 8)) % 2 ^ 64
        rw [updAtSelf]
        show (Nat.land ((u.ctl 0).reg 6) ((u.ctl 0).reg 8)) % 2 ^ 64 =
          (Nat.land (((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64)
            ((u.ctl 0).reg 8)) % 2 ^ 64
        rw [h6]
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega

end Gabbro.Core.Goal.M1
