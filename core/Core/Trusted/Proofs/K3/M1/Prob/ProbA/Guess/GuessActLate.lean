module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Guess.GuessInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Acting-step classification at `p_guess` for the late addresses
  `14` to `21`: the clearing `const`s before the send, the send and
  the stop. An acting step keeps the invariant, the newest answer to
  question `0`, and the message register, and moves to the next
  address except at the stop.
-/

/-- Acting-step classification at `p_guess` in the late range. -/
theorem guess_act_class_late {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvGuess u)
    (hpcr : (u.ctl 0).pc = pGuessD.length + 10 ∨ (u.ctl 0).pc = pGuessD.length + 11
    ∨ (u.ctl 0).pc = pGuessD.length + 12 ∨
      (u.ctl 0).pc = pGuessD.length + 13 ∨ (u.ctl 0).pc = pGuessD.length + 14 ∨ (u.ctl 0).pc = pGuessD.length + 15
      ∨ (u.ctl 0).pc = pGuessD.length + 16 ∨
      (u.ctl 0).pc = pGuessD.length + 17 ∨ (u.ctl 0).pc = pGuessD.length + 17)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_guess) (Decl.ofText p_guess) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvGuess v ∧
    newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
    u.ref.ended 0 = false ∧
    ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = pGuessD.length + 3 ∨ (u.ctl 0).pc = pGuessD.length + 6) ∧
    ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨ ((u.ctl 0).pc = pGuessD.length + 17 ∧ (v.ctl 0).pc = pGuessD.length + 17)) := by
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
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hendTrue, -⟩
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · -- const `0` at `14` to `15`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬(pGuessD.length + 10 = pGuessD.length) by omega,
        show ¬(pGuessD.length + 10 = pGuessD.length + 1) by omega,
        show ¬(pGuessD.length + 10 = pGuessD.length + 2) by omega,
        show ¬(pGuessD.length + 10 = pGuessD.length + 3) by omega,
        show ¬(pGuessD.length + 10 = pGuessD.length + 4) by omega,
        show ¬(pGuessD.length + 10 = pGuessD.length + 5) by omega,
        show ¬(pGuessD.length + 10 = pGuessD.length + 6) by omega,
        show ¬(pGuessD.length + 10 = pGuessD.length + 7) by omega,
        show ¬(pGuessD.length + 10 = pGuessD.length + 8) by omega,
        show ¬(pGuessD.length + 10 = pGuessD.length + 9) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨?_, h2, h3, ?_, h7, h8, hm, hend, True.intro⟩)))))))))))⟩,
        rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 0 (0 % 2 ^ 64) 0 = 0
        rw [updAtSelf]
      · exact congrArg (· + 1) hpc
      · rcases h2 with h2z | ⟨m0, hm0, hq0, hr0⟩
        · rcases h3 with h3z | ⟨m1, hm1, hq1, hr1⟩
          · refine ⟨0, 0, ?_, Or.inl rfl, Or.inl rfl⟩
            show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 0 (0 % 2 ^ 64) 6 =
              GuessCombo 0 0
            rw [updAtOther _ _ (by omega : (6 : Nat) ≠ 0)]
            show (u.ctl 0).reg 6 = GuessCombo 0 0
            rw [h6, h8, h2z, h3z]
            rfl
          · refine ⟨0, m1.payload, ?_, Or.inl rfl, Or.inr ⟨m1, hm1, hq1, rfl⟩⟩
            show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 0 (0 % 2 ^ 64) 6 =
              GuessCombo 0 m1.payload
            rw [updAtOther _ _ (by omega : (6 : Nat) ≠ 0)]
            show (u.ctl 0).reg 6 = GuessCombo 0 m1.payload
            rw [h6, h8, h2z, hr1]
            rfl
        · rcases h3 with h3z | ⟨m1, hm1, hq1, hr1⟩
          · refine ⟨m0.payload, 0, ?_, Or.inr ⟨m0, hm0, hq0, rfl⟩, Or.inl rfl⟩
            show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 0 (0 % 2 ^ 64) 6 =
              GuessCombo m0.payload 0
            rw [updAtOther _ _ (by omega : (6 : Nat) ≠ 0)]
            show (u.ctl 0).reg 6 = GuessCombo m0.payload 0
            rw [h6, h8, hr0, h3z]
            rfl
          · refine ⟨m0.payload, m1.payload, ?_, Or.inr ⟨m0, hm0, hq0, rfl⟩,
              Or.inr ⟨m1, hm1, hq1, rfl⟩⟩
            show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 0 (0 % 2 ^ 64) 6 =
              GuessCombo m0.payload m1.payload
            rw [updAtOther _ _ (by omega : (6 : Nat) ≠ 0)]
            show (u.ctl 0).reg 6 = GuessCombo m0.payload m1.payload
            rw [h6, h8, hr0, hr1]
            rfl
    · -- const `1` at `15` to `16`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬(pGuessD.length + 11 = pGuessD.length) by omega,
        show ¬(pGuessD.length + 11 = pGuessD.length + 1) by omega,
        show ¬(pGuessD.length + 11 = pGuessD.length + 2) by omega,
        show ¬(pGuessD.length + 11 = pGuessD.length + 3) by omega,
        show ¬(pGuessD.length + 11 = pGuessD.length + 4) by omega,
        show ¬(pGuessD.length + 11 = pGuessD.length + 5) by omega,
        show ¬(pGuessD.length + 11 = pGuessD.length + 6) by omega,
        show ¬(pGuessD.length + 11 = pGuessD.length + 7) by omega,
        show ¬(pGuessD.length + 11 = pGuessD.length + 8) by omega,
        show ¬(pGuessD.length + 11 = pGuessD.length + 9) by omega,
        show ¬(pGuessD.length + 11 = pGuessD.length + 10) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, h7, h8, hm, hend,
            True.intro⟩))))))))))))⟩, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 1 (0 % 2 ^ 64) 1 = 0
        rw [updAtSelf]
      · exact congrArg (· + 1) hpc
    · -- const `2` at `16` to `17`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬(pGuessD.length + 12 = pGuessD.length) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 1) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 2) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 3) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 4) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 5) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 6) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 7) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 8) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 9) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 10) by omega,
        show ¬(pGuessD.length + 12 = pGuessD.length + 11) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h3, h6, h7, h8, hm, hend,
            True.intro⟩)))))))))))))⟩, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 2 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 2)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 2 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 2)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 2 (0 % 2 ^ 64) 2 = 0
        rw [updAtSelf]
    · -- const `3` at `17` to `18`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬(pGuessD.length + 13 = pGuessD.length) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 1) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 2) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 3) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 4) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 5) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 6) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 7) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 8) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 9) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 10) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 11) by omega,
        show ¬(pGuessD.length + 13 = pGuessD.length + 12) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, ?_, h6, h7, h8, hm, hend,
            True.intro⟩))))))))))))))⟩, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 3)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 3)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3 (0 % 2 ^ 64) 3 = 0
        rw [updAtSelf]
    · -- const `7` at `18` to `19`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬(pGuessD.length + 14 = pGuessD.length) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 1) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 2) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 3) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 4) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 5) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 6) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 7) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 8) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 9) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 10) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 11) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 12) by omega,
        show ¬(pGuessD.length + 14 = pGuessD.length + 13) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, ?_, h8, hm, hend,
            True.intro⟩)))))))))))))))⟩, rfl, hend, Or.inl rfl, Or.inl rfl⟩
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
    · -- const `8` at `19` to `20`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬(pGuessD.length + 15 = pGuessD.length) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 1) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 2) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 3) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 4) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 5) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 6) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 7) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 8) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 9) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 10) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 11) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 12) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 13) by omega,
        show ¬(pGuessD.length + 15 = pGuessD.length + 14) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, h7, ?_,
            hm, hend, True.intro⟩))))))))))))))))⟩, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 8 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 8)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 8 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 8)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 8 (0 % 2 ^ 64) 8 = 0
        rw [updAtSelf]
    · -- send at `20` to `21`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬(pGuessD.length + 16 = pGuessD.length) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 1) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 2) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 3) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 4) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 5) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 6) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 7) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 8) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 9) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 10) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 11) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 12) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 13) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 14) by omega,
        show ¬(pGuessD.length + 16 = pGuessD.length + 15) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h6, h7,
            h8, hm, hend, True.intro⟩)))))))))))))))))⟩, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) 0 _ false
      · exact congrArg (· + 1) hpc
    · -- stop at `21` to ended
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬(pGuessD.length + 17 = pGuessD.length) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 1) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 2) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 3) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 4) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 5) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 6) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 7) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 8) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 9) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 10) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 11) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 12) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 13) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 14) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 15) by omega,
        show ¬(pGuessD.length + 17 = pGuessD.length + 16) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        ?_, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpc, h2, h3, h6,
            h7, h8, hm, ?_, True.intro⟩)))))))))))))))))⟩, rfl, hend, Or.inl rfl,
        Or.inr ⟨hpc, hpc⟩⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inr rfl))) 0 _ false
      · intro c hc2
        show upd u.ref.ended 0 true c = false
        rw [updAtOther _ _ hc2]
        exact hendedOther c hc2
      · show upd u.ref.ended 0 true 0 = true
        exact updAtSelf u.ref.ended 0 true
    · rw [hendTrue] at hended
      cases hended

end Gabbro.Core.Goal.M1
