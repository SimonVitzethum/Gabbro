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
    (hpcr : (u.ctl 0).pc = 20 ∨ (u.ctl 0).pc = 21 ∨ (u.ctl 0).pc = 22 ∨
      (u.ctl 0).pc = 23 ∨ (u.ctl 0).pc = 24 ∨ (u.ctl 0).pc = 25 ∨ (u.ctl 0).pc = 26 ∨
      (u.ctl 0).pc = 27 ∨ (u.ctl 0).pc = 27)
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
      simp only [show ¬((20 : Nat) = 10) by omega, show ¬((20 : Nat) = 11) by omega,
        show ¬((20 : Nat) = 12) by omega, show ¬((20 : Nat) = 13) by omega,
        show ¬((20 : Nat) = 14) by omega, show ¬((20 : Nat) = 15) by omega,
        show ¬((20 : Nat) = 16) by omega, show ¬((20 : Nat) = 17) by omega,
        show ¬((20 : Nat) = 18) by omega, show ¬((20 : Nat) = 19) by omega, ↓reduceIte,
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
      simp only [show ¬((21 : Nat) = 10) by omega, show ¬((21 : Nat) = 11) by omega,
        show ¬((21 : Nat) = 12) by omega, show ¬((21 : Nat) = 13) by omega,
        show ¬((21 : Nat) = 14) by omega, show ¬((21 : Nat) = 15) by omega,
        show ¬((21 : Nat) = 16) by omega, show ¬((21 : Nat) = 17) by omega,
        show ¬((21 : Nat) = 18) by omega, show ¬((21 : Nat) = 19) by omega,
        show ¬((21 : Nat) = 20) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬((22 : Nat) = 10) by omega, show ¬((22 : Nat) = 11) by omega,
        show ¬((22 : Nat) = 12) by omega, show ¬((22 : Nat) = 13) by omega,
        show ¬((22 : Nat) = 14) by omega, show ¬((22 : Nat) = 15) by omega,
        show ¬((22 : Nat) = 16) by omega, show ¬((22 : Nat) = 17) by omega,
        show ¬((22 : Nat) = 18) by omega, show ¬((22 : Nat) = 19) by omega,
        show ¬((22 : Nat) = 20) by omega, show ¬((22 : Nat) = 21) by omega, ↓reduceIte,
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
      simp only [show ¬((23 : Nat) = 10) by omega, show ¬((23 : Nat) = 11) by omega,
        show ¬((23 : Nat) = 12) by omega, show ¬((23 : Nat) = 13) by omega,
        show ¬((23 : Nat) = 14) by omega, show ¬((23 : Nat) = 15) by omega,
        show ¬((23 : Nat) = 16) by omega, show ¬((23 : Nat) = 17) by omega,
        show ¬((23 : Nat) = 18) by omega, show ¬((23 : Nat) = 19) by omega,
        show ¬((23 : Nat) = 20) by omega, show ¬((23 : Nat) = 21) by omega,
        show ¬((23 : Nat) = 22) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬((24 : Nat) = 10) by omega, show ¬((24 : Nat) = 11) by omega,
        show ¬((24 : Nat) = 12) by omega, show ¬((24 : Nat) = 13) by omega,
        show ¬((24 : Nat) = 14) by omega, show ¬((24 : Nat) = 15) by omega,
        show ¬((24 : Nat) = 16) by omega, show ¬((24 : Nat) = 17) by omega,
        show ¬((24 : Nat) = 18) by omega, show ¬((24 : Nat) = 19) by omega,
        show ¬((24 : Nat) = 20) by omega, show ¬((24 : Nat) = 21) by omega,
        show ¬((24 : Nat) = 22) by omega, show ¬((24 : Nat) = 23) by omega, ↓reduceIte,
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
      simp only [show ¬((25 : Nat) = 10) by omega, show ¬((25 : Nat) = 11) by omega,
        show ¬((25 : Nat) = 12) by omega, show ¬((25 : Nat) = 13) by omega,
        show ¬((25 : Nat) = 14) by omega, show ¬((25 : Nat) = 15) by omega,
        show ¬((25 : Nat) = 16) by omega, show ¬((25 : Nat) = 17) by omega,
        show ¬((25 : Nat) = 18) by omega, show ¬((25 : Nat) = 19) by omega,
        show ¬((25 : Nat) = 20) by omega, show ¬((25 : Nat) = 21) by omega,
        show ¬((25 : Nat) = 22) by omega, show ¬((25 : Nat) = 23) by omega,
        show ¬((25 : Nat) = 24) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬((26 : Nat) = 10) by omega, show ¬((26 : Nat) = 11) by omega,
        show ¬((26 : Nat) = 12) by omega, show ¬((26 : Nat) = 13) by omega,
        show ¬((26 : Nat) = 14) by omega, show ¬((26 : Nat) = 15) by omega,
        show ¬((26 : Nat) = 16) by omega, show ¬((26 : Nat) = 17) by omega,
        show ¬((26 : Nat) = 18) by omega, show ¬((26 : Nat) = 19) by omega,
        show ¬((26 : Nat) = 20) by omega, show ¬((26 : Nat) = 21) by omega,
        show ¬((26 : Nat) = 22) by omega, show ¬((26 : Nat) = 23) by omega,
        show ¬((26 : Nat) = 24) by omega, show ¬((26 : Nat) = 25) by omega, ↓reduceIte,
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
      simp only [show ¬((27 : Nat) = 10) by omega, show ¬((27 : Nat) = 11) by omega,
        show ¬((27 : Nat) = 12) by omega, show ¬((27 : Nat) = 13) by omega,
        show ¬((27 : Nat) = 14) by omega, show ¬((27 : Nat) = 15) by omega,
        show ¬((27 : Nat) = 16) by omega, show ¬((27 : Nat) = 17) by omega,
        show ¬((27 : Nat) = 18) by omega, show ¬((27 : Nat) = 19) by omega,
        show ¬((27 : Nat) = 20) by omega, show ¬((27 : Nat) = 21) by omega,
        show ¬((27 : Nat) = 22) by omega, show ¬((27 : Nat) = 23) by omega,
        show ¬((27 : Nat) = 24) by omega, show ¬((27 : Nat) = 25) by omega,
        show ¬((27 : Nat) = 26) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
