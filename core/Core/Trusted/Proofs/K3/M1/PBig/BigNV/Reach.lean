module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Advance
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.CondAll
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ReachShift
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ReachStep

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Reachability at `p_big` over the whole text (assignment K3-NV): from the start
  state, iterated acting steps along the success path reach an invariant state
  at every body offset except the failure blocks and the instructions the
  checked-allocation branches skip. At the branch addresses the status register
  holds `1` (every allocation on the path succeeds), at the lock address the
  ticket is drawn but not yet served, and at the stop address the context is
  not ended. All addresses are relative to `pBigBase`.
-/

/-- The start state of `p_big` stands at the base address. -/
theorem pBig_init_pc {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ((M.init p_big).ctl 0).pc = pBigBase := by
  simp only [CodeModel.init, CodeModel.initDom, codeInit, Ctl.init, pBig_entry hM]

/-- Along the success path, every body offset but the failure blocks and the
    skipped jump instructions is reached by an invariant state; at the
    checked-allocation branch addresses the status register holds `1`, at the
    page-allocation branches register `9` holds `1`, at the lock address the
    ticket is drawn but unserved, and at the stop address the context is not
    ended. -/
theorem pBig_reaches_pc {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ n, n ≤ 147 →
      (n ≠ 2 ∧ n ≠ 7 ∧ n ≠ 10 ∧ n ≠ 13 ∧ n ≠ 20 ∧ n ≠ 21 ∧ n ≠ 25 ∧ n ≠ 32 ∧
        n ≠ 41 ∧ n ≠ 50 ∧ n ≠ 55 ∧ n ≠ 63 ∧ n ≠ 72 ∧ n ≠ 81 ∧ n ≠ 89 ∧ n ≠ 97 ∧
        n ≠ 103 ∧ n ≠ 110 ∧ n ≠ 113 ∧ n ≠ 122 ∧ n ≠ 130) →
      ∃ u, PBigInv u ∧ Reaches (M.step p_big h) (M.init p_big) u ∧
        (u.ctl 0).pc = pBigBase + n ∧
        ((n = 6 ∨ n = 9 ∨ n = 12 ∨ n = 24 ∨ n = 31 ∨ n = 40 ∨ n = 49 ∨
          n = 54 ∨ n = 62 ∨ n = 71 ∨ n = 80 ∨ n = 88 ∨ n = 109 ∨ n = 112 ∨
          n = 129) → (u.ctl 0).reg 8 = 1) ∧
        ((n = 96 ∨ n = 102) → (u.ctl 0).reg 9 = 1) ∧
        (n = 135 → u.ref.ticket 0 0 = none ∧ u.ref.locks 0 = none ∧
          u.ref.nextTicket 0 = u.ref.serving 0) ∧
        (n = 147 → u.ref.ended 0 = false) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn147 hnE
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨M.init p_big, pBigInv_init hM, Reaches.refl _, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pBig_init_pc hM, Nat.add_zero]
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
    by_cases hn136 : n = 136
    · subst hn136
      obtain ⟨u, hu, hreach, hpcu, -, -, ht135, -⟩ := ih 135 (by omega) (by omega) (by decide)
      obtain ⟨hticket, hlocks, hnext⟩ := ht135 rfl
      have hs : pBigS[135]? = some (.lock 0 0) := by
        rw [pBigS_lock (show (0 : Nat) < 2 by omega)]
        simp only [pBigLockSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi135 : (M.code p_big).instr (pBigBase + 135) = some (.lock 0 0) := by
        have hh := pBig_instr_at hM hs
        simp only [elaborateStmt, elaborateOperand] at hh
        exact hh
      have hexecW := @Exec.lockWait h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
        (h.dur (.lock 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.lock 0 0))) u.wallTimeline 0 0 hticket
      obtain ⟨v1, hstep1, hinv1, hpcv1, hctlv1, hrefv1⟩ :=
        pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega))
          (by rw [hpcu]; exact hi135) hexecW
      have hpcv1' : (v1.ctl 0).pc = pBigBase + 135 := hpcv1.trans hpcu
      have ht1 : v1.ref.ticket 0 0 = some (v1.ref.serving 0) ∧
          v1.ref.locks 0 = none := by
        rw [hrefv1]
        exact ⟨congrArg some hnext, hlocks⟩
      have hexecL := @Exec.lock h v1.ref 0 ((v1.ctl 0).atJoin (M.code p_big))
        (h.dur (.lock 0 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
          (ctlView (v1.ctl 0) (.lock 0 0))) v1.wallTimeline 0 0 ht1.2 ht1.1
      obtain ⟨v2, hstep2, hinv2, hpcv2, hctlv2, hrefv2⟩ :=
        pBig_act_of_exec hM hpw hf hc hinv1 (hinv1.ended.2.1 (by omega))
          (by rw [hpcv1']; exact hi135) hexecL
      have hs1 : M.step p_big h u _ v1 := hstep1
      have hs2 : M.step p_big h v1 _ v2 := hstep2
      refine ⟨v2, hinv2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact pBig_reaches_trans hreach
          (Reaches.cons _ hs1 (Reaches.cons _ hs2 (Reaches.refl _)))
      · have hpc2 : (v2.ctl 0).pc = (v1.ctl 0).pc + 1 := hpcv2
        omega
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
    by_cases hn135 : n = 135
    · subst hn135
      obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ := ih 134 (by omega) (by omega) (by decide)
      obtain ⟨i, t, r, d, l', hi, hc8, hc9, -, -, -, hexec, hreach1, hinv,
        ⟨hb, hj, hp, -, -⟩, href⟩ :=
        pBig_step_from hM hpw hf hc hu (by omega) (by omega)
      have hpc' : (t.ctl 0).pc = pBigBase + 135 := by
        have hne1 : ∀ r tg, i ≠ .branch r tg := by
          intro r tg he
          have hdis := hc8 r tg he
          rcases hdis with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> omega
        have hne2 : ∀ tg, i ≠ .jump tg := by
          intro tg he
          have hdis := hc9 tg he
          rcases hdis with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 <;> omega
        have hpp := hp hne1 hne2
        omega
      have hs134 : pBigS[134]? = some (.fence .sc) := by
        rw [pBigS_fence (show (0 : Nat) < 1 by omega)]
        simp only [pBigFenceSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi134 : (M.code p_big).instr (pBigBase + 134) = some (.fence .sc) := by
        have hh := pBig_instr_at hM hs134
        simp only [elaborateStmt, elaborateOperand] at hh
        exact hh
      have hi_eq : i = .fence .sc := by
        rw [hpcu, hi134] at hi
        simp only [Option.some.injEq] at hi
        exact hi.symm
      rw [hi_eq] at hexec
      cases hexec
      refine ⟨t, hinv, pBig_reaches_trans hreach hreach1, hpc', ?_, ?_, ?_, ?_⟩
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [href]
          exact hu.ticketLocks.1 (by omega)
        · rw [href]
          exact hu.ticketLocks.2.2.2.2.2 (by omega)
        · rw [href]
          exact hu.ticketLocks.2.1 (by omega)
      · intro hbad
        exact absurd hbad (by omega)
    by_cases hnT : n = 3 ∨ n = 8 ∨ n = 11 ∨ n = 14 ∨ n = 22 ∨ n = 26 ∨ n = 33 ∨
        n = 42 ∨ n = 51 ∨ n = 56 ∨ n = 64 ∨ n = 73 ∨ n = 82 ∨ n = 90 ∨ n = 98 ∨
        n = 104 ∨ n = 111 ∨ n = 114 ∨ n = 123 ∨ n = 131
    · by_cases hn22 : n = 22
      · subst hn22
        obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ := ih 19 (by omega) (by omega) (by decide)
        obtain ⟨i, t, r, d, l', hi, -, -, -, -, -, -, hreach1, hinv, ⟨-, hj, -, -, -⟩,
          -⟩ :=
          pBig_step_from hM hpw hf hc hu (by omega) (by omega)
        have hs19 : pBigS[19]? = some (.jump (pBigBase + 22)) := by
          rw [pBigS_cryptoWrap (show (15 : Nat) < 18 by omega)]
          simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi19 : (M.code p_big).instr (pBigBase + 19) =
            some (.jump (pBigBase + 22)) := by
          have hh := pBig_instr_at hM hs19
          simp only [elaborateStmt, elaborateOperand] at hh
          exact hh
        have hi_eq : i = .jump (pBigBase + 22) := by
          rw [hpcu, hi19] at hi
          simp only [Option.some.injEq] at hi
          exact hi.symm
        refine ⟨t, hinv, pBig_reaches_trans hreach hreach1, hj _ hi_eq, ?_, ?_, ?_, ?_⟩
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
      by_cases hn123 : n = 123
      · subst hn123
        obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ := ih 121 (by omega) (by omega) (by decide)
        obtain ⟨i, t, r, d, l', hi, -, -, -, -, -, -, hreach1, hinv, ⟨-, hj, -, -, -⟩,
          -⟩ :=
          pBig_step_from hM hpw hf hc hu (by omega) (by omega)
        have hs121 : pBigS[121]? = some (.jump (pBigBase + 123)) := by
          rw [pBigS_ctEq (show (14 : Nat) < 16 by omega)]
          simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi121 : (M.code p_big).instr (pBigBase + 121) =
            some (.jump (pBigBase + 123)) := by
          have hh := pBig_instr_at hM hs121
          simp only [elaborateStmt, elaborateOperand] at hh
          exact hh
        have hi_eq : i = .jump (pBigBase + 123) := by
          rw [hpcu, hi121] at hi
          simp only [Option.some.injEq] at hi
          exact hi.symm
        refine ⟨t, hinv, pBig_reaches_trans hreach hreach1, hj _ hi_eq, ?_, ?_, ?_, ?_⟩
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
      · obtain ⟨u, hu, hreach, hpcu, hreg8u, hreg9u, -, -⟩ :=
          ih (n - 2) (by omega) (by omega) (pBig_ne_and_sub_two hnT hn22 hn123)
        obtain ⟨i, t, r, d, l', hi, hc8, -, -, -, hc12, -, hreach1, hinv,
          ⟨hb, -, -, -, -⟩, -⟩ :=
          pBig_step_from hM hpw hf hc hu (by omega) (by omega)
        have hdisj : (u.ctl 0).pc = pBigBase + 1 ∨ (u.ctl 0).pc = pBigBase + 6 ∨
            (u.ctl 0).pc = pBigBase + 9 ∨ (u.ctl 0).pc = pBigBase + 12 ∨
            (u.ctl 0).pc = pBigBase + 24 ∨ (u.ctl 0).pc = pBigBase + 31 ∨
            (u.ctl 0).pc = pBigBase + 40 ∨ (u.ctl 0).pc = pBigBase + 49 ∨
            (u.ctl 0).pc = pBigBase + 54 ∨ (u.ctl 0).pc = pBigBase + 62 ∨
            (u.ctl 0).pc = pBigBase + 71 ∨ (u.ctl 0).pc = pBigBase + 80 ∨
            (u.ctl 0).pc = pBigBase + 88 ∨ (u.ctl 0).pc = pBigBase + 96 ∨
            (u.ctl 0).pc = pBigBase + 102 ∨ (u.ctl 0).pc = pBigBase + 109 ∨
            (u.ctl 0).pc = pBigBase + 112 ∨ (u.ctl 0).pc = pBigBase + 129 := by
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [hpcu] <;> first
              | exact (hn22 rfl).elim
              | exact (hn123 rfl).elim
              | repeat (first | exact Or.inl rfl | exact rfl | apply Or.inr)
        obtain ⟨rb, tg, hi_eq, htg, -⟩ := hc12 hdisj
        have hdis := hc8 rb tg hi_eq
        have hregne : ((u.ctl 0).atJoin (M.code p_big)).reg rb ≠ 0 := by
          rcases hdis with ⟨h1, rfl, -⟩ | ⟨h1, rfl, -⟩ | ⟨h1, rfl, -⟩
          · show (u.ctl 0).reg 5 ≠ 0
            have h5 := hu.regVals.2.2.2 (by omega)
            omega
          · show (u.ctl 0).reg 8 ≠ 0
            have h8 := hreg8u (by omega)
            omega
          · show (u.ctl 0).reg 9 ≠ 0
            have h9 := hreg9u (by omega)
            omega
        have hpc' : (t.ctl 0).pc = pBigBase + n := by
          have h1 := (hb rb tg hi_eq).1 hregne
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [h1, htg, hpcu]
        refine ⟨t, hinv, pBig_reaches_trans hreach hreach1, hpc', ?_, ?_, ?_, ?_⟩
        · intro hbad
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hbad with h | h | h | h | h | h | h | h | h | h | h | h | h |
            h | h <;> cases h
        · intro hbad
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hbad with h | h <;> cases h
        · intro hbad
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            cases hbad
        · intro hbad
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            cases hbad
    · exact pBig_reaches_pc_step hM hpw hf hc hn147 hnE hn0 hn136 hn135 hnT ih
end Gabbro.Core.Goal.M1
