module

public import Core.Trusted.Proofs.K3.Goal.Ac.GuessInvA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting-step classification at `p_guess` from a free start, late
  addresses: the parity arithmetic, the clearing `const`s, the send at
  label `0` and the stop.
-/

/-- Acting-step classification at `p_guess` from a free start. -/
theorem guess_act_late_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvGuessFree u)
    (hpcr : (u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19 ∨ (u.ctl 0).pc = 20 ∨ (u.ctl 0).pc = 21 ∨ (u.ctl 0).pc = 22 ∨
      (u.ctl 0).pc = 23 ∨ (u.ctl 0).pc = 24 ∨ (u.ctl 0).pc = 25 ∨ (u.ctl 0).pc = 26 ∨ (u.ctl 0).pc = 27)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_guess) (Decl.ofText p_guess) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvGuessFree v ∧ GuessEvForm u (some (.act 0 r vv d cell w rd)) := by
  have hu' := hu
  obtain ⟨hcore, hother, hendedOther, hbook, hpcb, hreg7, hreg8, hreg0,
    hask0, hask1, hask2, hendedLt, hpend⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases hpcr with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc

    · -- arith `add` at `18`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((18 : Nat) = 10) by omega,
        show ¬((18 : Nat) = 11) by omega, show ¬((18 : Nat) = 12) by omega, show ¬((18 : Nat) = 13) by omega,
        show ¬((18 : Nat) = 14) by omega, show ¬((18 : Nat) = 15) by omega, show ¬((18 : Nat) = 16) by omega,
        show ¬((18 : Nat) = 17) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel
          (((u.ctl 0).atJoin (elaborateText p_guess)).lab 2) (((u.ctl 0).atJoin (elaborateText p_guess)).lab 3)) (
          ((u.ctl 0).atJoin (elaborateText p_guess)).ctlLab) = 0 := by
        simp only [show ((u.ctl 0).atJoin (elaborateText p_guess)).lab 2 = 0 from hbook.1 2,
          show ((u.ctl 0).atJoin (elaborateText p_guess)).lab 3 = 0 from hbook.1 3, ctlLab_atJoin_zero hbook, joinLabel,
          Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 27; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6

          (((u.ctl 0).atJoin (elaborateText p_guess)).reg 2) (((u.ctl 0).atJoin
          (elaborateText p_guess)).reg 3)) % 2 ^ 64)) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 6)]; exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6

          (((u.ctl 0).atJoin (elaborateText p_guess)).reg 2) (((u.ctl 0).atJoin
          (elaborateText p_guess)).reg 3)) % 2 ^ 64)) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 6)]; exact hreg8 (by omega) (by omega)
      · intro h; change 21 ≤ (u.ctl 0).pc + 1 at h; omega
      · intro h; change (u.ctl 0).pc + 1 ≤ 12 at h; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 15 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1)]; exact hask2 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 27 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
    · -- arith `land` at `19`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((19 : Nat) = 10) by omega,
        show ¬((19 : Nat) = 11) by omega, show ¬((19 : Nat) = 12) by omega, show ¬((19 : Nat) = 13) by omega,
        show ¬((19 : Nat) = 14) by omega, show ¬((19 : Nat) = 15) by omega, show ¬((19 : Nat) = 16) by omega,
        show ¬((19 : Nat) = 17) by omega, show ¬((19 : Nat) = 18) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel
          (((u.ctl 0).atJoin (elaborateText p_guess)).lab 6) (((u.ctl 0).atJoin (elaborateText p_guess)).lab 8)) (
          ((u.ctl 0).atJoin (elaborateText p_guess)).ctlLab) = 0 := by
        simp only [show ((u.ctl 0).atJoin (elaborateText p_guess)).lab 6 = 0 from hbook.1 6,
          show ((u.ctl 0).atJoin (elaborateText p_guess)).lab 8 = 0 from hbook.1 8, ctlLab_atJoin_zero hbook, joinLabel,
          Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 27; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6

          (((u.ctl 0).atJoin (elaborateText p_guess)).reg 6) (((u.ctl 0).atJoin
          (elaborateText p_guess)).reg 8)) % 2 ^ 64)) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 6)]; exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6

          (((u.ctl 0).atJoin (elaborateText p_guess)).reg 6) (((u.ctl 0).atJoin
          (elaborateText p_guess)).reg 8)) % 2 ^ 64)) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 6)]; exact hreg8 (by omega) (by omega)
      · intro h; change 21 ≤ (u.ctl 0).pc + 1 at h; omega
      · intro h; change (u.ctl 0).pc + 1 ≤ 12 at h; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 15 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1)]; exact hask2 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 27 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
    · -- const `0` at `20`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((20 : Nat) = 10) by omega,
        show ¬((20 : Nat) = 11) by omega, show ¬((20 : Nat) = 12) by omega, show ¬((20 : Nat) = 13) by omega,
        show ¬((20 : Nat) = 14) by omega, show ¬((20 : Nat) = 15) by omega, show ¬((20 : Nat) = 16) by omega,
        show ¬((20 : Nat) = 17) by omega, show ¬((20 : Nat) = 18) by omega, show ¬((20 : Nat) = 19) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 27; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 0 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 0)]; exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 0 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 0)]; exact hreg8 (by omega) (by omega)
      · intro h; show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 0 (0 % 2 ^ 64) 0 = 0; rw [updAtSelf]
      · intro h; change (u.ctl 0).pc + 1 ≤ 12 at h; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 15 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1)]; exact hask2 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 27 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
    · -- const `1` at `21`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((21 : Nat) = 10) by omega,
        show ¬((21 : Nat) = 11) by omega, show ¬((21 : Nat) = 12) by omega, show ¬((21 : Nat) = 13) by omega,
        show ¬((21 : Nat) = 14) by omega, show ¬((21 : Nat) = 15) by omega, show ¬((21 : Nat) = 16) by omega,
        show ¬((21 : Nat) = 17) by omega, show ¬((21 : Nat) = 18) by omega, show ¬((21 : Nat) = 19) by omega,
        show ¬((21 : Nat) = 20) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 27; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 1 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 1)]; exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 1 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 1)]; exact hreg8 (by omega) (by omega)
      · intro h
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 1 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 1)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 12 at h; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 15 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1)]; exact hask2 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 27 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
    · -- const `2` at `22`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((22 : Nat) = 10) by omega,
        show ¬((22 : Nat) = 11) by omega, show ¬((22 : Nat) = 12) by omega, show ¬((22 : Nat) = 13) by omega,
        show ¬((22 : Nat) = 14) by omega, show ¬((22 : Nat) = 15) by omega, show ¬((22 : Nat) = 16) by omega,
        show ¬((22 : Nat) = 17) by omega, show ¬((22 : Nat) = 18) by omega, show ¬((22 : Nat) = 19) by omega,
        show ¬((22 : Nat) = 20) by omega, show ¬((22 : Nat) = 21) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 27; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 2 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 2)]; exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 2 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 2)]; exact hreg8 (by omega) (by omega)
      · intro h
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 2 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 2)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 12 at h; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 15 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1)]; exact hask2 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 27 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
    · -- const `3` at `23`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((23 : Nat) = 10) by omega,
        show ¬((23 : Nat) = 11) by omega, show ¬((23 : Nat) = 12) by omega, show ¬((23 : Nat) = 13) by omega,
        show ¬((23 : Nat) = 14) by omega, show ¬((23 : Nat) = 15) by omega, show ¬((23 : Nat) = 16) by omega,
        show ¬((23 : Nat) = 17) by omega, show ¬((23 : Nat) = 18) by omega, show ¬((23 : Nat) = 19) by omega,
        show ¬((23 : Nat) = 20) by omega, show ¬((23 : Nat) = 21) by omega, show ¬((23 : Nat) = 22) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 27; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 3)]; exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 3)]; exact hreg8 (by omega) (by omega)
      · intro h
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 3 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 3)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 12 at h; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 15 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1)]; exact hask2 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 27 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
    · -- const `7` at `24`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((24 : Nat) = 10) by omega,
        show ¬((24 : Nat) = 11) by omega, show ¬((24 : Nat) = 12) by omega, show ¬((24 : Nat) = 13) by omega,
        show ¬((24 : Nat) = 14) by omega, show ¬((24 : Nat) = 15) by omega, show ¬((24 : Nat) = 16) by omega,
        show ¬((24 : Nat) = 17) by omega, show ¬((24 : Nat) = 18) by omega, show ¬((24 : Nat) = 19) by omega,
        show ¬((24 : Nat) = 20) by omega, show ¬((24 : Nat) = 21) by omega, show ¬((24 : Nat) = 22) by omega,
        show ¬((24 : Nat) = 23) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 27; omega
      · intro h11; show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7 (0 % 2 ^ 64) 7 = 0; rw [updAtSelf]
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 7)]; exact hreg8 (by omega) (by omega)
      · intro h
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 7 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 7)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 12 at h; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 15 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1)]; exact hask2 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 27 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
    · -- const `8` at `25`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((25 : Nat) = 10) by omega,
        show ¬((25 : Nat) = 11) by omega, show ¬((25 : Nat) = 12) by omega, show ¬((25 : Nat) = 13) by omega,
        show ¬((25 : Nat) = 14) by omega, show ¬((25 : Nat) = 15) by omega, show ¬((25 : Nat) = 16) by omega,
        show ¬((25 : Nat) = 17) by omega, show ¬((25 : Nat) = 18) by omega, show ¬((25 : Nat) = 19) by omega,
        show ¬((25 : Nat) = 20) by omega, show ¬((25 : Nat) = 21) by omega, show ¬((25 : Nat) = 22) by omega,
        show ¬((25 : Nat) = 23) by omega, show ¬((25 : Nat) = 24) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 27; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 8 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 8)]; exact hreg7 (by omega)
      · intro h1 h2; change 12 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 25 at h2; omega
      · intro h
        show upd ((u.ctl 0).atJoin (elaborateText p_guess)).reg 8 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 8)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 12 at h; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 15 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1)]; exact hask2 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 27 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
    · -- send at `26`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((26 : Nat) = 10) by omega,
        show ¬((26 : Nat) = 11) by omega, show ¬((26 : Nat) = 12) by omega, show ¬((26 : Nat) = 13) by omega,
        show ¬((26 : Nat) = 14) by omega, show ¬((26 : Nat) = 15) by omega, show ¬((26 : Nat) = 16) by omega,
        show ¬((26 : Nat) = 17) by omega, show ¬((26 : Nat) = 18) by omega, show ¬((26 : Nat) = 19) by omega,
        show ¬((26 : Nat) = 20) by omega, show ¬((26 : Nat) = 21) by omega, show ¬((26 : Nat) = 22) by omega,
        show ¬((26 : Nat) = 23) by omega, show ¬((26 : Nat) = 24) by omega, show ¬((26 : Nat) = 25) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg0v : ((u.ctl 0).atJoin (elaborateText p_guess)).reg 0 = 0 := hreg0 (by omega)
      have hlab0 : ((u.ctl 0).atJoin (elaborateText p_guess)).lab 0 = 0 := hbook.1 0
      have hlab6 : ((u.ctl 0).atJoin (elaborateText p_guess)).lab 6 = 0 := hbook.1 6
      have hrel6 : ((u.ctl 0).atJoin (elaborateText p_guess)).rel 6 = false := hbook.2.2.2.1 6
      have hlab : joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_guess)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_guess)).rel 6 then 0 else
          ((u.ctl 0).atJoin (elaborateText p_guess)).lab 6)) (
          ((u.ctl 0).atJoin (elaborateText p_guess)).ctlLab) = 0 := by
        simp only [hlab0, hlab6, hrel6, ctlLab_atJoin_zero hbook, joinLabel, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 27; omega
      · intro h11; show (u.ctl 0).reg 7 = 0; exact hreg7 (by omega)
      · intro h1 h2; change 12 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 25 at h2; omega
      · intro h; show (u.ctl 0).reg 0 = 0; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 12 at h; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 15 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1)]; exact hask2 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 27 at h; omega
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur (Instr.send 0 6 0 0 false none) (u.uarch (hw.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (Instr.send 0 6 0 0 false none)),
          hw.timingCell (u.ref.dom 0),
          hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (Instr.send 0 6 0 0 false none)

          (touchOf (u.ctl 0) ((u.ctl 0).atJoin (elaborateText p_guess)).next (Instr.send 0 6 0 0 false none)), _, _,
          ((u.ctl 0).atJoin (elaborateText p_guess)).reg 6, by rw [hreg0v, hlab]; simp only [hrel6, Bool.false_and,
          authMsg]; rfl, hpc⟩))
    · -- stop at `27`
      rw [hpc, guess_instr_elab] at hinstr
      simp only [show ¬((27 : Nat) = 10) by omega,
        show ¬((27 : Nat) = 11) by omega, show ¬((27 : Nat) = 12) by omega, show ¬((27 : Nat) = 13) by omega,
        show ¬((27 : Nat) = 14) by omega, show ¬((27 : Nat) = 15) by omega, show ¬((27 : Nat) = 16) by omega,
        show ¬((27 : Nat) = 17) by omega, show ¬((27 : Nat) = 18) by omega, show ¬((27 : Nat) = 19) by omega,
        show ¬((27 : Nat) = 20) by omega, show ¬((27 : Nat) = 21) by omega, show ¬((27 : Nat) = 22) by omega,
        show ¬((27 : Nat) = 23) by omega, show ¬((27 : Nat) = 24) by omega, show ¬((27 : Nat) = 25) by omega,
        show ¬((27 : Nat) = 26) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inr (Or.inr (Or.inr rfl))) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        ?_, ctlBook_atJoin hbook,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · intro c hc; show upd u.ref.ended 0 true c = false; rw [updAtOther _ _ hc]; exact hendedOther c hc
      · change 10 ≤ (u.ctl 0).pc; omega
      · change (u.ctl 0).pc ≤ 27; omega
      · intro h11; show (u.ctl 0).reg 7 = 0; exact hreg7 (by omega)
      · intro h1 h2; change (u.ctl 0).pc ≤ 25 at h2; omega
      · intro h; show (u.ctl 0).reg 0 = 0; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc ≤ 12 at h; omega
      · intro h1 h2; change (u.ctl 0).pc ≤ 15 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1)]; exact hask2 (by omega)
      · intro h; change (u.ctl 0).pc < 27 at h; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, hpc⟩))))

end Gabbro.Core.Goal.M1.Ac
