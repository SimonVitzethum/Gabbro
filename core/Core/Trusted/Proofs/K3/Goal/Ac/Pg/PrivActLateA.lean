module

public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.PrivActMidA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting-step classification at `p_priv` from a free start, late addresses `27` to
  `35`: the remaining clearing `const`s, the send at label `0` and the stop.
-/

/-- Acting-step classification at `p_priv` from a free start, late range. -/
theorem priv_act_late_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPrivFree u)
    (hpcr : (u.ctl 0).pc = 27 ∨ (u.ctl 0).pc = 28 ∨ (u.ctl 0).pc = 29 ∨
      (u.ctl 0).pc = 30 ∨ (u.ctl 0).pc = 31 ∨ (u.ctl 0).pc = 32 ∨
      (u.ctl 0).pc = 33 ∨ (u.ctl 0).pc = 34 ∨ (u.ctl 0).pc = 35)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvPrivFree v ∧ PrivEvForm u (some (.act 0 r vv d cell w rd)) := by
  have hu' := hu
  obtain ⟨hcore, hother, hendedOther, hbook, hpcb, hreg7, hreg8, hreg9, hreg0,
    hask0, hask1, hask2, hask3, hendedLt, hpend⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases hpcr with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc

    · -- const `5` at `27`
      rw [hpc, priv_instr_elab] at hinstr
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
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 5)]; exact hreg7 (by omega)
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 5)]; exact hreg8 (by omega) (by omega)
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 (0 % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 5)]; exact hreg9 (by omega) (by omega)
      · intro h; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 5)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]; exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- const `2` at `28`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((28 : Nat) = 10) by omega,
        show ¬((28 : Nat) = 11) by omega, show ¬((28 : Nat) = 12) by omega, show ¬((28 : Nat) = 13) by omega,
        show ¬((28 : Nat) = 14) by omega, show ¬((28 : Nat) = 15) by omega, show ¬((28 : Nat) = 16) by omega,
        show ¬((28 : Nat) = 17) by omega, show ¬((28 : Nat) = 18) by omega, show ¬((28 : Nat) = 19) by omega,
        show ¬((28 : Nat) = 20) by omega, show ¬((28 : Nat) = 21) by omega, show ¬((28 : Nat) = 22) by omega,
        show ¬((28 : Nat) = 23) by omega, show ¬((28 : Nat) = 24) by omega, show ¬((28 : Nat) = 25) by omega,
        show ¬((28 : Nat) = 26) by omega, show ¬((28 : Nat) = 27) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 2)]; exact hreg7 (by omega)
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 2)]; exact hreg8 (by omega) (by omega)
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2 (0 % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 2)]; exact hreg9 (by omega) (by omega)
      · intro h; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 2)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]; exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- const `3` at `29`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((29 : Nat) = 10) by omega,
        show ¬((29 : Nat) = 11) by omega, show ¬((29 : Nat) = 12) by omega, show ¬((29 : Nat) = 13) by omega,
        show ¬((29 : Nat) = 14) by omega, show ¬((29 : Nat) = 15) by omega, show ¬((29 : Nat) = 16) by omega,
        show ¬((29 : Nat) = 17) by omega, show ¬((29 : Nat) = 18) by omega, show ¬((29 : Nat) = 19) by omega,
        show ¬((29 : Nat) = 20) by omega, show ¬((29 : Nat) = 21) by omega, show ¬((29 : Nat) = 22) by omega,
        show ¬((29 : Nat) = 23) by omega, show ¬((29 : Nat) = 24) by omega, show ¬((29 : Nat) = 25) by omega,
        show ¬((29 : Nat) = 26) by omega, show ¬((29 : Nat) = 27) by omega, show ¬((29 : Nat) = 28) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 3)]; exact hreg7 (by omega)
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 3)]; exact hreg8 (by omega) (by omega)
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3 (0 % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 3)]; exact hreg9 (by omega) (by omega)
      · intro h; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 3)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]; exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- const `4` at `30`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((30 : Nat) = 10) by omega,
        show ¬((30 : Nat) = 11) by omega, show ¬((30 : Nat) = 12) by omega, show ¬((30 : Nat) = 13) by omega,
        show ¬((30 : Nat) = 14) by omega, show ¬((30 : Nat) = 15) by omega, show ¬((30 : Nat) = 16) by omega,
        show ¬((30 : Nat) = 17) by omega, show ¬((30 : Nat) = 18) by omega, show ¬((30 : Nat) = 19) by omega,
        show ¬((30 : Nat) = 20) by omega, show ¬((30 : Nat) = 21) by omega, show ¬((30 : Nat) = 22) by omega,
        show ¬((30 : Nat) = 23) by omega, show ¬((30 : Nat) = 24) by omega, show ¬((30 : Nat) = 25) by omega,
        show ¬((30 : Nat) = 26) by omega, show ¬((30 : Nat) = 27) by omega, show ¬((30 : Nat) = 28) by omega,
        show ¬((30 : Nat) = 29) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 4)]; exact hreg7 (by omega)
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 4)]; exact hreg8 (by omega) (by omega)
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4 (0 % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 4)]; exact hreg9 (by omega) (by omega)
      · intro h; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 4)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]; exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- const `7` at `31`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((31 : Nat) = 10) by omega,
        show ¬((31 : Nat) = 11) by omega, show ¬((31 : Nat) = 12) by omega, show ¬((31 : Nat) = 13) by omega,
        show ¬((31 : Nat) = 14) by omega, show ¬((31 : Nat) = 15) by omega, show ¬((31 : Nat) = 16) by omega,
        show ¬((31 : Nat) = 17) by omega, show ¬((31 : Nat) = 18) by omega, show ¬((31 : Nat) = 19) by omega,
        show ¬((31 : Nat) = 20) by omega, show ¬((31 : Nat) = 21) by omega, show ¬((31 : Nat) = 22) by omega,
        show ¬((31 : Nat) = 23) by omega, show ¬((31 : Nat) = 24) by omega, show ¬((31 : Nat) = 25) by omega,
        show ¬((31 : Nat) = 26) by omega, show ¬((31 : Nat) = 27) by omega, show ¬((31 : Nat) = 28) by omega,
        show ¬((31 : Nat) = 29) by omega, show ¬((31 : Nat) = 30) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 (0 % 2 ^ 64) 7 = 0; rw [updAtSelf]
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 7)]; exact hreg8 (by omega) (by omega)
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 (0 % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 7)]; exact hreg9 (by omega) (by omega)
      · intro h; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 7)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]; exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- const `8` at `32`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((32 : Nat) = 10) by omega,
        show ¬((32 : Nat) = 11) by omega, show ¬((32 : Nat) = 12) by omega, show ¬((32 : Nat) = 13) by omega,
        show ¬((32 : Nat) = 14) by omega, show ¬((32 : Nat) = 15) by omega, show ¬((32 : Nat) = 16) by omega,
        show ¬((32 : Nat) = 17) by omega, show ¬((32 : Nat) = 18) by omega, show ¬((32 : Nat) = 19) by omega,
        show ¬((32 : Nat) = 20) by omega, show ¬((32 : Nat) = 21) by omega, show ¬((32 : Nat) = 22) by omega,
        show ¬((32 : Nat) = 23) by omega, show ¬((32 : Nat) = 24) by omega, show ¬((32 : Nat) = 25) by omega,
        show ¬((32 : Nat) = 26) by omega, show ¬((32 : Nat) = 27) by omega, show ¬((32 : Nat) = 28) by omega,
        show ¬((32 : Nat) = 29) by omega, show ¬((32 : Nat) = 30) by omega, show ¬((32 : Nat) = 31) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 8)]; exact hreg7 (by omega)
      · intro h1 h2; change 12 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 32 at h2; omega
      · intro h1 h2; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 (0 % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 8)]; exact hreg9 (by omega) (by omega)
      · intro h; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 8)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]; exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- const `9` at `33`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((33 : Nat) = 10) by omega,
        show ¬((33 : Nat) = 11) by omega, show ¬((33 : Nat) = 12) by omega, show ¬((33 : Nat) = 13) by omega,
        show ¬((33 : Nat) = 14) by omega, show ¬((33 : Nat) = 15) by omega, show ¬((33 : Nat) = 16) by omega,
        show ¬((33 : Nat) = 17) by omega, show ¬((33 : Nat) = 18) by omega, show ¬((33 : Nat) = 19) by omega,
        show ¬((33 : Nat) = 20) by omega, show ¬((33 : Nat) = 21) by omega, show ¬((33 : Nat) = 22) by omega,
        show ¬((33 : Nat) = 23) by omega, show ¬((33 : Nat) = 24) by omega, show ¬((33 : Nat) = 25) by omega,
        show ¬((33 : Nat) = 26) by omega, show ¬((33 : Nat) = 27) by omega, show ¬((33 : Nat) = 28) by omega,
        show ¬((33 : Nat) = 29) by omega, show ¬((33 : Nat) = 30) by omega, show ¬((33 : Nat) = 31) by omega,
        show ¬((33 : Nat) = 32) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 9)]; exact hreg7 (by omega)
      · intro h1 h2; change 12 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 32 at h2; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 33 at h2; omega
      · intro h; show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 9)]; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]; exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- send at `34`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((34 : Nat) = 10) by omega,
        show ¬((34 : Nat) = 11) by omega, show ¬((34 : Nat) = 12) by omega, show ¬((34 : Nat) = 13) by omega,
        show ¬((34 : Nat) = 14) by omega, show ¬((34 : Nat) = 15) by omega, show ¬((34 : Nat) = 16) by omega,
        show ¬((34 : Nat) = 17) by omega, show ¬((34 : Nat) = 18) by omega, show ¬((34 : Nat) = 19) by omega,
        show ¬((34 : Nat) = 20) by omega, show ¬((34 : Nat) = 21) by omega, show ¬((34 : Nat) = 22) by omega,
        show ¬((34 : Nat) = 23) by omega, show ¬((34 : Nat) = 24) by omega, show ¬((34 : Nat) = 25) by omega,
        show ¬((34 : Nat) = 26) by omega, show ¬((34 : Nat) = 27) by omega, show ¬((34 : Nat) = 28) by omega,
        show ¬((34 : Nat) = 29) by omega, show ¬((34 : Nat) = 30) by omega, show ¬((34 : Nat) = 31) by omega,
        show ¬((34 : Nat) = 32) by omega, show ¬((34 : Nat) = 33) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg0v : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 0 = 0 := hreg0 (by omega)
      have hlab0 : ((u.ctl 0).atJoin (elaborateText p_priv)).lab 0 = 0 := hbook.1 0
      have hlab6 : ((u.ctl 0).atJoin (elaborateText p_priv)).lab 6 = 0 := hbook.1 6
      have hrel6 : ((u.ctl 0).atJoin (elaborateText p_priv)).rel 6 = false := hbook.2.2.2.1 6
      have hlab : joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_priv)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_priv)).rel 6 then 0
            else ((u.ctl 0).atJoin (elaborateText p_priv)).lab 6))
              (((u.ctl 0).atJoin (elaborateText p_priv)).ctlLab) = 0 := by
        simp only [hlab0, hlab6, hrel6, ctlLab_atJoin_zero hbook, joinLabel, Bool.false_and,
          Bool.false_eq_true,
          ↓reduceIte, Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11; show (u.ctl 0).reg 7 = 0; exact hreg7 (by omega)
      · intro h1 h2; change 12 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 32 at h2; omega
      · intro h1 h2; change 13 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 33 at h2; omega
      · intro h; show (u.ctl 0).reg 0 = 0; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]; exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw.dur (Instr.send 0 6 0 0 false none) (u.uarch
        (hw.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (Instr.send 0 6 0 0 false none)),
          hw.timingCell (u.ref.dom 0),
          hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (Instr.send 0 6 0 0 false none)
            (touchOf (u.ctl 0) ((u.ctl 0).atJoin (elaborateText p_priv)).next (Instr.send 0 6 0 0 false none)), _, _
              , ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6,
          by rw [hreg0v, hlab]; simp only [hrel6, Bool.false_and, authMsg]; rfl, hpc⟩)))
    · -- stop at `35`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((35 : Nat) = 10) by omega,
        show ¬((35 : Nat) = 11) by omega, show ¬((35 : Nat) = 12) by omega, show ¬((35 : Nat) = 13) by omega,
        show ¬((35 : Nat) = 14) by omega, show ¬((35 : Nat) = 15) by omega, show ¬((35 : Nat) = 16) by omega,
        show ¬((35 : Nat) = 17) by omega, show ¬((35 : Nat) = 18) by omega, show ¬((35 : Nat) = 19) by omega,
        show ¬((35 : Nat) = 20) by omega, show ¬((35 : Nat) = 21) by omega, show ¬((35 : Nat) = 22) by omega,
        show ¬((35 : Nat) = 23) by omega, show ¬((35 : Nat) = 24) by omega, show ¬((35 : Nat) = 25) by omega,
        show ¬((35 : Nat) = 26) by omega, show ¬((35 : Nat) = 27) by omega, show ¬((35 : Nat) = 28) by omega,
        show ¬((35 : Nat) = 29) by omega, show ¬((35 : Nat) = 30) by omega, show ¬((35 : Nat) = 31) by omega,
        show ¬((35 : Nat) = 32) by omega, show ¬((35 : Nat) = 33) by omega, show ¬((35 : Nat) = 34) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        ?_, ctlBook_atJoin hbook,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · intro c hc
        show upd u.ref.ended 0 true c = false
        rw [updAtOther _ _ hc]; exact hendedOther c hc
      · change 10 ≤ (u.ctl 0).pc; omega
      · change (u.ctl 0).pc ≤ 35; omega
      · intro h11; show (u.ctl 0).reg 7 = 0; exact hreg7 (by omega)
      · intro h1 h2; change (u.ctl 0).pc ≤ 32 at h2; omega
      · intro h1 h2; change (u.ctl 0).pc ≤ 33 at h2; omega
      · intro h; show (u.ctl 0).reg 0 = 0; exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc ≤ 13 at h; omega
      · intro h1 h2; change (u.ctl 0).pc ≤ 16 at h2; omega
      · intro h1 h2; change (u.ctl 0).pc ≤ 19 at h2; omega
      · intro h; show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]; exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc < 35 at h; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl, hpc⟩)))))

end Gabbro.Core.Goal.M1.Ac
