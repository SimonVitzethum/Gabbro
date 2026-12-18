module

public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.PrivActEarlyA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting-step classification at `p_priv` from a free start, middle addresses `18` to
  `26`: the third ask segment, the three arithmetic steps combining the answers, and
  the first two clearing `const`s before the send.
-/

/-- Acting-step classification at `p_priv` from a free start, middle range. -/
theorem priv_act_mid_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPrivFree u)
    (hpcr : (u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19 ∨ (u.ctl 0).pc = 20 ∨
      (u.ctl 0).pc = 21 ∨ (u.ctl 0).pc = 22 ∨ (u.ctl 0).pc = 23 ∨
      (u.ctl 0).pc = 24 ∨ (u.ctl 0).pc = 25 ∨ (u.ctl 0).pc = 26)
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

    · -- message payload `3` at `18`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((18 : Nat) = 10) by omega,
        show ¬((18 : Nat) = 11) by omega, show ¬((18 : Nat) = 12) by omega, show ¬((18 : Nat) = 13) by omega,
        show ¬((18 : Nat) = 14) by omega, show ¬((18 : Nat) = 15) by omega, show ¬((18 : Nat) = 16) by omega,
        show ¬((18 : Nat) = 17) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.label)
          (((u.ctl 0).atJoin (elaborateText p_priv)).msgLab 1))
            (((u.ctl 0).atJoin (elaborateText p_priv)).ctlLab) = 0 := by
        have hmsgLab1 : ((u.ctl 0).atJoin (elaborateText p_priv)).msgLab 1 = 0 :=
          (ctlBook_atJoin hbook).2.2.1 1
        have helim : (((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.label = 0 := by
          cases hmsg : ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1 with
          | none => rfl
          | some m => exact (ctlBook_atJoin hbook).2.2.2.2.2.2 m hmsg
        simp only [helim, hmsgLab1, ctlLab_atJoin_zero hbook, joinLabel, Nat.or_zero,
          Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3
          ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload
          % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 3)]
        exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3
          ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload
          % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 3)]
        exact hreg8 (by omega) (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3
          ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload
          % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 3)]
        exact hreg9 (by omega) (by omega)
      · intro h; change 26 ≤ (u.ctl 0).pc + 1 at h; omega
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2
        show u.ref.askedBy = [(0, 0), (0, 1)]
        exact hask2 (by omega) (by omega)
      · intro h; change 20 ≤ (u.ctl 0).pc + 1 at h; omega
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- ask `9` at `19`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((19 : Nat) = 10) by omega,
        show ¬((19 : Nat) = 11) by omega, show ¬((19 : Nat) = 12) by omega, show ¬((19 : Nat) = 13) by omega,
        show ¬((19 : Nat) = 14) by omega, show ¬((19 : Nat) = 15) by omega, show ¬((19 : Nat) = 16) by omega,
        show ¬((19 : Nat) = 17) by omega, show ¬((19 : Nat) = 18) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg9v : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 = 2 := hreg9 (by omega) (by omega)
      refine ⟨⟨refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11
        show (u.ctl 0).reg 7 = 0
        exact hreg7 (by omega)
      · intro h1 h2
        show (u.ctl 0).reg 8 = 1
        exact hreg8 (by omega) (by omega)
      · intro h1 h2
        show (u.ctl 0).reg 9 = 2
        exact hreg9 (by omega) (by omega)
      · intro h; change 26 ≤ (u.ctl 0).pc + 1 at h; omega
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h
        show u.ref.askedBy ++ [(0, ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9)] = [(0, 0), (0, 1), (0, 2)]
        rw [hreg9v, hask2 (by omega) (by omega)]
        rfl
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur (Instr.ask 9) (u.uarch (hw.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (Instr.ask 9)),
          hw.timingCell (u.ref.dom 0),
          hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (Instr.ask 9)
            (touchOf (u.ctl 0) ((u.ctl 0).atJoin (elaborateText p_priv)).next (Instr.ask 9)), _, _, by rw [hreg9v]
              , hpc⟩))
    · -- take at `20`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((20 : Nat) = 10) by omega,
        show ¬((20 : Nat) = 11) by omega, show ¬((20 : Nat) = 12) by omega, show ¬((20 : Nat) = 13) by omega,
        show ¬((20 : Nat) = 14) by omega, show ¬((20 : Nat) = 15) by omega, show ¬((20 : Nat) = 16) by omega,
        show ¬((20 : Nat) = 17) by omega, show ¬((20 : Nat) = 18) by omega, show ¬((20 : Nat) = 19) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ true,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_take (ctlBook_atJoin hbook)
          (fun m hm => newest_label_zero hcore hm),
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11
        show (u.ctl 0).reg 7 = 0
        exact hreg7 (by omega)
      · intro h1 h2
        show (u.ctl 0).reg 8 = 1
        exact hreg8 (by omega) (by omega)
      · intro h1 h2
        show (u.ctl 0).reg 9 = 2
        exact hreg9 (by omega) (by omega)
      · intro h; change 26 ≤ (u.ctl 0).pc + 1 at h; omega
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h
        show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]
        exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- message payload `4` at `21`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((21 : Nat) = 10) by omega,
        show ¬((21 : Nat) = 11) by omega, show ¬((21 : Nat) = 12) by omega, show ¬((21 : Nat) = 13) by omega,
        show ¬((21 : Nat) = 14) by omega, show ¬((21 : Nat) = 15) by omega, show ¬((21 : Nat) = 16) by omega,
        show ¬((21 : Nat) = 17) by omega, show ¬((21 : Nat) = 18) by omega, show ¬((21 : Nat) = 19) by omega,
        show ¬((21 : Nat) = 20) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.label)
          (((u.ctl 0).atJoin (elaborateText p_priv)).msgLab 1))
            (((u.ctl 0).atJoin (elaborateText p_priv)).ctlLab) = 0 := by
        have hmsgLab1 : ((u.ctl 0).atJoin (elaborateText p_priv)).msgLab 1 = 0 :=
          (ctlBook_atJoin hbook).2.2.1 1
        have helim : (((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.label = 0 := by
          cases hmsg : ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1 with
          | none => rfl
          | some m => exact (ctlBook_atJoin hbook).2.2.2.2.2.2 m hmsg
        simp only [helim, hmsgLab1, ctlLab_atJoin_zero hbook, joinLabel, Nat.or_zero,
          Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4
          ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload
          % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 4)]
        exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4
          ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload
          % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 4)]
        exact hreg8 (by omega) (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4
          ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload
          % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 4)]
        exact hreg9 (by omega) (by omega)
      · intro h; change 26 ≤ (u.ctl 0).pc + 1 at h; omega
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h
        show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]
        exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- arith `land` at `22`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((22 : Nat) = 10) by omega,
        show ¬((22 : Nat) = 11) by omega, show ¬((22 : Nat) = 12) by omega, show ¬((22 : Nat) = 13) by omega,
        show ¬((22 : Nat) = 14) by omega, show ¬((22 : Nat) = 15) by omega, show ¬((22 : Nat) = 16) by omega,
        show ¬((22 : Nat) = 17) by omega, show ¬((22 : Nat) = 18) by omega, show ¬((22 : Nat) = 19) by omega,
        show ¬((22 : Nat) = 20) by omega, show ¬((22 : Nat) = 21) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_priv)).lab 2) (
          ((u.ctl 0).atJoin (elaborateText p_priv)).lab 8))
          (((u.ctl 0).atJoin (elaborateText p_priv)).ctlLab) = 0 := by
        simp only [show ((u.ctl 0).atJoin (elaborateText p_priv)).lab 2 = 0 from hbook.1 2,
          show ((u.ctl 0).atJoin (elaborateText p_priv)).lab 8 = 0 from hbook.1 8, ctlLab_atJoin_zero hbook,
            joinLabel,
          Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 ((Nat.land
          (((u.ctl 0).atJoin (elaborateText p_priv)).reg 2) (((u.ctl 0).atJoin (elaborateText p_priv)).reg 8))
          % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 5)]
        exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 ((Nat.land
          (((u.ctl 0).atJoin (elaborateText p_priv)).reg 2) (((u.ctl 0).atJoin (elaborateText p_priv)).reg 8))
          % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 5)]
        exact hreg8 (by omega) (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 ((Nat.land
          (((u.ctl 0).atJoin (elaborateText p_priv)).reg 2) (((u.ctl 0).atJoin (elaborateText p_priv)).reg 8))
          % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 5)]
        exact hreg9 (by omega) (by omega)
      · intro h; change 26 ≤ (u.ctl 0).pc + 1 at h; omega
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h
        show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]
        exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- arith `lor` at `23`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((23 : Nat) = 10) by omega,
        show ¬((23 : Nat) = 11) by omega, show ¬((23 : Nat) = 12) by omega, show ¬((23 : Nat) = 13) by omega,
        show ¬((23 : Nat) = 14) by omega, show ¬((23 : Nat) = 15) by omega, show ¬((23 : Nat) = 16) by omega,
        show ¬((23 : Nat) = 17) by omega, show ¬((23 : Nat) = 18) by omega, show ¬((23 : Nat) = 19) by omega,
        show ¬((23 : Nat) = 20) by omega, show ¬((23 : Nat) = 21) by omega, show ¬((23 : Nat) = 22) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_priv)).lab 5) (
          ((u.ctl 0).atJoin (elaborateText p_priv)).lab 4))
          (((u.ctl 0).atJoin (elaborateText p_priv)).ctlLab) = 0 := by
        simp only [show ((u.ctl 0).atJoin (elaborateText p_priv)).lab 5 = 0 from hbook.1 5,
          show ((u.ctl 0).atJoin (elaborateText p_priv)).lab 4 = 0 from hbook.1 4, ctlLab_atJoin_zero hbook,
            joinLabel,
          Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 ((Nat.lor
          (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5) (((u.ctl 0).atJoin (elaborateText p_priv)).reg 4))
          % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 5)]
        exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 ((Nat.lor
          (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5) (((u.ctl 0).atJoin (elaborateText p_priv)).reg 4))
          % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 5)]
        exact hreg8 (by omega) (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 ((Nat.lor
          (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5) (((u.ctl 0).atJoin (elaborateText p_priv)).reg 4))
          % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 5)]
        exact hreg9 (by omega) (by omega)
      · intro h; change 26 ≤ (u.ctl 0).pc + 1 at h; omega
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h
        show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]
        exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- arith `land` at `24`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((24 : Nat) = 10) by omega,
        show ¬((24 : Nat) = 11) by omega, show ¬((24 : Nat) = 12) by omega, show ¬((24 : Nat) = 13) by omega,
        show ¬((24 : Nat) = 14) by omega, show ¬((24 : Nat) = 15) by omega, show ¬((24 : Nat) = 16) by omega,
        show ¬((24 : Nat) = 17) by omega, show ¬((24 : Nat) = 18) by omega, show ¬((24 : Nat) = 19) by omega,
        show ¬((24 : Nat) = 20) by omega, show ¬((24 : Nat) = 21) by omega, show ¬((24 : Nat) = 22) by omega,
        show ¬((24 : Nat) = 23) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_priv)).lab 3) (
          ((u.ctl 0).atJoin (elaborateText p_priv)).lab 5))
          (((u.ctl 0).atJoin (elaborateText p_priv)).ctlLab) = 0 := by
        simp only [show ((u.ctl 0).atJoin (elaborateText p_priv)).lab 3 = 0 from hbook.1 3,
          show ((u.ctl 0).atJoin (elaborateText p_priv)).lab 5 = 0 from hbook.1 5, ctlLab_atJoin_zero hbook,
            joinLabel,
          Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6 ((Nat.land
          (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3) (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5))
          % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 6)]
        exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6 ((Nat.land
          (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3) (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5))
          % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 6)]
        exact hreg8 (by omega) (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6 ((Nat.land
          (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3) (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5))
          % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 6)]
        exact hreg9 (by omega) (by omega)
      · intro h; change 26 ≤ (u.ctl 0).pc + 1 at h; omega
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h
        show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]
        exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- const `0` at `25`
      rw [hpc, priv_instr_elab] at hinstr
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
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpend⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · change 10 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 35; omega
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 0 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 0)]
        exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 0 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 0)]
        exact hreg8 (by omega) (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 0 (0 % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 0)]
        exact hreg9 (by omega) (by omega)
      · intro h
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 0 (0 % 2 ^ 64) 0 = 0
        rw [updAtSelf]
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h
        show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]
        exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
    · -- const `1` at `26`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((26 : Nat) = 10) by omega,
        show ¬((26 : Nat) = 11) by omega, show ¬((26 : Nat) = 12) by omega, show ¬((26 : Nat) = 13) by omega,
        show ¬((26 : Nat) = 14) by omega, show ¬((26 : Nat) = 15) by omega, show ¬((26 : Nat) = 16) by omega,
        show ¬((26 : Nat) = 17) by omega, show ¬((26 : Nat) = 18) by omega, show ¬((26 : Nat) = 19) by omega,
        show ¬((26 : Nat) = 20) by omega, show ¬((26 : Nat) = 21) by omega, show ¬((26 : Nat) = 22) by omega,
        show ¬((26 : Nat) = 23) by omega, show ¬((26 : Nat) = 24) by omega, show ¬((26 : Nat) = 25) by omega,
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
      · intro h11
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 1 (0 % 2 ^ 64) 7 = 0
        rw [updAtOther _ _ (by omega : (7 : Nat) ≠ 1)]
        exact hreg7 (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 1 (0 % 2 ^ 64) 8 = 1
        rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 1)]
        exact hreg8 (by omega) (by omega)
      · intro h1 h2
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 1 (0 % 2 ^ 64) 9 = 2
        rw [updAtOther _ _ (by omega : (9 : Nat) ≠ 1)]
        exact hreg9 (by omega) (by omega)
      · intro h
        show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 1 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 1)]
        exact hreg0 (by omega)
      · intro h; change (u.ctl 0).pc + 1 ≤ 13 at h; omega
      · intro h1 h2; change 14 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 16 at h2; omega
      · intro h1 h2; change 17 ≤ (u.ctl 0).pc + 1 at h1; change (u.ctl 0).pc + 1 ≤ 19 at h2; omega
      · intro h
        show u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]
        exact hask3 (by omega)
      · intro h; change (u.ctl 0).pc + 1 < 35 at h; show u.ref.ended 0 = false; exact hendedLt (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))

end Gabbro.Core.Goal.M1.Ac
