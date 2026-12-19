module

public import Core.Trusted.Proofs.K3.Goal.Ac.TermInvA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting-step classification at `p_term` from a free start: context `0` asks the free
  question in register `0`, then takes answers in a counting loop, branching to the
  stop on a nonzero payload or when the count expires. A booked control stays booked
  at each instruction (branch labels are `0`), register `0` is never written, and the
  asked-by list grows exactly at the ask.
-/

/-- Acting-step classification at `p_term` from a free start. -/
theorem term_act_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvTermFree u)
    (hpcr : (u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨
      (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 11 ∨ (u.ctl 0).pc = 12 ∨
      (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15 ∨
      (u.ctl 0).pc = 16 ∨ (u.ctl 0).pc = 17)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_term) (Decl.ofText p_term) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvTermFree v ∧ TermEvForm u (some (.act 0 r vv d cell w rd)) := by
  have hu' := hu
  obtain ⟨hcore, hother, hendedOther, hbook, q, hreg0, hpcb, hask0, hask1, hendedImpl,
    hpend⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hq0 : ((u.ctl 0).atJoin (elaborateText p_term)).reg 0 = q := hreg0
    rcases hpcr with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc

    · -- ask at `7`
      rw [hpc, term_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook),
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · show (u.ctl 0).reg 0 = q; exact hreg0
      · change 7 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 17; omega
      · intro h; change (u.ctl 0).pc + 1 = 7 at h; omega
      · intro h; show u.ref.askedBy ++ [(0, ((u.ctl 0).atJoin (elaborateText p_term)).reg 0)] = [(0, q)]
        rw [hq0, hask0 hpc]
        rfl
      · intro h; show u.ref.ended 0 = false; exact hendedImpl (by omega)
      · exact Or.inl ⟨q, hw.dur (Instr.ask 0) (u.uarch (hw.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (Instr.ask 0)),
          hw.timingCell (u.ref.dom 0),
            hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (Instr.ask 0)
              (touchOf (u.ctl 0) ((u.ctl 0).atJoin (elaborateText p_term)).next (Instr.ask 0)), _, _, by rw [hq0]
                , hpc, hreg0⟩
    · -- const `3` at `8`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬((8 : Nat) = 7) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · exact (set_reg_other (l := ((u.ctl 0).atJoin (elaborateText p_term))) (by omega : (0 : Nat) ≠ 3)).trans hreg0
      · change 7 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 17; omega
      · intro h; change (u.ctl 0).pc + 1 = 7 at h; omega
      · intro h; show u.ref.askedBy = [(0, q)]; exact hask1 (by omega)
      · intro h; show u.ref.ended 0 = false; exact hendedImpl (by omega)
      · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
    · -- const `4` at `9`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬((9 : Nat) = 7) by omega,
        show ¬((9 : Nat) = 8) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · exact (set_reg_other (l := ((u.ctl 0).atJoin (elaborateText p_term))) (by omega : (0 : Nat) ≠ 4)).trans hreg0
      · change 7 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 17; omega
      · intro h; change (u.ctl 0).pc + 1 = 7 at h; omega
      · intro h; show u.ref.askedBy = [(0, q)]; exact hask1 (by omega)
      · intro h; show u.ref.ended 0 = false; exact hendedImpl (by omega)
      · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
    · -- const `5` at `10`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬((10 : Nat) = 7) by omega,
        show ¬((10 : Nat) = 8) by omega, show ¬((10 : Nat) = 9) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · exact (set_reg_other (l := ((u.ctl 0).atJoin (elaborateText p_term))) (by omega : (0 : Nat) ≠ 5)).trans hreg0
      · change 7 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 17; omega
      · intro h; change (u.ctl 0).pc + 1 = 7 at h; omega
      · intro h; show u.ref.askedBy = [(0, q)]; exact hask1 (by omega)
      · intro h; show u.ref.ended 0 = false; exact hendedImpl (by omega)
      · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
    · -- take at `11`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬((11 : Nat) = 7) by omega,
        show ¬((11 : Nat) = 8) by omega, show ¬((11 : Nat) = 9) by omega, show ¬((11 : Nat) = 10) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ true,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_take (ctlBook_atJoin hbook) (fun m hm => newest_label_zero hcore hm),
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · show (u.ctl 0).reg 0 = q; exact hreg0
      · change 7 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 17; omega
      · intro h; change (u.ctl 0).pc + 1 = 7 at h; omega
      · intro h; show u.ref.askedBy = [(0, q)]; exact hask1 (by omega)
      · intro h; show u.ref.ended 0 = false; exact hendedImpl (by omega)
      · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
    · -- message payload `2` at `12`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬((12 : Nat) = 7) by omega,
        show ¬((12 : Nat) = 8) by omega, show ¬((12 : Nat) = 9) by omega, show ¬((12 : Nat) = 10) by omega,
        show ¬((12 : Nat) = 11) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_term)).msg 1).elim 0 Msg.label)
          (((u.ctl 0).atJoin (elaborateText p_term)).msgLab 1))
          (((u.ctl 0).atJoin (elaborateText p_term)).ctlLab) = 0 := by
        have hmsgLab1 : ((u.ctl 0).atJoin (elaborateText p_term)).msgLab 1 = 0 := (ctlBook_atJoin hbook).2.2.1 1
        have helim : (((u.ctl 0).atJoin (elaborateText p_term)).msg 1).elim 0 Msg.label = 0 := by
          cases hmsg : ((u.ctl 0).atJoin (elaborateText p_term)).msg 1 with
          | none => rfl
          | some m => exact (ctlBook_atJoin hbook).2.2.2.2.2.2 m hmsg
        simp only [helim, hmsgLab1, ctlLab_atJoin_zero hbook, joinLabel, Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · exact (set_reg_other (l := ((u.ctl 0).atJoin (elaborateText p_term))) (by omega : (0 : Nat) ≠ 2)).trans hreg0
      · change 7 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 17; omega
      · intro h; change (u.ctl 0).pc + 1 = 7 at h; omega
      · intro h; show u.ref.askedBy = [(0, q)]; exact hask1 (by omega)
      · intro h; show u.ref.ended 0 = false; exact hendedImpl (by omega)
      · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
    · -- branch at `13`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬((13 : Nat) = 7) by omega,
        show ¬((13 : Nat) = 8) by omega, show ¬((13 : Nat) = 9) by omega, show ¬((13 : Nat) = 10) by omega,
        show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken hne =>
        refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
          fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
          hendedOther, ctlBook_branched (ctlBook_atJoin hbook),
          ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
        · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
        · show (u.ctl 0).reg 0 = q; exact hreg0
        · change 7 ≤ 17; omega
        · change 17 ≤ 17; omega
        · intro h; change (17 : Nat) = 7 at h; omega
        · intro h
          show u.ref.askedBy = [(0, q)]
          exact hask1 (by omega)
        · intro h
          show u.ref.ended 0 = false
          exact hendedImpl (by omega)
        · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
      | branchNext hz =>
        refine ⟨ ⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
          fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
          hendedOther, ctlBook_branched (ctlBook_atJoin hbook),
          ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
        · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
        · show (u.ctl 0).reg 0 = q; exact hreg0
        · change 7 ≤ (u.ctl 0).pc + 1; omega
        · change (u.ctl 0).pc + 1 ≤ 17; omega
        · intro h; change (u.ctl 0).pc + 1 = 7 at h; omega
        · intro h
          show u.ref.askedBy = [(0, q)]
          exact hask1 (by omega)
        · intro h
          show u.ref.ended 0 = false
          exact hendedImpl (by omega)
        · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
    · -- arith `add` at `14`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬((14 : Nat) = 7) by omega,
        show ¬((14 : Nat) = 8) by omega, show ¬((14 : Nat) = 9) by omega, show ¬((14 : Nat) = 10) by omega,
        show ¬((14 : Nat) = 11) by omega, show ¬((14 : Nat) = 12) by omega, show ¬((14 : Nat) = 13) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_term)).lab 3)
        (((u.ctl 0).atJoin (elaborateText p_term)).lab 5)) (
          ((u.ctl 0).atJoin (elaborateText p_term)).ctlLab) = 0 := by
        simp only [show ((u.ctl 0).atJoin (elaborateText p_term)).lab 3 = 0 from hbook.1 3,
          show ((u.ctl 0).atJoin (elaborateText p_term)).lab 5 = 0 from hbook.1 5, ctlLab_atJoin_zero hbook,
            joinLabel,
          Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · exact (set_reg_other (l := ((u.ctl 0).atJoin (elaborateText p_term))) (by omega : (0 : Nat) ≠ 3)).trans hreg0
      · change 7 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 17; omega
      · intro h; change (u.ctl 0).pc + 1 = 7 at h; omega
      · intro h; show u.ref.askedBy = [(0, q)]; exact hask1 (by omega)
      · intro h; show u.ref.ended 0 = false; exact hendedImpl (by omega)
      · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
    · -- arith `sub` at `15`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬((15 : Nat) = 7) by omega,
        show ¬((15 : Nat) = 8) by omega, show ¬((15 : Nat) = 9) by omega, show ¬((15 : Nat) = 10) by omega,
        show ¬((15 : Nat) = 11) by omega, show ¬((15 : Nat) = 12) by omega, show ¬((15 : Nat) = 13) by omega,
        show ¬((15 : Nat) = 14) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_term)).lab 4)
        (((u.ctl 0).atJoin (elaborateText p_term)).lab 3)) (
          ((u.ctl 0).atJoin (elaborateText p_term)).ctlLab) = 0 := by
        simp only [show ((u.ctl 0).atJoin (elaborateText p_term)).lab 4 = 0 from hbook.1 4,
          show ((u.ctl 0).atJoin (elaborateText p_term)).lab 3 = 0 from hbook.1 3, ctlLab_atJoin_zero hbook,
            joinLabel,
          Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · exact (set_reg_other (l := ((u.ctl 0).atJoin (elaborateText p_term))) (by omega : (0 : Nat) ≠ 6)).trans hreg0
      · change 7 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 17; omega
      · intro h; change (u.ctl 0).pc + 1 = 7 at h; omega
      · intro h; show u.ref.askedBy = [(0, q)]; exact hask1 (by omega)
      · intro h; show u.ref.ended 0 = false; exact hendedImpl (by omega)
      · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
    · -- branch at `16`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬((16 : Nat) = 7) by omega,
        show ¬((16 : Nat) = 8) by omega, show ¬((16 : Nat) = 9) by omega, show ¬((16 : Nat) = 10) by omega,
        show ¬((16 : Nat) = 11) by omega, show ¬((16 : Nat) = 12) by omega, show ¬((16 : Nat) = 13) by omega,
        show ¬((16 : Nat) = 14) by omega, show ¬((16 : Nat) = 15) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken hne =>
        refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
          fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
          hendedOther, ctlBook_branched (ctlBook_atJoin hbook),
          ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
        · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
        · show (u.ctl 0).reg 0 = q; exact hreg0
        · change 7 ≤ 11; omega
        · change 11 ≤ 17; omega
        · intro h; change (11 : Nat) = 7 at h; omega
        · intro h
          show u.ref.askedBy = [(0, q)]
          exact hask1 (by omega)
        · intro h
          show u.ref.ended 0 = false
          exact hendedImpl (by omega)
        · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
      | branchNext hz =>
        refine ⟨ ⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
          fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
          hendedOther, ctlBook_branched (ctlBook_atJoin hbook),
          ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
        · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
        · show (u.ctl 0).reg 0 = q; exact hreg0
        · change 7 ≤ (u.ctl 0).pc + 1; omega
        · change (u.ctl 0).pc + 1 ≤ 17; omega
        · intro h; change (u.ctl 0).pc + 1 = 7 at h; omega
        · intro h
          show u.ref.askedBy = [(0, q)]
          exact hask1 (by omega)
        · intro h
          show u.ref.ended 0 = false
          exact hendedImpl (by omega)
        · exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
    · -- stop at `17`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬((17 : Nat) = 7) by omega,
        show ¬((17 : Nat) = 8) by omega, show ¬((17 : Nat) = 9) by omega, show ¬((17 : Nat) = 10) by omega,
        show ¬((17 : Nat) = 11) by omega, show ¬((17 : Nat) = 12) by omega, show ¬((17 : Nat) = 13) by omega,
        show ¬((17 : Nat) = 14) by omega, show ¬((17 : Nat) = 15) by omega, show ¬((17 : Nat) = 16) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        ?_, ctlBook_atJoin hbook,
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · intro c hc; show upd u.ref.ended 0 true c = false; rw [updAtOther _ _ hc]; exact hendedOther c hc
      · show (u.ctl 0).reg 0 = q; exact hreg0
      · change 7 ≤ (u.ctl 0).pc; omega
      · change (u.ctl 0).pc ≤ 17; omega
      · intro h; change (u.ctl 0).pc = 7 at h; omega
      · intro h; show u.ref.askedBy = [(0, q)]; exact hask1 (by omega)
      · intro h; change (u.ctl 0).pc < 17 at h; omega
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl, hpc⟩))

end Gabbro.Core.Goal.M1.Ac
