module

public import Core.Trusted.Proofs.K3.Goal.Ac.EndsInvA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting-step classification at `p_ends` from a free start: context `0` asks the free
  question in register `0`, takes its answer, branches either to the stop or into the
  sending loop, and sends question and payload at label `0`. A booked control stays
  booked at each instruction (branch labels are `0`), register `0` is never written,
  and the asked-by list grows exactly at the ask.
-/

/-- Acting-step classification at `p_ends` from a free start. -/
theorem ends_act_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvEndsFree u)
    (hpcr : (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8 ∨
      (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 11 ∨
      (u.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 13)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvEndsFree v ∧ EndsEvForm u (some (.act 0 r vv d cell w rd)) := by
  have hu' := hu
  obtain ⟨hcore, hother, hendedOther, hbook, q, hreg0, hpcb, hask0, hask1, hendedImpl,
    hpend⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hq0 : ((u.ctl 0).atJoin (elaborateText p_ends)).reg 0 = q := hreg0
    rcases hpcr with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
    · -- ask at `6`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook),
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · show (u.ctl 0).reg 0 = q; exact hreg0
      · change 6 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 13; omega
      · intro h; change (u.ctl 0).pc + 1 = 6 at h; omega
      · intro h
        show u.ref.askedBy ++ [(0, ((u.ctl 0).atJoin (elaborateText p_ends)).reg 0)] = [(0, q)]
        rw [hq0, hask0 hpc]
        rfl
      · intro h
        show u.ref.ended 0 = false
        exact hendedImpl (by omega)
      · exact Or.inl ⟨q, hw.dur (Instr.ask 0) (u.uarch (hw.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (Instr.ask 0)), hw.timingCell (u.ref.dom 0),
          hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (Instr.ask 0)
            (touchOf (u.ctl 0) ((u.ctl 0).atJoin (elaborateText p_ends)).next (Instr.ask 0)),
          _, _, by rw [hq0], hpc, hreg0⟩
    · -- take at `7`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((7 : Nat) = 6) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ true,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_take (ctlBook_atJoin hbook)
          (fun m hm => newest_label_zero hcore hm),
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · show (u.ctl 0).reg 0 = q; exact hreg0
      · change 6 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 13; omega
      · intro h; change (u.ctl 0).pc + 1 = 6 at h; omega
      · intro h
        show u.ref.askedBy = [(0, q)]
        exact hask1 (by omega)
      · intro h
        show u.ref.ended 0 = false
        exact hendedImpl (by omega)
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))
    · -- msgPayload at `8`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((8 : Nat) = 6) by omega, show ¬((8 : Nat) = 7) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlb : joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_ends)).msg 1).elim
          0 Msg.label) (((u.ctl 0).atJoin (elaborateText p_ends)).msgLab 1))
          (((u.ctl 0).atJoin (elaborateText p_ends)).ctlLab) = 0 := by
        have hmsgLab1 : ((u.ctl 0).atJoin (elaborateText p_ends)).msgLab 1 = 0 :=
          (ctlBook_atJoin hbook).2.2.1 1
        have helim : ((((u.ctl 0).atJoin (elaborateText p_ends)).msg 1).elim 0
            Msg.label) = 0 := by
          cases hmsg : ((u.ctl 0).atJoin (elaborateText p_ends)).msg 1 with
          | none => rfl
          | some m => exact (ctlBook_atJoin hbook).2.2.2.2.2.2 m hmsg
        simp only [helim, hmsgLab1, ctlLab_atJoin_zero hbook, joinLabel, Nat.or_zero,
          Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) hlb,
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · exact (set_reg_other (l := ((u.ctl 0).atJoin (elaborateText p_ends)))
          (by omega : (0 : Nat) ≠ 2)).trans hreg0
      · change 6 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 13; omega
      · intro h; change (u.ctl 0).pc + 1 = 6 at h; omega
      · intro h
        show u.ref.askedBy = [(0, q)]
        exact hask1 (by omega)
      · intro h
        show u.ref.ended 0 = false
        exact hendedImpl (by omega)
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))
    · -- branch at `9`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((9 : Nat) = 6) by omega, show ¬((9 : Nat) = 7) by omega,
        show ¬((9 : Nat) = 8) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken hne =>
        refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
          fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
          hendedOther, ctlBook_branched (ctlBook_atJoin hbook),
          ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
        · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
        · show (u.ctl 0).reg 0 = q; exact hreg0
        · change 6 ≤ 11; omega
        · change 11 ≤ 13; omega
        · intro h; change (11 : Nat) = 6 at h; omega
        · intro h
          show u.ref.askedBy = [(0, q)]
          exact hask1 (by omega)
        · intro h
          show u.ref.ended 0 = false
          exact hendedImpl (by omega)
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))
      | branchNext hz =>
        refine ⟨ ⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
          fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
          hendedOther, ctlBook_branched (ctlBook_atJoin hbook),
          ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
        · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
        · show (u.ctl 0).reg 0 = q; exact hreg0
        · change 6 ≤ (u.ctl 0).pc + 1; omega
        · change (u.ctl 0).pc + 1 ≤ 13; omega
        · intro h; change (u.ctl 0).pc + 1 = 6 at h; omega
        · intro h
          show u.ref.askedBy = [(0, q)]
          exact hask1 (by omega)
        · intro h
          show u.ref.ended 0 = false
          exact hendedImpl (by omega)
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))
    · -- stop at `10`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((10 : Nat) = 6) by omega, show ¬((10 : Nat) = 7) by omega,
        show ¬((10 : Nat) = 8) by omega, show ¬((10 : Nat) = 9) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        ?_, ctlBook_atJoin hbook,
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · intro c hc
        show upd u.ref.ended 0 true c = false
        rw [updAtOther _ _ hc]; exact hendedOther c hc
      · show (u.ctl 0).reg 0 = q; exact hreg0
      · change 6 ≤ (u.ctl 0).pc; omega
      · change (u.ctl 0).pc ≤ 13; omega
      · intro h; change (u.ctl 0).pc = 6 at h; omega
      · intro h
        show u.ref.askedBy = [(0, q)]
        exact hask1 (by omega)
      · intro h
        change (u.ctl 0).pc ≠ 10 at h
        rw [hpc] at h
        exact absurd rfl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl, hpc⟩)))
    · -- take at `11`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((11 : Nat) = 6) by omega, show ¬((11 : Nat) = 7) by omega,
        show ¬((11 : Nat) = 8) by omega, show ¬((11 : Nat) = 9) by omega,
        show ¬((11 : Nat) = 10) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ true,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_take (ctlBook_atJoin hbook)
          (fun m hm => newest_label_zero hcore hm),
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · show (u.ctl 0).reg 0 = q; exact hreg0
      · change 6 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 13; omega
      · intro h; change (u.ctl 0).pc + 1 = 6 at h; omega
      · intro h
        show u.ref.askedBy = [(0, q)]
        exact hask1 (by omega)
      · intro h
        show u.ref.ended 0 = false
        exact hendedImpl (by omega)
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))
    · -- send at `12`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((12 : Nat) = 6) by omega, show ¬((12 : Nat) = 7) by omega,
        show ¬((12 : Nat) = 8) by omega, show ¬((12 : Nat) = 9) by omega,
        show ¬((12 : Nat) = 10) by omega, show ¬((12 : Nat) = 11) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hlab0 : ((u.ctl 0).atJoin (elaborateText p_ends)).lab 0 = 0 := hbook.1 0
      have hrel0 : ((u.ctl 0).atJoin (elaborateText p_ends)).rel 0 = false := hbook.2.2.2.1 0
      have hlab : joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_ends)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_ends)).rel 0 then 0
            else ((u.ctl 0).atJoin (elaborateText p_ends)).lab 0))
          (((u.ctl 0).atJoin (elaborateText p_ends)).ctlLab) = 0 := by
        simp only [hlab0, hrel0, ctlLab_atJoin_zero hbook, joinLabel, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Nat.or_zero, Nat.zero_or]
      refine ⟨⟨refCore_actRef hcore (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook),
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · show (u.ctl 0).reg 0 = q; exact hreg0
      · change 6 ≤ (u.ctl 0).pc + 1; omega
      · change (u.ctl 0).pc + 1 ≤ 13; omega
      · intro h; change (u.ctl 0).pc + 1 = 6 at h; omega
      · intro h
        show u.ref.askedBy = [(0, q)]
        exact hask1 (by omega)
      · intro h
        show u.ref.ended 0 = false
        exact hendedImpl (by omega)
      · exact Or.inr (Or.inl ⟨q, hw.dur (Instr.send 0 0 0 0 false none)
          (u.uarch (hw.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (Instr.send 0 0 0 0 false none)),
          hw.timingCell (u.ref.dom 0),
          hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (Instr.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) ((u.ctl 0).atJoin (elaborateText p_ends)).next
              (Instr.send 0 0 0 0 false none)), _, _,
          by rw [hq0, hlab]; simp only [hrel0, Bool.false_and, authMsg]; rfl, hpc, hreg0⟩)
    · -- jump at `13`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((13 : Nat) = 6) by omega, show ¬((13 : Nat) = 7) by omega,
        show ¬((13 : Nat) = 8) by omega, show ¬((13 : Nat) = 9) by omega,
        show ¬((13 : Nat) = 10) by omega, show ¬((13 : Nat) = 11) by omega,
        show ¬((13 : Nat) = 12) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨refCore_actRef hcore (Or.inl rfl) 0 _ false,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_atJoin hbook,
        ⟨q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩, ?_⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · show (u.ctl 0).reg 0 = q; exact hreg0
      · change 6 ≤ 11; omega
      · change 11 ≤ 13; omega
      · intro h; change (11 : Nat) = 6 at h; omega
      · intro h
        show u.ref.askedBy = [(0, q)]
        exact hask1 (by omega)
      · intro h
        show u.ref.ended 0 = false
        exact hendedImpl (by omega)
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))

end Gabbro.Core.Goal.M1.Ac
