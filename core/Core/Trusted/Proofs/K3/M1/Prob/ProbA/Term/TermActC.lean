module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.TermInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

theorem term_act_sub {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length + 8)
    (hs : CStep (elaborateText p_term) (Decl.ofText p_term) hw u
      (some (.act 0 r vv d cell w rd)) v) :
        TermInv v ∧
    (∀ r' vv' d' cell' w' rd', (some (.act 0 r vv d cell w rd) : Option CEv) =
      some (.act 0 r' vv' d' cell' w' rd') →
      (r = none ∨ (∃ q, r = some (.ask 0 q)) ∨ r = some (.endCtx 0)) ∧
      u.ref.ended 0 = false ∧
      ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨
        ((u.ctl 0).pc = pTermD.length + 6 ∧ (u.ctl 0).reg 2 ≠ 0 ∧ (v.ctl 0).pc = pTermD.length + 10) ∨
        ((u.ctl 0).pc = pTermD.length + 9 ∧ (u.ctl 0).reg 6 ≠ 0 ∧ (v.ctl 0).pc = pTermD.length + 4) ∨
        ((u.ctl 0).pc = pTermD.length + 10 ∧ (v.ctl 0).pc = pTermD.length + 10)) ∧
      (((u.ctl 0).pc = pTermD.length + 7 → (v.ctl 0).reg 3 = (u.ctl 0).reg 3 + 1) ∧
        ((u.ctl 0).pc ≠ pTermD.length + 7 → (v.ctl 0).reg 3 = (u.ctl 0).reg 3)) ∧
      (((u.ctl 0).pc = pTermD.length + 10 → v.ref.ended 0 = true) ∧
        ((u.ctl 0).pc ≠ pTermD.length + 10 → v.ref.ended 0 = u.ref.ended 0)))
:= by
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases hphase with ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, -, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, -, hmsg, hend, h3, h4, h5, -⟩
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · -- sub at `15` to `16`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬(pTermD.length + 8 = pTermD.length) by omega,
        show ¬(pTermD.length + 8 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 8 = pTermD.length + 2) by omega, show ¬(pTermD.length + 8 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 8 = pTermD.length + 4) by omega, show ¬(pTermD.length + 8 = pTermD.length + 5) by omega,
        show ¬(pTermD.length + 8 = pTermD.length + 6) by omega,
        show ¬(pTermD.length + 8 = pTermD.length + 7) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc => (updAtOther _ _ hc).trans (hctlOther c hc),
        fun c hc => hendedOther c hc, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_,
          hmsg, hend, ?_, ?_, ?_, ?_⟩)))))))))⟩, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 6
            (ArithOp.sub.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 4)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 3) % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 6)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 6
            (ArithOp.sub.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 4)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 3) % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 6)]
        exact hreg1
      · show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = pTermD.length + 9
        rw [hpcA, hpc]
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 6
            (ArithOp.sub.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 4)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 3) % 2 ^ 64) 2 = 0
        rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 6)]
        exact hreg2
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 6
            (ArithOp.sub.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 4)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 3) % 2 ^ 64) 3 ≤ 10
        rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 6)]
        exact h3
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 6
            (ArithOp.sub.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 4)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 3) % 2 ^ 64) 4 = 10
        rw [updAtOther _ _ (by omega : (4 : Nat) ≠ 6)]
        exact h4
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 6
            (ArithOp.sub.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 4)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 3) % 2 ^ 64) 5 = 1
        rw [updAtOther _ _ (by omega : (5 : Nat) ≠ 6)]
        exact h5
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 6
            (ArithOp.sub.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 4)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 3) % 2 ^ 64) 6 =
          10 - (u.ctl 0).reg 3
        rw [updAtSelf]
        show ((u.ctl 0).reg 4 + 2 ^ 64 - (u.ctl 0).reg 3 % 2 ^ 64) % 2 ^ 64 =
          10 - (u.ctl 0).reg 3
        rw [h4, Nat.mod_eq_of_lt (show (u.ctl 0).reg 3 < 2 ^ 64 by omega),
          Nat.add_comm 10 (2 ^ 64), Nat.add_sub_assoc h3 (2 ^ 64),
          Nat.add_comm (2 ^ 64) (10 - (u.ctl 0).reg 3), Nat.add_mod_right,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 10 _)
            (show 10 < 2 ^ 64 by omega))]
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        refine ⟨Or.inl rfl, hend, Or.inl ?_,
          ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩,
          ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩⟩
        show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = (u.ctl 0).pc + 1
        rw [hpcA]
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
theorem term_act_branch12 {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length + 9)
    (hs : CStep (elaborateText p_term) (Decl.ofText p_term) hw u
      (some (.act 0 r vv d cell w rd)) v) :
        TermInv v ∧
    (∀ r' vv' d' cell' w' rd', (some (.act 0 r vv d cell w rd) : Option CEv) =
      some (.act 0 r' vv' d' cell' w' rd') →
      (r = none ∨ (∃ q, r = some (.ask 0 q)) ∨ r = some (.endCtx 0)) ∧
      u.ref.ended 0 = false ∧
      ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨
        ((u.ctl 0).pc = pTermD.length + 6 ∧ (u.ctl 0).reg 2 ≠ 0 ∧ (v.ctl 0).pc = pTermD.length + 10) ∨
        ((u.ctl 0).pc = pTermD.length + 9 ∧ (u.ctl 0).reg 6 ≠ 0 ∧ (v.ctl 0).pc = pTermD.length + 4) ∨
        ((u.ctl 0).pc = pTermD.length + 10 ∧ (v.ctl 0).pc = pTermD.length + 10)) ∧
      (((u.ctl 0).pc = pTermD.length + 7 → (v.ctl 0).reg 3 = (u.ctl 0).reg 3 + 1) ∧
        ((u.ctl 0).pc ≠ pTermD.length + 7 → (v.ctl 0).reg 3 = (u.ctl 0).reg 3)) ∧
      (((u.ctl 0).pc = pTermD.length + 10 → v.ref.ended 0 = true) ∧
        ((u.ctl 0).pc ≠ pTermD.length + 10 → v.ref.ended 0 = u.ref.ended 0)))
:= by
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases hphase with ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, -, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, -, hmsg, hend, h3, h4, h5, -⟩
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · -- branch at `16` to `11`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬(pTermD.length + 9 = pTermD.length) by omega,
        show ¬(pTermD.length + 9 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 9 = pTermD.length + 2) by omega, show ¬(pTermD.length + 9 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 9 = pTermD.length + 4) by omega, show ¬(pTermD.length + 9 = pTermD.length + 5) by omega,
        show ¬(pTermD.length + 9 = pTermD.length + 6) by omega, show ¬(pTermD.length + 9 = pTermD.length + 7) by omega,
        show ¬(pTermD.length + 9 = pTermD.length + 8) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken _ _ hreg =>
        have hreg6ne : (u.ctl 0).reg 6 ≠ 0 := hreg
        refine ⟨⟨?_,
          fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
          fun c hc2 => hendedOther c hc2, hreg0, hreg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hreg2, hmsg, hend, ?_, h4, h5,
            True.intro⟩))))⟩, ?_⟩
        · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
        · show (u.ctl 0).reg 3 ≤ 9
          omega
        · intro r vv d cell w rd heq
          simp only [Option.some.injEq, CEv.act.injEq] at heq
          obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          exact ⟨Or.inl rfl, hend, Or.inr (Or.inr (Or.inl ⟨hpc, hreg6ne, rfl⟩)),
            ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩,
            ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩⟩
      | branchNext _ _ hreg =>
        have hreg60 : (u.ctl 0).reg 6 = 0 := hreg
        refine ⟨⟨?_,
          fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
          fun c hc2 => hendedOther c hc2, hreg0, hreg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨?_, True.intro, hmsg, hend, h3, h4, h5, True.intro⟩))))))))))⟩, ?_⟩
        · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
        · show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = pTermD.length + 10
          rw [hpcA, hpc]
        · intro r vv d cell w rd heq
          simp only [Option.some.injEq, CEv.act.injEq] at heq
          obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          refine ⟨Or.inl rfl, hend, Or.inl ?_,
            ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩,
            ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩⟩
          show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = (u.ctl 0).pc + 1
          rw [hpcA]
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
theorem term_act_stop {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length + 10)
    (hs : CStep (elaborateText p_term) (Decl.ofText p_term) hw u
      (some (.act 0 r vv d cell w rd)) v) :
        TermInv v ∧
    (∀ r' vv' d' cell' w' rd', (some (.act 0 r vv d cell w rd) : Option CEv) =
      some (.act 0 r' vv' d' cell' w' rd') →
      (r = none ∨ (∃ q, r = some (.ask 0 q)) ∨ r = some (.endCtx 0)) ∧
      u.ref.ended 0 = false ∧
      ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨
        ((u.ctl 0).pc = pTermD.length + 6 ∧ (u.ctl 0).reg 2 ≠ 0 ∧ (v.ctl 0).pc = pTermD.length + 10) ∨
        ((u.ctl 0).pc = pTermD.length + 9 ∧ (u.ctl 0).reg 6 ≠ 0 ∧ (v.ctl 0).pc = pTermD.length + 4) ∨
        ((u.ctl 0).pc = pTermD.length + 10 ∧ (v.ctl 0).pc = pTermD.length + 10)) ∧
      (((u.ctl 0).pc = pTermD.length + 7 → (v.ctl 0).reg 3 = (u.ctl 0).reg 3 + 1) ∧
        ((u.ctl 0).pc ≠ pTermD.length + 7 → (v.ctl 0).reg 3 = (u.ctl 0).reg 3)) ∧
      (((u.ctl 0).pc = pTermD.length + 10 → v.ref.ended 0 = true) ∧
        ((u.ctl 0).pc ≠ pTermD.length + 10 → v.ref.ended 0 = u.ref.ended 0)))
:= by
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases hphase with ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, -, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, -, hmsg, hend, h3, h4, h5, -⟩
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · -- stop at `17` to ended
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬(pTermD.length + 10 = pTermD.length) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 2) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 4) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 5) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 6) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 7) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 8) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 9) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        ?_, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨hpc, True.intro, hmsg, ?_, h3, h4, h5, True.intro⟩))))))))))⟩, ?_⟩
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
        exact ⟨Or.inr (Or.inr rfl), hend, Or.inr (Or.inr (Or.inr ⟨hpc, hpc⟩)),
          ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩,
          ⟨fun _ => updAtSelf u.ref.ended 0 true,
            fun hcon => absurd hpc hcon⟩⟩
    · rw [hend] at hended
      cases hended

end Gabbro.Core.Goal.M1
