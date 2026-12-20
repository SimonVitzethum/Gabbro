module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.TermInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsClass

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

theorem term_act_msgPayload {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length + 5)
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
    · -- message payload at `12` to `13`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬(pTermD.length + 5 = pTermD.length) by omega,
        show ¬(pTermD.length + 5 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 5 = pTermD.length + 2) by omega, show ¬(pTermD.length + 5 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 5 = pTermD.length + 4) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc => (updAtOther _ _ hc).trans (hctlOther c hc),
        fun c hc => hendedOther c hc, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, hmsg, hend, ?_,
          ?_, ?_, True.intro⟩))))))⟩, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_term)).msg 1).elim 0 Msg.payload % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 2)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_term)).msg 1).elim 0 Msg.payload % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 2)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_term)).msg 1).elim 0 Msg.payload % 2 ^ 64) 2 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        rw [updAtSelf]
        show (((u.ctl 0).msg 1).elim 0 Msg.payload) % 2 ^ 64 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        cases hmsg1 : (u.ctl 0).msg 1 with
        | none => rfl
        | some m =>
          rw [Nat.mod_eq_of_lt]
          rcases hmsg with hnone | ⟨m', hm', hmem, -⟩
          · rw [hmsg1] at hnone
            cases hnone
          · obtain rfl : m' = m := by
              rw [hmsg1] at hm'
              simp only [Option.some.injEq] at hm'
              exact hm'.symm
            exact refCore_payload_lt hcore hmem
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_term)).msg 1).elim 0 Msg.payload % 2 ^ 64) 3 ≤ 9
        rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 2)]
        exact h3
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_term)).msg 1).elim 0 Msg.payload % 2 ^ 64) 4 = 10
        rw [updAtOther _ _ (by omega : (4 : Nat) ≠ 2)]
        exact h4
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_term)).msg 1).elim 0 Msg.payload % 2 ^ 64) 5 = 1
        rw [updAtOther _ _ (by omega : (5 : Nat) ≠ 2)]
        exact h5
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
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
theorem term_act_branch9 {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length + 6)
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
    · -- branch at `13` to `17`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬(pTermD.length + 6 = pTermD.length) by omega,
        show ¬(pTermD.length + 6 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 6 = pTermD.length + 2) by omega, show ¬(pTermD.length + 6 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 6 = pTermD.length + 4) by omega,
        show ¬(pTermD.length + 6 = pTermD.length + 5) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken _ _ hreg =>
        have hreg2ne : (u.ctl 0).reg 2 ≠ 0 := hreg
        refine ⟨⟨?_,
          fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
          fun c hc2 => hendedOther c hc2, hreg0, hreg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, True.intro, hmsg, hend, ?_, h4, h5, True.intro⟩))))))))))⟩, ?_⟩
        · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
        · show (u.ctl 0).reg 3 ≤ 10
          omega
        · intro r vv d cell w rd heq
          simp only [Option.some.injEq, CEv.act.injEq] at heq
          obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          exact ⟨Or.inl rfl, hend, Or.inr (Or.inl ⟨hpc, hreg2ne, rfl⟩),
            ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩,
            ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩⟩
      | branchNext _ _ hreg =>
        have hreg20 : (u.ctl 0).reg 2 = 0 := hreg
        refine ⟨⟨?_,
          fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
          fun c hc2 => hendedOther c hc2, hreg0, hreg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hreg20, hmsg,
            hend, h3, h4, h5, True.intro⟩)))))))⟩, ?_⟩
        · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
        · show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = pTermD.length + 7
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
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
theorem term_act_add {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length + 7)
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
    · -- add at `14` to `15`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬(pTermD.length + 7 = pTermD.length) by omega,
        show ¬(pTermD.length + 7 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 7 = pTermD.length + 2) by omega, show ¬(pTermD.length + 7 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 7 = pTermD.length + 4) by omega, show ¬(pTermD.length + 7 = pTermD.length + 5) by omega,
        show ¬(pTermD.length + 7 = pTermD.length + 6) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc => (updAtOther _ _ hc).trans (hctlOther c hc),
        fun c hc => hendedOther c hc, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_,
          hmsg, hend, ?_, ?_, ?_, True.intro⟩))))))))⟩, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 3)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 5) % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 3)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 3)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 5) % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 3)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 3)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 5) % 2 ^ 64) 2 = 0
        rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 3)]
        exact hreg2
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 3)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 5) % 2 ^ 64) 3 ≤ 10
        rw [updAtSelf]
        show ((u.ctl 0).reg 3 + (u.ctl 0).reg 5) % 2 ^ 64 ≤ 10
        rw [h5, Nat.mod_eq_of_lt (show (u.ctl 0).reg 3 + 1 < 2 ^ 64 by omega)]
        omega
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 3)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 5) % 2 ^ 64) 4 = 10
        rw [updAtOther _ _ (by omega : (4 : Nat) ≠ 3)]
        exact h4
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 3)
              (((u.ctl 0).atJoin (elaborateText p_term)).reg 5) % 2 ^ 64) 5 = 1
        rw [updAtOther _ _ (by omega : (5 : Nat) ≠ 3)]
        exact h5
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        refine ⟨Or.inl rfl, hend, Or.inl ?_, ⟨fun _ => ?_, ?_⟩,
          ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩⟩
        · show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = (u.ctl 0).pc + 1
          rw [hpcA]
        · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3
              (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_term)).reg 3)
                (((u.ctl 0).atJoin (elaborateText p_term)).reg 5) % 2 ^ 64) 3 =
            (u.ctl 0).reg 3 + 1
          rw [updAtSelf]
          show ((u.ctl 0).reg 3 + (u.ctl 0).reg 5) % 2 ^ 64 = (u.ctl 0).reg 3 + 1
          rw [h5, Nat.mod_eq_of_lt (show (u.ctl 0).reg 3 + 1 < 2 ^ 64 by omega)]
        · intro hne
          exact absurd hpc hne
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)

end Gabbro.Core.Goal.M1
