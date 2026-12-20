module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.TermInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

theorem term_act_ask {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length)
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
    · -- ask at `3` to `4`
      rw [hpc, term_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc => (updAtOther _ _ hc).trans (hctlOther c hc),
        fun c hc => hendedOther c hc, hreg0, hreg1,
        Or.inr (Or.inl ⟨?_, hreg2, hmsg, hend, h3, h4, h5, h6⟩)⟩, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        refine ⟨Or.inr (Or.inl ⟨(u.ctl 0).reg 0, rfl⟩), hend, Or.inl ?_,
          ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
            fun _ => rfl⟩,
          ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩⟩
        show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = (u.ctl 0).pc + 1
        rw [hpcA]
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
    · exact absurd (hpcN.symm.trans hpc) (by omega)
theorem term_act_const3 {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length + 1)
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
    · -- const `3` at `8` to `9`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬(pTermD.length + 1 = pTermD.length) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc => (updAtOther _ _ hc).trans (hctlOther c hc),
        fun c hc => hendedOther c hc, ?_, ?_,
        Or.inr (Or.inr (Or.inl ⟨?_, ?_, hmsg, hend, ?_, ?_, ?_, ?_⟩))⟩, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 3)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 3)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3 (0 % 2 ^ 64) 2 = 0
        rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 3)]
        exact hreg2
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3 (0 % 2 ^ 64) 3 = 0
        rw [updAtSelf]
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3 (0 % 2 ^ 64) 4 = 0
        rw [updAtOther _ _ (by omega : (4 : Nat) ≠ 3)]
        exact h4
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3 (0 % 2 ^ 64) 5 = 0
        rw [updAtOther _ _ (by omega : (5 : Nat) ≠ 3)]
        exact h5
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3 (0 % 2 ^ 64) 6 = 0
        rw [updAtOther _ _ (by omega : (6 : Nat) ≠ 3)]
        exact h6
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        refine ⟨Or.inl rfl, hend, Or.inl ?_,
          ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
            fun _ => by
              show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 3 (0 % 2 ^ 64) 3 =
                (u.ctl 0).reg 3
              rw [updAtSelf]
              exact h3.symm⟩,
          ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩⟩
        show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = (u.ctl 0).pc + 1
        rw [hpcA]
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
theorem term_act_const4 {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length + 2)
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
    · -- const `4` at `9` to `10`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬(pTermD.length + 2 = pTermD.length) by omega,
        show ¬(pTermD.length + 2 = pTermD.length + 1) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc => (updAtOther _ _ hc).trans (hctlOther c hc),
        fun c hc => hendedOther c hc, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, hmsg, hend, ?_, ?_, ?_, ?_⟩)))⟩, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 4 (10 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 4)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 4 (10 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 4)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 4 (10 % 2 ^ 64) 2 = 0
        rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 4)]
        exact hreg2
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 4 (10 % 2 ^ 64) 3 = 0
        rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 4)]
        exact h3
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 4 (10 % 2 ^ 64) 4 = 10
        rw [updAtSelf]
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 4 (10 % 2 ^ 64) 5 = 0
        rw [updAtOther _ _ (by omega : (5 : Nat) ≠ 4)]
        exact h5
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 4 (10 % 2 ^ 64) 6 = 0
        rw [updAtOther _ _ (by omega : (6 : Nat) ≠ 4)]
        exact h6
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
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
theorem term_act_const5 {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length + 3)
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
    · -- const `5` at `10` to `11`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬(pTermD.length + 3 = pTermD.length) by omega,
        show ¬(pTermD.length + 3 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 3 = pTermD.length + 2) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc => (updAtOther _ _ hc).trans (hctlOther c hc),
        fun c hc => hendedOther c hc, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, hend, ?_, ?_, ?_,
          True.intro⟩))))⟩, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 5 (1 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 5)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 5 (1 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 5)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 5 (1 % 2 ^ 64) 2 = 0
        rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 5)]
        exact hreg2
      · exact Or.inl hmsg
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 5 (1 % 2 ^ 64) 3 ≤ 9
        rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 5)]
        show (u.ctl 0).reg 3 ≤ 9
        omega
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 5 (1 % 2 ^ 64) 4 = 10
        rw [updAtOther _ _ (by omega : (4 : Nat) ≠ 5)]
        exact h4
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).reg 5 (1 % 2 ^ 64) 5 = 1
        rw [updAtSelf]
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
    · exact absurd (hpcN.symm.trans hpc) (by omega)
    · exact absurd (hpcN.symm.trans hpc) (by omega)
theorem term_act_take {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : TermInv u) (hpcN : (u.ctl 0).pc = pTermD.length + 4)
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
    · -- take at `11` to `12`
      rw [hpc, term_instr_elab] at hinstr
      simp only [show ¬(pTermD.length + 4 = pTermD.length) by omega,
        show ¬(pTermD.length + 4 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 4 = pTermD.length + 2) by omega,
        show ¬(pTermD.length + 4 = pTermD.length + 3) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg0A : ((u.ctl 0).atJoin (elaborateText p_term)).reg 0 = 0 := hreg0
      refine ⟨⟨?_,
        fun c hc => (updAtOther _ _ hc).trans (hctlOther c hc),
        fun c hc => hendedOther c hc, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hreg2, ?_, hend, h3, h4, h5,
          True.intro⟩)))))⟩, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_term)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_term)).reg 0)) 1 = none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_term)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_term)).reg 0)) 1 = some m ∧
            (0, m) ∈ u.ref.received ∧ m.qid = 0
        rw [updAtSelf, hreg0A]
        cases hnew : newestReceived u.ref 0 0 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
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
    · exact absurd (hpcN.symm.trans hpc) (by omega)

end Gabbro.Core.Goal.M1
