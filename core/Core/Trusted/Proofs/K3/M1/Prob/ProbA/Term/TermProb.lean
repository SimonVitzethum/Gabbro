module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermActChoice
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermFuel
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsProb

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Progress at p_term: from every invariant, not ended state context 0
  reaches a synchronising step (the ask, or the stop ending the context) by
  acting steps alone, within the fuel of TermFuel.
-/

/-- From an invariant, not ended state of `p_term`, context `0` reaches a
    synchronising step by acting steps alone. -/
theorem term_progressEnabled {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    ∀ (k : Nat) (u : CSys), TermInv u → u.ref.ended 0 = false → termFuel u ≤ k →
      ProgressEnabled (elaborateText p_term) (Decl.ofText p_term) hw u 0 := by
  intro k
  induction k with
  | zero =>
    intro u hu hend hfuel
    have hu' : TermInv u := hu
    obtain ⟨hcore, -, -, -, -, hphase⟩ := hu
    rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, h3le, -, -, -⟩ | ⟨hpc, -, -, -, h3le, -, -, -⟩ |
      ⟨hpc, -, -, -, h3le, -, -, -⟩ | ⟨hpc, -, -, -, h3le, -, -, -⟩ |
      ⟨hpc, -, -, -, h3le, -, -, -⟩ | ⟨hpc, -, -, -, h3le, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend12, -⟩
    · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.ask 0) := by
        rw [hpc, term_instr_elab]
        rfl
      obtain ⟨hstep, -⟩ := term_actChoice_step hf hc hu' hend
      obtain ⟨vv, d, cell, w, rd, hev⟩ := actChoice_ask_event hi
      rw [hev] at hstep
      refine ⟨[], _, _, vv, d, cell, w, rd, _, ReachesBy.refl _, ?_, hstep, rfl,
        True.intro⟩
      intro e he
      cases he
    · simp only [termFuel_pc4 hpc] at hfuel
      omega
    · simp only [termFuel_pc5 hpc] at hfuel
      omega
    · simp only [termFuel_pc6 hpc] at hfuel
      omega
    · have h6 : 6 * ((u.ctl 0).reg 3) ≤ 54 := Nat.mul_le_mul le_rfl h3le
      have hpos : 0 < 60 - 6 * ((u.ctl 0).reg 3) := by
        calc 0 < 6 := by omega
          _ ≤ 6 + (54 - 6 * ((u.ctl 0).reg 3)) := Nat.le_add_right _ _
          _ = 60 - 6 * ((u.ctl 0).reg 3) := (Nat.add_sub_assoc h6 6).symm
      simp only [termFuel_pc7 hpc] at hfuel
      exact absurd hfuel (not_le_of_gt hpos)
    · have h6 : 6 * ((u.ctl 0).reg 3) ≤ 54 := Nat.mul_le_mul le_rfl h3le
      have hpos : 0 < 59 - 6 * ((u.ctl 0).reg 3) := by
        calc 0 < 5 := by omega
          _ ≤ 5 + (54 - 6 * ((u.ctl 0).reg 3)) := Nat.le_add_right _ _
          _ = 59 - 6 * ((u.ctl 0).reg 3) := (Nat.add_sub_assoc h6 5).symm
      simp only [termFuel_pc8 hpc] at hfuel
      exact absurd hfuel (not_le_of_gt hpos)
    · have h6 : 6 * ((u.ctl 0).reg 3) ≤ 54 := Nat.mul_le_mul le_rfl h3le
      have hpos : 0 < 58 - 6 * ((u.ctl 0).reg 3) := by
        calc 0 < 4 := by omega
          _ ≤ 4 + (54 - 6 * ((u.ctl 0).reg 3)) := Nat.le_add_right _ _
          _ = 58 - 6 * ((u.ctl 0).reg 3) := (Nat.add_sub_assoc h6 4).symm
      simp only [termFuel_pc9 hpc] at hfuel
      exact absurd hfuel (not_le_of_gt hpos)
    · have h6 : 6 * ((u.ctl 0).reg 3) ≤ 54 := Nat.mul_le_mul le_rfl h3le
      have hpos : 0 < 57 - 6 * ((u.ctl 0).reg 3) := by
        calc 0 < 3 := by omega
          _ ≤ 3 + (54 - 6 * ((u.ctl 0).reg 3)) := Nat.le_add_right _ _
          _ = 57 - 6 * ((u.ctl 0).reg 3) := (Nat.add_sub_assoc h6 3).symm
      simp only [termFuel_pc10 hpc] at hfuel
      exact absurd hfuel (not_le_of_gt hpos)
    · have hpos : 0 < 2 + 6 * (10 - ((u.ctl 0).reg 3)) :=
        lt_of_lt_of_le (by omega) (Nat.le_add_right _ _)
      simp only [termFuel_pc11 hpc] at hfuel
      exact absurd hfuel (not_le_of_gt hpos)
    · have hpos : 0 < 1 + 6 * (10 - ((u.ctl 0).reg 3)) :=
        lt_of_lt_of_le (by omega) (Nat.le_add_right _ _)
      simp only [termFuel_pc12 hpc] at hfuel
      exact absurd hfuel (not_le_of_gt hpos)
    · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some .stop := by
        rw [hpc, term_instr_elab]
        simp only [show ¬(pTermD.length + 10 = pTermD.length) by omega,
          show ¬(pTermD.length + 10 = pTermD.length + 1) by omega,
          show ¬(pTermD.length + 10 = pTermD.length + 2) by omega,
          show ¬(pTermD.length + 10 = pTermD.length + 3) by omega,
          show ¬(pTermD.length + 10 = pTermD.length + 4) by omega,
          show ¬(pTermD.length + 10 = pTermD.length + 5) by omega,
          show ¬(pTermD.length + 10 = pTermD.length + 6) by omega,
          show ¬(pTermD.length + 10 = pTermD.length + 7) by omega,
          show ¬(pTermD.length + 10 = pTermD.length + 8) by omega,
          show ¬(pTermD.length + 10 = pTermD.length + 9) by omega, ↓reduceIte]
      obtain ⟨hstep, -⟩ := term_actChoice_step hf hc hu' hend
      obtain ⟨vv, d, cell, w, rd, hev⟩ := actChoice_stop_event hi
      rw [hev] at hstep
      refine ⟨[], _, _, vv, d, cell, w, rd, _, ReachesBy.refl _, ?_, hstep, rfl,
        True.intro⟩
      intro e he
      cases he
    · rw [hend12] at hend
      cases hend
  | succ k ih =>
    intro u hu hend hfuel
    have hu' : TermInv u := hu
    obtain ⟨hcore, -, -, -, -, hphase⟩ := hu
    by_cases hle : termFuel u ≤ k
    · exact ih u hu' hend hle
    have hfuelpos : 0 < termFuel u := by omega
    obtain ⟨hstep, hinv⟩ := term_actChoice_step hf hc hu' hend
    set u1 := (actChoice (elaborateText p_term) hw u 0).2 with hu1def
    have hend1 : u1.ref.ended 0 = false := by
      rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, hend12, -⟩
      · exact absurd hfuelpos (by simp only [termFuel_pc3 hpc]; omega)
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.const 3 0) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 1 = pTermD.length) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.const 4 10) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 2 = pTermD.length) by omega,
            show ¬(pTermD.length + 2 = pTermD.length + 1) by omega,
            ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.const 5 1) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 3 = pTermD.length) by omega,
            show ¬(pTermD.length + 3 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 3 = pTermD.length + 2) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.take 1 0) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 4 = pTermD.length) by omega,
            show ¬(pTermD.length + 4 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 4 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 4 = pTermD.length + 3) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 5 = pTermD.length) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 4) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.branch 2 (pTermD.length + 10)) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 6 = pTermD.length) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 5) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.arith .add 3 3 5) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 7 = pTermD.length) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 5) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 6) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.arith .sub 6 4 3) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 8 = pTermD.length) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 5) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 6) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 7) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.branch 6 (pTermD.length + 4)) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 9 = pTermD.length) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 5) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 6) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 7) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 8) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · exact absurd hfuelpos (by simp only [termFuel_pc13 hpc]; omega)
      · rw [hend12] at hend
        cases hend
    have hfuel1 : termFuel u1 < termFuel u := by
      rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, h3z, -, -, -⟩ | ⟨hpc, -, -, -, h3le, -, -, -⟩ |
        ⟨hpc, -, -, -, h3le, -, -, -⟩ | ⟨hpc, -, -, -, h3le, -, -, -⟩ |
        ⟨hpc, -, -, -, h3le, -, -, -⟩ | ⟨hpc, -, -, -, h3le, -, -, -⟩ |
        ⟨hpc, -, -, -, h3le, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend12, -⟩
      · simp only [termFuel_pc3 hpc] at hfuelpos
        omega
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.const 3 0) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 1 = pTermD.length) by omega, ↓reduceIte]
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
        have hpc1 : (u1.ctl 0).pc = pTermD.length + 2 := by
          rw [hu1def, actChoice_succ_pc hi]
          show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = pTermD.length + 2
          rw [hpcA, hpc]
        simp only [termFuel_pc5 hpc1, termFuel_pc4 hpc]
        omega
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.const 4 10) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 2 = pTermD.length) by omega,
            show ¬(pTermD.length + 2 = pTermD.length + 1) by omega,
            ↓reduceIte]
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
        have hpc1 : (u1.ctl 0).pc = pTermD.length + 3 := by
          rw [hu1def, actChoice_succ_pc hi]
          show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = pTermD.length + 3
          rw [hpcA, hpc]
        simp only [termFuel_pc6 hpc1, termFuel_pc5 hpc]
        omega
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.const 5 1) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 3 = pTermD.length) by omega,
            show ¬(pTermD.length + 3 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 3 = pTermD.length + 2) by omega, ↓reduceIte]
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
        have hpc1 : (u1.ctl 0).pc = pTermD.length + 4 := by
          rw [hu1def, actChoice_succ_pc hi]
          show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = pTermD.length + 4
          rw [hpcA, hpc]
        have hreg3 : (u1.ctl 0).reg 3 = (u.ctl 0).reg 3 := by
          have hclass := term_class hf hc hu' hstep
          obtain ⟨r', vv', d', cell', w', rd', hev⟩ := actChoice_event_some hi
          exact (hclass.2.1 r' vv' d' cell' w' rd' hev).2.2.2.1.2 (by omega)
        rw [termFuel_pc7 hpc1, termFuel_pc6 hpc, hreg3, h3z]
        omega
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.take 1 0) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 4 = pTermD.length) by omega,
            show ¬(pTermD.length + 4 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 4 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 4 = pTermD.length + 3) by omega, ↓reduceIte]
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
        have hpc1 : (u1.ctl 0).pc = pTermD.length + 5 := by
          rw [hu1def, actChoice_succ_pc hi]
          show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = pTermD.length + 5
          rw [hpcA, hpc]
        have hreg3 : (u1.ctl 0).reg 3 = (u.ctl 0).reg 3 := by
          have hclass := term_class hf hc hu' hstep
          obtain ⟨r', vv', d', cell', w', rd', hev⟩ := actChoice_event_some hi
          exact (hclass.2.1 r' vv' d' cell' w' rd' hev).2.2.2.1.2 (by omega)
        have h6 : 6 * ((u.ctl 0).reg 3) ≤ 59 :=
          le_trans (Nat.mul_le_mul le_rfl h3le) (by omega)
        have heq : 60 - 6 * ((u.ctl 0).reg 3) = (59 - 6 * ((u.ctl 0).reg 3)) + 1 := by
          rw [Nat.add_comm (59 - 6 * ((u.ctl 0).reg 3)) 1, ← Nat.add_sub_assoc h6 1]
        rw [termFuel_pc8 hpc1, termFuel_pc7 hpc, hreg3, heq]
        exact Nat.lt_succ_self _
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 5 = pTermD.length) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 4) by omega, ↓reduceIte]
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
        have hpc1 : (u1.ctl 0).pc = pTermD.length + 6 := by
          rw [hu1def, actChoice_succ_pc hi]
          show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = pTermD.length + 6
          rw [hpcA, hpc]
        have hreg3 : (u1.ctl 0).reg 3 = (u.ctl 0).reg 3 := by
          have hclass := term_class hf hc hu' hstep
          obtain ⟨r', vv', d', cell', w', rd', hev⟩ := actChoice_event_some hi
          exact (hclass.2.1 r' vv' d' cell' w' rd' hev).2.2.2.1.2 (by omega)
        have h6 : 6 * ((u.ctl 0).reg 3) ≤ 58 :=
          le_trans (Nat.mul_le_mul le_rfl h3le) (by omega)
        have heq : 59 - 6 * ((u.ctl 0).reg 3) = (58 - 6 * ((u.ctl 0).reg 3)) + 1 := by
          rw [Nat.add_comm (58 - 6 * ((u.ctl 0).reg 3)) 1, ← Nat.add_sub_assoc h6 1]
        rw [termFuel_pc9 hpc1, termFuel_pc8 hpc, hreg3, heq]
        exact Nat.lt_succ_self _
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.branch 2 (pTermD.length + 10)) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 6 = pTermD.length) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 5) by omega, ↓reduceIte]
        have hregA : ((u.ctl 0).atJoin (elaborateText p_term)).reg 2 = (u.ctl 0).reg 2 := rfl
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
        have hreg3 : (u1.ctl 0).reg 3 = (u.ctl 0).reg 3 := by
          have hclass := term_class hf hc hu' hstep
          obtain ⟨r', vv', d', cell', w', rd', hev⟩ := actChoice_event_some hi
          exact (hclass.2.1 r' vv' d' cell' w' rd' hev).2.2.2.1.2 (by omega)
        by_cases h0 : (u.ctl 0).reg 2 = 0
        · have hpc1 : (u1.ctl 0).pc = pTermD.length + 7 := by
            rw [hu1def, actChoice_succ_pc hi]
            simp only [execCtlOf, hregA, h0, ↓reduceIte, Ctl.branched, hpcA, hpc]
          have h6 : 6 * ((u.ctl 0).reg 3) ≤ 57 :=
            le_trans (Nat.mul_le_mul le_rfl h3le) (by omega)
          have heq : 58 - 6 * ((u.ctl 0).reg 3) = (57 - 6 * ((u.ctl 0).reg 3)) + 1 := by
            rw [Nat.add_comm (57 - 6 * ((u.ctl 0).reg 3)) 1, ← Nat.add_sub_assoc h6 1]
          rw [termFuel_pc10 hpc1, termFuel_pc9 hpc, hreg3, heq]
          exact Nat.lt_succ_self _
        · have hpc1 : (u1.ctl 0).pc = pTermD.length + 10 := by
            rw [hu1def, actChoice_succ_pc hi]
            simp only [execCtlOf, hregA, h0, ↓reduceIte, Ctl.branched, hpcA, hpc]
          have h6 : 6 * ((u.ctl 0).reg 3) ≤ 54 := Nat.mul_le_mul le_rfl h3le
          rw [termFuel_pc13 hpc1, termFuel_pc9 hpc]
          calc 0 < 4 := by omega
            _ ≤ 4 + (54 - 6 * ((u.ctl 0).reg 3)) := Nat.le_add_right _ _
            _ = 58 - 6 * ((u.ctl 0).reg 3) := (Nat.add_sub_assoc h6 4).symm
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc =
            some (.arith .add 3 3 5) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 7 = pTermD.length) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 5) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 6) by omega, ↓reduceIte]
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
        have hpc1 : (u1.ctl 0).pc = pTermD.length + 8 := by
          rw [hu1def, actChoice_succ_pc hi]
          show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = pTermD.length + 8
          rw [hpcA, hpc]
        have hvreg3 : (u1.ctl 0).reg 3 = (u.ctl 0).reg 3 + 1 := by
          have hclass := term_class hf hc hu' hstep
          obtain ⟨r', vv', d', cell', w', rd', hev⟩ := actChoice_event_some hi
          exact (hclass.2.1 r' vv' d' cell' w' rd' hev).2.2.2.1.1 hpc
        have h6 : 6 * ((u.ctl 0).reg 3) ≤ 54 := Nat.mul_le_mul le_rfl h3le
        rw [termFuel_pc11 hpc1, termFuel_pc10 hpc, hvreg3]
        calc 2 + 6 * (10 - (((u.ctl 0).reg 3) + 1))
            = 56 - 6 * ((u.ctl 0).reg 3) := by
              rw [show (10 : Nat) - (((u.ctl 0).reg 3) + 1) =
                9 - ((u.ctl 0).reg 3) from by
                rw [show (10 : Nat) = Nat.succ 9 from rfl,
                  show ((u.ctl 0).reg 3) + 1 = Nat.succ (((u.ctl 0).reg 3)) from rfl,
                  Nat.succ_sub_succ_eq_sub],
                Nat.mul_sub_left_distrib]
              exact (Nat.add_sub_assoc h6 2).symm
          _ < 57 - 6 * ((u.ctl 0).reg 3) := by
              rw [show 57 - 6 * ((u.ctl 0).reg 3) =
                (56 - 6 * ((u.ctl 0).reg 3)) + 1 from by
                rw [Nat.add_comm (56 - 6 * ((u.ctl 0).reg 3)) 1,
                  ← Nat.add_sub_assoc (le_trans h6 (by omega)) 1]]
              exact Nat.lt_succ_self _
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc =
            some (.arith .sub 6 4 3) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 8 = pTermD.length) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 5) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 6) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 7) by omega, ↓reduceIte]
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
        have hpc1 : (u1.ctl 0).pc = pTermD.length + 9 := by
          rw [hu1def, actChoice_succ_pc hi]
          show ((u.ctl 0).atJoin (elaborateText p_term)).pc + 1 = pTermD.length + 9
          rw [hpcA, hpc]
        have hreg3 : (u1.ctl 0).reg 3 = (u.ctl 0).reg 3 := by
          have hclass := term_class hf hc hu' hstep
          obtain ⟨r', vv', d', cell', w', rd', hev⟩ := actChoice_event_some hi
          exact (hclass.2.1 r' vv' d' cell' w' rd' hev).2.2.2.1.2 (by omega)
        rw [termFuel_pc12 hpc1, termFuel_pc11 hpc, hreg3]
        exact Nat.add_lt_add_right (by omega) _
      · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.branch 6 (pTermD.length + 4)) := by
          rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 9 = pTermD.length) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 5) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 6) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 7) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 8) by omega, ↓reduceIte]
        have hregA : ((u.ctl 0).atJoin (elaborateText p_term)).reg 6 = (u.ctl 0).reg 6 := rfl
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_term)).pc = (u.ctl 0).pc := rfl
        have hreg3 : (u1.ctl 0).reg 3 = (u.ctl 0).reg 3 := by
          have hclass := term_class hf hc hu' hstep
          obtain ⟨r', vv', d', cell', w', rd', hev⟩ := actChoice_event_some hi
          exact (hclass.2.1 r' vv' d' cell' w' rd' hev).2.2.2.1.2 (by omega)
        by_cases h0 : (u.ctl 0).reg 6 = 0
        · have hpc1 : (u1.ctl 0).pc = pTermD.length + 10 := by
            rw [hu1def, actChoice_succ_pc hi]
            simp only [execCtlOf, hregA, h0, ↓reduceIte, Ctl.branched, hpcA, hpc]
          rw [termFuel_pc13 hpc1, termFuel_pc12 hpc]
          exact lt_of_lt_of_le (by omega) (Nat.le_add_right _ _)
        · have hpc1 : (u1.ctl 0).pc = pTermD.length + 4 := by
            rw [hu1def, actChoice_succ_pc hi]
            simp only [execCtlOf, hregA, h0, ↓reduceIte, Ctl.branched, hpcA, hpc]
          have heq : 1 + 6 * (10 - ((u.ctl 0).reg 3)) =
              (60 - 6 * ((u.ctl 0).reg 3)) + 1 := by
            rw [show 6 * (10 - ((u.ctl 0).reg 3)) = 60 - 6 * ((u.ctl 0).reg 3) from
                Nat.mul_sub_left_distrib 6 10 _]
            exact Nat.add_comm _ _
          rw [termFuel_pc7 hpc1, termFuel_pc12 hpc, hreg3, heq]
          exact Nat.lt_succ_self _
      · simp only [termFuel_pc13 hpc] at hfuelpos
        omega
      · rw [hend12] at hend
        cases hend
    obtain ⟨es, u', st, vv, d, cell, w, rd, t, hreach, hcond, hfinal, hsync, hfresh⟩ :=
      ih u1 hinv hend1 (by omega)
    refine ⟨(actChoice (elaborateText p_term) hw u 0).1 :: es, u', st, vv, d, cell, w, rd, t,
      ReachesBy.cons _ hstep hreach, ?_, hfinal, hsync, hfresh⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · have hi : (elaborateText p_term).instr (u.ctl 0).pc ≠ none := by
        obtain ⟨-, -, -, -, -, hphase2⟩ := hu'
        rcases hphase2 with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, hend12, -⟩
        · rw [hpc, term_instr_elab]
          simp only [↓reduceIte, Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 1 = pTermD.length) by omega, ↓reduceIte, Option.some_ne_none,
            not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 2 = pTermD.length) by omega,
            show ¬(pTermD.length + 2 = pTermD.length + 1) by omega,
            ↓reduceIte, Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 3 = pTermD.length) by omega,
            show ¬(pTermD.length + 3 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 3 = pTermD.length + 2) by omega, ↓reduceIte, Option.some_ne_none,
            not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 4 = pTermD.length) by omega,
            show ¬(pTermD.length + 4 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 4 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 4 = pTermD.length + 3) by omega, ↓reduceIte,
            Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 5 = pTermD.length) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 5 = pTermD.length + 4) by omega, ↓reduceIte, Option.some_ne_none,
            not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 6 = pTermD.length) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 6 = pTermD.length + 5) by omega, ↓reduceIte,
            Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 7 = pTermD.length) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 5) by omega,
            show ¬(pTermD.length + 7 = pTermD.length + 6) by omega, ↓reduceIte, Option.some_ne_none,
            not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 8 = pTermD.length) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 5) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 6) by omega,
            show ¬(pTermD.length + 8 = pTermD.length + 7) by omega, ↓reduceIte,
            Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, term_instr_elab]
          simp only [show ¬(pTermD.length + 9 = pTermD.length) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 1) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 2) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 3) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 4) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 5) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 6) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 7) by omega,
            show ¬(pTermD.length + 9 = pTermD.length + 8) by omega, ↓reduceIte, Option.some_ne_none,
            not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, term_instr_elab]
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
            Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hend12] at hend
          cases hend
      obtain ⟨i, hi2⟩ := Option.ne_none_iff_exists'.mp hi
      exact actChoice_event_ne hi2 _ rfl
    · exact hcond e he

end Gabbro.Core.Goal.M1
