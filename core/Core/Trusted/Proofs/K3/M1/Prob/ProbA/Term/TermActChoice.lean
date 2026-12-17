module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermClass
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermFuel
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsProb

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Progress at `p_term`: from every invariant, not ended state context `0`
  reaches a synchronising step (the ask, or the stop ending the context) by
  acting steps alone, within the fuel of `TermFuel`.
-/

/-- Context `0` has started in an invariant state of `p_term`. -/
theorem term_started0 {u : CSys} (hu : TermInv u) : u.ref.started 0 = true := by
  have h := hu.1.1 0
  rw [h]
  rfl

/-- The acting choice at an invariant, not ended state of `p_term` is a step
    of machine A and keeps the invariant. -/
theorem term_actChoice_step {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : TermInv u) (hend : u.ref.ended 0 = false) :
    CStep (elaborateText p_term) (Decl.ofText p_term) hw u (actChoice (elaborateText p_term) hw u 0).1
      (actChoice (elaborateText p_term) hw u 0).2 ∧ TermInv (actChoice (elaborateText p_term) hw u 0).2 := by
  have hu' : TermInv u := hu
  obtain ⟨hcore, -, -, -, -, hphase⟩ := hu
  have hfin : ¬ CodeFinal (Decl.ofText p_term) u :=
    not_codeFinal_core (term_started0 hu') hend (term_decl_outside 0)
  rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, hend12, -⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.ask 0) := by
      rw [hpc, term_instr_elab]
      rfl
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 0)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.const 3 0) := by
      rw [hpc, term_instr_elab]
      simp only [show ¬((8 : Nat) = 7) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 3 0)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.const 4 10) := by
      rw [hpc, term_instr_elab]
      simp only [show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 4 10)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.const 5 1) := by
      rw [hpc, term_instr_elab]
      simp only [show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega,
        show ¬((10 : Nat) = 9) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 5 1)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.take 1 0) := by
      rw [hpc, term_instr_elab]
      simp only [show ¬((11 : Nat) = 7) by omega, show ¬((11 : Nat) = 8) by omega,
        show ¬((11 : Nat) = 9) by omega, show ¬((11 : Nat) = 10) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 0)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
      rw [hpc, term_instr_elab]
      simp only [show ¬((12 : Nat) = 7) by omega, show ¬((12 : Nat) = 8) by omega,
        show ¬((12 : Nat) = 9) by omega, show ¬((12 : Nat) = 10) by omega,
        show ¬((12 : Nat) = 11) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 2 1)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.branch 2 17) := by
      rw [hpc, term_instr_elab]
      simp only [show ¬((13 : Nat) = 7) by omega, show ¬((13 : Nat) = 8) by omega,
        show ¬((13 : Nat) = 9) by omega, show ¬((13 : Nat) = 10) by omega,
        show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_branch hw u.ref 0 _ _ _ 2 17)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.arith .add 3 3 5) := by
      rw [hpc, term_instr_elab]
      simp only [show ¬((14 : Nat) = 7) by omega, show ¬((14 : Nat) = 8) by omega,
        show ¬((14 : Nat) = 9) by omega, show ¬((14 : Nat) = 10) by omega,
        show ¬((14 : Nat) = 11) by omega, show ¬((14 : Nat) = 12) by omega,
        show ¬((14 : Nat) = 13) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .add 3 3 5)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.arith .sub 6 4 3) := by
      rw [hpc, term_instr_elab]
      simp only [show ¬((15 : Nat) = 7) by omega, show ¬((15 : Nat) = 8) by omega,
        show ¬((15 : Nat) = 9) by omega, show ¬((15 : Nat) = 10) by omega,
        show ¬((15 : Nat) = 11) by omega, show ¬((15 : Nat) = 12) by omega,
        show ¬((15 : Nat) = 13) by omega, show ¬((15 : Nat) = 14) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .sub 6 4 3)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some (.branch 6 11) := by
      rw [hpc, term_instr_elab]
      simp only [show ¬((16 : Nat) = 7) by omega, show ¬((16 : Nat) = 8) by omega,
        show ¬((16 : Nat) = 9) by omega, show ¬((16 : Nat) = 10) by omega,
        show ¬((16 : Nat) = 11) by omega, show ¬((16 : Nat) = 12) by omega,
        show ¬((16 : Nat) = 13) by omega, show ¬((16 : Nat) = 14) by omega,
        show ¬((16 : Nat) = 15) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_branch hw u.ref 0 _ _ _ 6 11)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_term).instr (u.ctl 0).pc = some .stop := by
      rw [hpc, term_instr_elab]
      simp only [show ¬((17 : Nat) = 7) by omega, show ¬((17 : Nat) = 8) by omega,
        show ¬((17 : Nat) = 9) by omega, show ¬((17 : Nat) = 10) by omega,
        show ¬((17 : Nat) = 11) by omega, show ¬((17 : Nat) = 12) by omega,
        show ¬((17 : Nat) = 13) by omega, show ¬((17 : Nat) = 14) by omega,
        show ¬((17 : Nat) = 15) by omega, show ¬((17 : Nat) = 16) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (term_decl_outside 0) (term_started0 hu') hend hi
      (execOf_stop hw u.ref _ _ _)
    exact ⟨hs, (term_class hf hc hu' hs).1⟩
  · rw [hend12] at hend
    cases hend


end Gabbro.Core.Goal.M1
