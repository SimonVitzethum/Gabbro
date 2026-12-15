module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Guess.GuessClass

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-- The acting choice at an invariant, not ended state of `p_guess` is a step
    of machine A and keeps the invariant. -/
theorem guess_actChoice_step {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvGuess u) (hend : u.ref.ended 0 = false) :
    CStep (elaborateText p_guess) (Decl.ofText p_guess) hw u
        (actChoice (elaborateText p_guess) hw u 0).1
        (actChoice (elaborateText p_guess) hw u 0).2 ∧
      InvGuess (actChoice (elaborateText p_guess) hw u 0).2 := by
  have hu' : InvGuess u := hu
  obtain ⟨hcore, -, -, -, -, hphase⟩ := hu
  have hfin : ¬ CodeFinal (Decl.ofText p_guess) u :=
    not_codeFinal_core (guess_started0 hu') hend (guess_decl_outside 0)
  rcases hphase with ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, hendTrue, -⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.const 7 0) := by
      rw [hpc, guess_instr_elab]
      simp only [↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 7 0)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.const 8 1) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((5 : Nat) = 4) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 8 1)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.ask 7) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((6 : Nat) = 4) by omega, show ¬((6 : Nat) = 5) by omega,
        ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 7)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.take 1 7) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((7 : Nat) = 4) by omega, show ¬((7 : Nat) = 5) by omega,
        show ¬((7 : Nat) = 6) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 7)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((8 : Nat) = 4) by omega, show ¬((8 : Nat) = 5) by omega,
        show ¬((8 : Nat) = 6) by omega, show ¬((8 : Nat) = 7) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 2 1)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.ask 8) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((9 : Nat) = 4) by omega, show ¬((9 : Nat) = 5) by omega,
        show ¬((9 : Nat) = 6) by omega, show ¬((9 : Nat) = 7) by omega,
        show ¬((9 : Nat) = 8) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 8)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.take 1 8) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((10 : Nat) = 4) by omega, show ¬((10 : Nat) = 5) by omega,
        show ¬((10 : Nat) = 6) by omega, show ¬((10 : Nat) = 7) by omega,
        show ¬((10 : Nat) = 8) by omega, show ¬((10 : Nat) = 9) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 8)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.msgPayload 3 1) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((11 : Nat) = 4) by omega, show ¬((11 : Nat) = 5) by omega,
        show ¬((11 : Nat) = 6) by omega, show ¬((11 : Nat) = 7) by omega,
        show ¬((11 : Nat) = 8) by omega, show ¬((11 : Nat) = 9) by omega,
        show ¬((11 : Nat) = 10) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 3 1)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc =
        some (.arith .add 6 2 3) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((12 : Nat) = 4) by omega, show ¬((12 : Nat) = 5) by omega,
        show ¬((12 : Nat) = 6) by omega, show ¬((12 : Nat) = 7) by omega,
        show ¬((12 : Nat) = 8) by omega, show ¬((12 : Nat) = 9) by omega,
        show ¬((12 : Nat) = 10) by omega, show ¬((12 : Nat) = 11) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .add 6 2 3)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc =
        some (.arith .land 6 6 8) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((13 : Nat) = 4) by omega, show ¬((13 : Nat) = 5) by omega,
        show ¬((13 : Nat) = 6) by omega, show ¬((13 : Nat) = 7) by omega,
        show ¬((13 : Nat) = 8) by omega, show ¬((13 : Nat) = 9) by omega,
        show ¬((13 : Nat) = 10) by omega, show ¬((13 : Nat) = 11) by omega,
        show ¬((13 : Nat) = 12) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .land 6 6 8)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.const 0 0) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((14 : Nat) = 4) by omega, show ¬((14 : Nat) = 5) by omega,
        show ¬((14 : Nat) = 6) by omega, show ¬((14 : Nat) = 7) by omega,
        show ¬((14 : Nat) = 8) by omega, show ¬((14 : Nat) = 9) by omega,
        show ¬((14 : Nat) = 10) by omega, show ¬((14 : Nat) = 11) by omega,
        show ¬((14 : Nat) = 12) by omega, show ¬((14 : Nat) = 13) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 0 0)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.const 1 0) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((15 : Nat) = 4) by omega, show ¬((15 : Nat) = 5) by omega,
        show ¬((15 : Nat) = 6) by omega, show ¬((15 : Nat) = 7) by omega,
        show ¬((15 : Nat) = 8) by omega, show ¬((15 : Nat) = 9) by omega,
        show ¬((15 : Nat) = 10) by omega, show ¬((15 : Nat) = 11) by omega,
        show ¬((15 : Nat) = 12) by omega, show ¬((15 : Nat) = 13) by omega,
        show ¬((15 : Nat) = 14) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 1 0)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.const 2 0) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((16 : Nat) = 4) by omega, show ¬((16 : Nat) = 5) by omega,
        show ¬((16 : Nat) = 6) by omega, show ¬((16 : Nat) = 7) by omega,
        show ¬((16 : Nat) = 8) by omega, show ¬((16 : Nat) = 9) by omega,
        show ¬((16 : Nat) = 10) by omega, show ¬((16 : Nat) = 11) by omega,
        show ¬((16 : Nat) = 12) by omega, show ¬((16 : Nat) = 13) by omega,
        show ¬((16 : Nat) = 14) by omega, show ¬((16 : Nat) = 15) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 2 0)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.const 3 0) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((17 : Nat) = 4) by omega, show ¬((17 : Nat) = 5) by omega,
        show ¬((17 : Nat) = 6) by omega, show ¬((17 : Nat) = 7) by omega,
        show ¬((17 : Nat) = 8) by omega, show ¬((17 : Nat) = 9) by omega,
        show ¬((17 : Nat) = 10) by omega, show ¬((17 : Nat) = 11) by omega,
        show ¬((17 : Nat) = 12) by omega, show ¬((17 : Nat) = 13) by omega,
        show ¬((17 : Nat) = 14) by omega, show ¬((17 : Nat) = 15) by omega,
        show ¬((17 : Nat) = 16) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 3 0)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.const 7 0) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((18 : Nat) = 4) by omega, show ¬((18 : Nat) = 5) by omega,
        show ¬((18 : Nat) = 6) by omega, show ¬((18 : Nat) = 7) by omega,
        show ¬((18 : Nat) = 8) by omega, show ¬((18 : Nat) = 9) by omega,
        show ¬((18 : Nat) = 10) by omega, show ¬((18 : Nat) = 11) by omega,
        show ¬((18 : Nat) = 12) by omega, show ¬((18 : Nat) = 13) by omega,
        show ¬((18 : Nat) = 14) by omega, show ¬((18 : Nat) = 15) by omega,
        show ¬((18 : Nat) = 16) by omega, show ¬((18 : Nat) = 17) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 7 0)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.const 8 0) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((19 : Nat) = 4) by omega, show ¬((19 : Nat) = 5) by omega,
        show ¬((19 : Nat) = 6) by omega, show ¬((19 : Nat) = 7) by omega,
        show ¬((19 : Nat) = 8) by omega, show ¬((19 : Nat) = 9) by omega,
        show ¬((19 : Nat) = 10) by omega, show ¬((19 : Nat) = 11) by omega,
        show ¬((19 : Nat) = 12) by omega, show ¬((19 : Nat) = 13) by omega,
        show ¬((19 : Nat) = 14) by omega, show ¬((19 : Nat) = 15) by omega,
        show ¬((19 : Nat) = 16) by omega, show ¬((19 : Nat) = 17) by omega,
        show ¬((19 : Nat) = 18) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 8 0)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc =
        some (.send 0 6 0 0 false none) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((20 : Nat) = 4) by omega, show ¬((20 : Nat) = 5) by omega,
        show ¬((20 : Nat) = 6) by omega, show ¬((20 : Nat) = 7) by omega,
        show ¬((20 : Nat) = 8) by omega, show ¬((20 : Nat) = 9) by omega,
        show ¬((20 : Nat) = 10) by omega, show ¬((20 : Nat) = 11) by omega,
        show ¬((20 : Nat) = 12) by omega, show ¬((20 : Nat) = 13) by omega,
        show ¬((20 : Nat) = 14) by omega, show ¬((20 : Nat) = 15) by omega,
        show ¬((20 : Nat) = 16) by omega, show ¬((20 : Nat) = 17) by omega,
        show ¬((20 : Nat) = 18) by omega, show ¬((20 : Nat) = 19) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_send hw u.ref 0 _ _ _ 0 6 0 0 false none)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some .stop := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((21 : Nat) = 4) by omega, show ¬((21 : Nat) = 5) by omega,
        show ¬((21 : Nat) = 6) by omega, show ¬((21 : Nat) = 7) by omega,
        show ¬((21 : Nat) = 8) by omega, show ¬((21 : Nat) = 9) by omega,
        show ¬((21 : Nat) = 10) by omega, show ¬((21 : Nat) = 11) by omega,
        show ¬((21 : Nat) = 12) by omega, show ¬((21 : Nat) = 13) by omega,
        show ¬((21 : Nat) = 14) by omega, show ¬((21 : Nat) = 15) by omega,
        show ¬((21 : Nat) = 16) by omega, show ¬((21 : Nat) = 17) by omega,
        show ¬((21 : Nat) = 18) by omega, show ¬((21 : Nat) = 19) by omega,
        show ¬((21 : Nat) = 20) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_stop hw u.ref _ _ _)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · rw [hendTrue] at hend
    cases hend

end Gabbro.Core.Goal.M1
