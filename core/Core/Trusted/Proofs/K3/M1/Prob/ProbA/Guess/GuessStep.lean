module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Guess.GuessClass

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The acting choice at `p_guess`: at an invariant, not ended state it is a
  step of machine A and keeps the invariant.
-/

/-- The acting choice at an invariant, not ended state of `p_guess` is a
    step of machine A and keeps the invariant. -/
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
  rcases hphase with ⟨hpc, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, hendT, -⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.ask 0) := by
      rw [hpc, guess_instr_elab]
      rfl
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 0)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.take 1 0) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((4 : Nat) = 3) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 0)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((5 : Nat) = 3) by omega, show ¬((5 : Nat) = 4) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 2 1)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.ask 1) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((6 : Nat) = 3) by omega, show ¬((6 : Nat) = 4) by omega,
        show ¬((6 : Nat) = 5) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 1)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.take 1 1) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((7 : Nat) = 3) by omega, show ¬((7 : Nat) = 4) by omega,
        show ¬((7 : Nat) = 5) by omega, show ¬((7 : Nat) = 6) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 1)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.msgPayload 3 1) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((8 : Nat) = 3) by omega, show ¬((8 : Nat) = 4) by omega,
        show ¬((8 : Nat) = 5) by omega, show ¬((8 : Nat) = 6) by omega,
        show ¬((8 : Nat) = 7) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 3 1)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.const 7 2) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((9 : Nat) = 3) by omega, show ¬((9 : Nat) = 4) by omega,
        show ¬((9 : Nat) = 5) by omega, show ¬((9 : Nat) = 6) by omega,
        show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 7 2)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.arith .add 6 2 3) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((10 : Nat) = 3) by omega, show ¬((10 : Nat) = 4) by omega,
        show ¬((10 : Nat) = 5) by omega, show ¬((10 : Nat) = 6) by omega,
        show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega,
        show ¬((10 : Nat) = 9) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .add 6 2 3)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some (.arith .mod 6 6 7) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((11 : Nat) = 3) by omega, show ¬((11 : Nat) = 4) by omega,
        show ¬((11 : Nat) = 5) by omega, show ¬((11 : Nat) = 6) by omega,
        show ¬((11 : Nat) = 7) by omega, show ¬((11 : Nat) = 8) by omega,
        show ¬((11 : Nat) = 9) by omega, show ¬((11 : Nat) = 10) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .mod 6 6 7)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc =
        some (.send 0 6 0 0 false none) := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((12 : Nat) = 3) by omega, show ¬((12 : Nat) = 4) by omega,
        show ¬((12 : Nat) = 5) by omega, show ¬((12 : Nat) = 6) by omega,
        show ¬((12 : Nat) = 7) by omega, show ¬((12 : Nat) = 8) by omega,
        show ¬((12 : Nat) = 9) by omega, show ¬((12 : Nat) = 10) by omega,
        show ¬((12 : Nat) = 11) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_send hw u.ref 0 _ _ _ 0 6 0 0 false none)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_guess).instr (u.ctl 0).pc = some .stop := by
      rw [hpc, guess_instr_elab]
      simp only [show ¬((13 : Nat) = 3) by omega, show ¬((13 : Nat) = 4) by omega,
        show ¬((13 : Nat) = 5) by omega, show ¬((13 : Nat) = 6) by omega,
        show ¬((13 : Nat) = 7) by omega, show ¬((13 : Nat) = 8) by omega,
        show ¬((13 : Nat) = 9) by omega, show ¬((13 : Nat) = 10) by omega,
        show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (guess_decl_outside 0) (guess_started0 hu') hend hi
      (execOf_stop hw u.ref _ _ _)
    exact ⟨hs, (guess_class hf hc hu' hs).1⟩
  · rw [hendT] at hend
    cases hend

end Gabbro.Core.Goal.M1
