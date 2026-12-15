module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivClass

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-- The acting choice at an invariant, not ended state of `p_priv` is a step
    of machine A and keeps the invariant. -/
theorem priv_actChoice_step {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPriv u) (hend : u.ref.ended 0 = false) :
    CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u
        (actChoice (elaborateText p_priv) hw u 0).1
        (actChoice (elaborateText p_priv) hw u 0).2 ∧
      InvPriv (actChoice (elaborateText p_priv) hw u 0).2 := by
  have hu' : InvPriv u := hu
  obtain ⟨hcore, -, -, -, -, hphase⟩ := hu
  have hfin : ¬ CodeFinal (Decl.ofText p_priv) u :=
    not_codeFinal_core (priv_started0 hu') hend (priv_decl_outside 0)
  rcases hphase with ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, hendT, -⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 0) := by
      rw [hpc, priv_instr_elab]
      rfl
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((4 : Nat) = 3) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((5 : Nat) = 3) by omega, show ¬((5 : Nat) = 4) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 2 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((6 : Nat) = 3) by omega, show ¬((6 : Nat) = 4) by omega,
        show ¬((6 : Nat) = 5) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((7 : Nat) = 3) by omega, show ¬((7 : Nat) = 4) by omega,
        show ¬((7 : Nat) = 5) by omega, show ¬((7 : Nat) = 6) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 3 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((8 : Nat) = 3) by omega, show ¬((8 : Nat) = 4) by omega,
        show ¬((8 : Nat) = 5) by omega, show ¬((8 : Nat) = 6) by omega,
        show ¬((8 : Nat) = 7) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 3 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 2) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((9 : Nat) = 3) by omega, show ¬((9 : Nat) = 4) by omega,
        show ¬((9 : Nat) = 5) by omega, show ¬((9 : Nat) = 6) by omega,
        show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 2)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 2) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((10 : Nat) = 3) by omega, show ¬((10 : Nat) = 4) by omega,
        show ¬((10 : Nat) = 5) by omega, show ¬((10 : Nat) = 6) by omega,
        show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega,
        show ¬((10 : Nat) = 9) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 2)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 4 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((11 : Nat) = 3) by omega, show ¬((11 : Nat) = 4) by omega,
        show ¬((11 : Nat) = 5) by omega, show ¬((11 : Nat) = 6) by omega,
        show ¬((11 : Nat) = 7) by omega, show ¬((11 : Nat) = 8) by omega,
        show ¬((11 : Nat) = 9) by omega, show ¬((11 : Nat) = 10) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 4 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.arith .lor 5 2 4) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((12 : Nat) = 3) by omega, show ¬((12 : Nat) = 4) by omega,
        show ¬((12 : Nat) = 5) by omega, show ¬((12 : Nat) = 6) by omega,
        show ¬((12 : Nat) = 7) by omega, show ¬((12 : Nat) = 8) by omega,
        show ¬((12 : Nat) = 9) by omega, show ¬((12 : Nat) = 10) by omega,
        show ¬((12 : Nat) = 11) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .lor 5 2 4)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.arith .land 6 3 5) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((13 : Nat) = 3) by omega, show ¬((13 : Nat) = 4) by omega,
        show ¬((13 : Nat) = 5) by omega, show ¬((13 : Nat) = 6) by omega,
        show ¬((13 : Nat) = 7) by omega, show ¬((13 : Nat) = 8) by omega,
        show ¬((13 : Nat) = 9) by omega, show ¬((13 : Nat) = 10) by omega,
        show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .land 6 3 5)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc =
        some (.send 0 6 0 0 false none) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((14 : Nat) = 3) by omega, show ¬((14 : Nat) = 4) by omega,
        show ¬((14 : Nat) = 5) by omega, show ¬((14 : Nat) = 6) by omega,
        show ¬((14 : Nat) = 7) by omega, show ¬((14 : Nat) = 8) by omega,
        show ¬((14 : Nat) = 9) by omega, show ¬((14 : Nat) = 10) by omega,
        show ¬((14 : Nat) = 11) by omega, show ¬((14 : Nat) = 12) by omega,
        show ¬((14 : Nat) = 13) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_send hw u.ref 0 _ _ _ 0 6 0 0 false none)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some .stop := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((15 : Nat) = 3) by omega, show ¬((15 : Nat) = 4) by omega,
        show ¬((15 : Nat) = 5) by omega, show ¬((15 : Nat) = 6) by omega,
        show ¬((15 : Nat) = 7) by omega, show ¬((15 : Nat) = 8) by omega,
        show ¬((15 : Nat) = 9) by omega, show ¬((15 : Nat) = 10) by omega,
        show ¬((15 : Nat) = 11) by omega, show ¬((15 : Nat) = 12) by omega,
        show ¬((15 : Nat) = 13) by omega, show ¬((15 : Nat) = 14) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_stop hw u.ref _ _ _)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · rw [hendT] at hend
    cases hend

end Gabbro.Core.Goal.M1
