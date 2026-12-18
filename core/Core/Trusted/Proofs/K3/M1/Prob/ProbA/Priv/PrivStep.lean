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
  rcases hphase with ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, hendTrue, -⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 7 0) := by
      rw [hpc, priv_instr_elab]
      simp only [↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 7 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 8 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((11 : Nat) = 10) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 8 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 9 2) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((12 : Nat) = 10) by omega, show ¬((12 : Nat) = 11) by omega,
        ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 9 2)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 7) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((13 : Nat) = 10) by omega, show ¬((13 : Nat) = 11) by omega,
        show ¬((13 : Nat) = 12) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 7)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 7) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((14 : Nat) = 10) by omega, show ¬((14 : Nat) = 11) by omega,
        show ¬((14 : Nat) = 12) by omega, show ¬((14 : Nat) = 13) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 7)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((15 : Nat) = 10) by omega, show ¬((15 : Nat) = 11) by omega,
        show ¬((15 : Nat) = 12) by omega, show ¬((15 : Nat) = 13) by omega,
        show ¬((15 : Nat) = 14) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 2 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 8) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((16 : Nat) = 10) by omega, show ¬((16 : Nat) = 11) by omega,
        show ¬((16 : Nat) = 12) by omega, show ¬((16 : Nat) = 13) by omega,
        show ¬((16 : Nat) = 14) by omega, show ¬((16 : Nat) = 15) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 8)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 8) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((17 : Nat) = 10) by omega, show ¬((17 : Nat) = 11) by omega,
        show ¬((17 : Nat) = 12) by omega, show ¬((17 : Nat) = 13) by omega,
        show ¬((17 : Nat) = 14) by omega, show ¬((17 : Nat) = 15) by omega,
        show ¬((17 : Nat) = 16) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 8)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 3 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((18 : Nat) = 10) by omega, show ¬((18 : Nat) = 11) by omega,
        show ¬((18 : Nat) = 12) by omega, show ¬((18 : Nat) = 13) by omega,
        show ¬((18 : Nat) = 14) by omega, show ¬((18 : Nat) = 15) by omega,
        show ¬((18 : Nat) = 16) by omega, show ¬((18 : Nat) = 17) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 3 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 9) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((19 : Nat) = 10) by omega, show ¬((19 : Nat) = 11) by omega,
        show ¬((19 : Nat) = 12) by omega, show ¬((19 : Nat) = 13) by omega,
        show ¬((19 : Nat) = 14) by omega, show ¬((19 : Nat) = 15) by omega,
        show ¬((19 : Nat) = 16) by omega, show ¬((19 : Nat) = 17) by omega,
        show ¬((19 : Nat) = 18) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 9)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 9) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((20 : Nat) = 10) by omega, show ¬((20 : Nat) = 11) by omega,
        show ¬((20 : Nat) = 12) by omega, show ¬((20 : Nat) = 13) by omega,
        show ¬((20 : Nat) = 14) by omega, show ¬((20 : Nat) = 15) by omega,
        show ¬((20 : Nat) = 16) by omega, show ¬((20 : Nat) = 17) by omega,
        show ¬((20 : Nat) = 18) by omega, show ¬((20 : Nat) = 19) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 9)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 4 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((21 : Nat) = 10) by omega, show ¬((21 : Nat) = 11) by omega,
        show ¬((21 : Nat) = 12) by omega, show ¬((21 : Nat) = 13) by omega,
        show ¬((21 : Nat) = 14) by omega, show ¬((21 : Nat) = 15) by omega,
        show ¬((21 : Nat) = 16) by omega, show ¬((21 : Nat) = 17) by omega,
        show ¬((21 : Nat) = 18) by omega, show ¬((21 : Nat) = 19) by omega,
        show ¬((21 : Nat) = 20) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 4 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc =
        some (.arith .land 5 2 8) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((22 : Nat) = 10) by omega, show ¬((22 : Nat) = 11) by omega,
        show ¬((22 : Nat) = 12) by omega, show ¬((22 : Nat) = 13) by omega,
        show ¬((22 : Nat) = 14) by omega, show ¬((22 : Nat) = 15) by omega,
        show ¬((22 : Nat) = 16) by omega, show ¬((22 : Nat) = 17) by omega,
        show ¬((22 : Nat) = 18) by omega, show ¬((22 : Nat) = 19) by omega,
        show ¬((22 : Nat) = 20) by omega, show ¬((22 : Nat) = 21) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .land 5 2 8)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc =
        some (.arith .lor 5 5 4) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((23 : Nat) = 10) by omega, show ¬((23 : Nat) = 11) by omega,
        show ¬((23 : Nat) = 12) by omega, show ¬((23 : Nat) = 13) by omega,
        show ¬((23 : Nat) = 14) by omega, show ¬((23 : Nat) = 15) by omega,
        show ¬((23 : Nat) = 16) by omega, show ¬((23 : Nat) = 17) by omega,
        show ¬((23 : Nat) = 18) by omega, show ¬((23 : Nat) = 19) by omega,
        show ¬((23 : Nat) = 20) by omega, show ¬((23 : Nat) = 21) by omega,
        show ¬((23 : Nat) = 22) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .lor 5 5 4)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc =
        some (.arith .land 6 3 5) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((24 : Nat) = 10) by omega, show ¬((24 : Nat) = 11) by omega,
        show ¬((24 : Nat) = 12) by omega, show ¬((24 : Nat) = 13) by omega,
        show ¬((24 : Nat) = 14) by omega, show ¬((24 : Nat) = 15) by omega,
        show ¬((24 : Nat) = 16) by omega, show ¬((24 : Nat) = 17) by omega,
        show ¬((24 : Nat) = 18) by omega, show ¬((24 : Nat) = 19) by omega,
        show ¬((24 : Nat) = 20) by omega, show ¬((24 : Nat) = 21) by omega,
        show ¬((24 : Nat) = 22) by omega, show ¬((24 : Nat) = 23) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .land 6 3 5)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 0 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((25 : Nat) = 10) by omega, show ¬((25 : Nat) = 11) by omega,
        show ¬((25 : Nat) = 12) by omega, show ¬((25 : Nat) = 13) by omega,
        show ¬((25 : Nat) = 14) by omega, show ¬((25 : Nat) = 15) by omega,
        show ¬((25 : Nat) = 16) by omega, show ¬((25 : Nat) = 17) by omega,
        show ¬((25 : Nat) = 18) by omega, show ¬((25 : Nat) = 19) by omega,
        show ¬((25 : Nat) = 20) by omega, show ¬((25 : Nat) = 21) by omega,
        show ¬((25 : Nat) = 22) by omega, show ¬((25 : Nat) = 23) by omega,
        show ¬((25 : Nat) = 24) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 0 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 1 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((26 : Nat) = 10) by omega, show ¬((26 : Nat) = 11) by omega,
        show ¬((26 : Nat) = 12) by omega, show ¬((26 : Nat) = 13) by omega,
        show ¬((26 : Nat) = 14) by omega, show ¬((26 : Nat) = 15) by omega,
        show ¬((26 : Nat) = 16) by omega, show ¬((26 : Nat) = 17) by omega,
        show ¬((26 : Nat) = 18) by omega, show ¬((26 : Nat) = 19) by omega,
        show ¬((26 : Nat) = 20) by omega, show ¬((26 : Nat) = 21) by omega,
        show ¬((26 : Nat) = 22) by omega, show ¬((26 : Nat) = 23) by omega,
        show ¬((26 : Nat) = 24) by omega, show ¬((26 : Nat) = 25) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 1 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 5 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((27 : Nat) = 10) by omega, show ¬((27 : Nat) = 11) by omega,
        show ¬((27 : Nat) = 12) by omega, show ¬((27 : Nat) = 13) by omega,
        show ¬((27 : Nat) = 14) by omega, show ¬((27 : Nat) = 15) by omega,
        show ¬((27 : Nat) = 16) by omega, show ¬((27 : Nat) = 17) by omega,
        show ¬((27 : Nat) = 18) by omega, show ¬((27 : Nat) = 19) by omega,
        show ¬((27 : Nat) = 20) by omega, show ¬((27 : Nat) = 21) by omega,
        show ¬((27 : Nat) = 22) by omega, show ¬((27 : Nat) = 23) by omega,
        show ¬((27 : Nat) = 24) by omega, show ¬((27 : Nat) = 25) by omega,
        show ¬((27 : Nat) = 26) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 5 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 2 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((28 : Nat) = 10) by omega, show ¬((28 : Nat) = 11) by omega,
        show ¬((28 : Nat) = 12) by omega, show ¬((28 : Nat) = 13) by omega,
        show ¬((28 : Nat) = 14) by omega, show ¬((28 : Nat) = 15) by omega,
        show ¬((28 : Nat) = 16) by omega, show ¬((28 : Nat) = 17) by omega,
        show ¬((28 : Nat) = 18) by omega, show ¬((28 : Nat) = 19) by omega,
        show ¬((28 : Nat) = 20) by omega, show ¬((28 : Nat) = 21) by omega,
        show ¬((28 : Nat) = 22) by omega, show ¬((28 : Nat) = 23) by omega,
        show ¬((28 : Nat) = 24) by omega, show ¬((28 : Nat) = 25) by omega,
        show ¬((28 : Nat) = 26) by omega, show ¬((28 : Nat) = 27) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 2 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 3 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((29 : Nat) = 10) by omega, show ¬((29 : Nat) = 11) by omega,
        show ¬((29 : Nat) = 12) by omega, show ¬((29 : Nat) = 13) by omega,
        show ¬((29 : Nat) = 14) by omega, show ¬((29 : Nat) = 15) by omega,
        show ¬((29 : Nat) = 16) by omega, show ¬((29 : Nat) = 17) by omega,
        show ¬((29 : Nat) = 18) by omega, show ¬((29 : Nat) = 19) by omega,
        show ¬((29 : Nat) = 20) by omega, show ¬((29 : Nat) = 21) by omega,
        show ¬((29 : Nat) = 22) by omega, show ¬((29 : Nat) = 23) by omega,
        show ¬((29 : Nat) = 24) by omega, show ¬((29 : Nat) = 25) by omega,
        show ¬((29 : Nat) = 26) by omega, show ¬((29 : Nat) = 27) by omega,
        show ¬((29 : Nat) = 28) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 3 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 4 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((30 : Nat) = 10) by omega, show ¬((30 : Nat) = 11) by omega,
        show ¬((30 : Nat) = 12) by omega, show ¬((30 : Nat) = 13) by omega,
        show ¬((30 : Nat) = 14) by omega, show ¬((30 : Nat) = 15) by omega,
        show ¬((30 : Nat) = 16) by omega, show ¬((30 : Nat) = 17) by omega,
        show ¬((30 : Nat) = 18) by omega, show ¬((30 : Nat) = 19) by omega,
        show ¬((30 : Nat) = 20) by omega, show ¬((30 : Nat) = 21) by omega,
        show ¬((30 : Nat) = 22) by omega, show ¬((30 : Nat) = 23) by omega,
        show ¬((30 : Nat) = 24) by omega, show ¬((30 : Nat) = 25) by omega,
        show ¬((30 : Nat) = 26) by omega, show ¬((30 : Nat) = 27) by omega,
        show ¬((30 : Nat) = 28) by omega, show ¬((30 : Nat) = 29) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 4 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 7 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((31 : Nat) = 10) by omega, show ¬((31 : Nat) = 11) by omega,
        show ¬((31 : Nat) = 12) by omega, show ¬((31 : Nat) = 13) by omega,
        show ¬((31 : Nat) = 14) by omega, show ¬((31 : Nat) = 15) by omega,
        show ¬((31 : Nat) = 16) by omega, show ¬((31 : Nat) = 17) by omega,
        show ¬((31 : Nat) = 18) by omega, show ¬((31 : Nat) = 19) by omega,
        show ¬((31 : Nat) = 20) by omega, show ¬((31 : Nat) = 21) by omega,
        show ¬((31 : Nat) = 22) by omega, show ¬((31 : Nat) = 23) by omega,
        show ¬((31 : Nat) = 24) by omega, show ¬((31 : Nat) = 25) by omega,
        show ¬((31 : Nat) = 26) by omega, show ¬((31 : Nat) = 27) by omega,
        show ¬((31 : Nat) = 28) by omega, show ¬((31 : Nat) = 29) by omega,
        show ¬((31 : Nat) = 30) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 7 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 8 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((32 : Nat) = 10) by omega, show ¬((32 : Nat) = 11) by omega,
        show ¬((32 : Nat) = 12) by omega, show ¬((32 : Nat) = 13) by omega,
        show ¬((32 : Nat) = 14) by omega, show ¬((32 : Nat) = 15) by omega,
        show ¬((32 : Nat) = 16) by omega, show ¬((32 : Nat) = 17) by omega,
        show ¬((32 : Nat) = 18) by omega, show ¬((32 : Nat) = 19) by omega,
        show ¬((32 : Nat) = 20) by omega, show ¬((32 : Nat) = 21) by omega,
        show ¬((32 : Nat) = 22) by omega, show ¬((32 : Nat) = 23) by omega,
        show ¬((32 : Nat) = 24) by omega, show ¬((32 : Nat) = 25) by omega,
        show ¬((32 : Nat) = 26) by omega, show ¬((32 : Nat) = 27) by omega,
        show ¬((32 : Nat) = 28) by omega, show ¬((32 : Nat) = 29) by omega,
        show ¬((32 : Nat) = 30) by omega, show ¬((32 : Nat) = 31) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 8 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 9 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((33 : Nat) = 10) by omega, show ¬((33 : Nat) = 11) by omega,
        show ¬((33 : Nat) = 12) by omega, show ¬((33 : Nat) = 13) by omega,
        show ¬((33 : Nat) = 14) by omega, show ¬((33 : Nat) = 15) by omega,
        show ¬((33 : Nat) = 16) by omega, show ¬((33 : Nat) = 17) by omega,
        show ¬((33 : Nat) = 18) by omega, show ¬((33 : Nat) = 19) by omega,
        show ¬((33 : Nat) = 20) by omega, show ¬((33 : Nat) = 21) by omega,
        show ¬((33 : Nat) = 22) by omega, show ¬((33 : Nat) = 23) by omega,
        show ¬((33 : Nat) = 24) by omega, show ¬((33 : Nat) = 25) by omega,
        show ¬((33 : Nat) = 26) by omega, show ¬((33 : Nat) = 27) by omega,
        show ¬((33 : Nat) = 28) by omega, show ¬((33 : Nat) = 29) by omega,
        show ¬((33 : Nat) = 30) by omega, show ¬((33 : Nat) = 31) by omega,
        show ¬((33 : Nat) = 32) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 9 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc =
        some (.send 0 6 0 0 false none) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((34 : Nat) = 10) by omega, show ¬((34 : Nat) = 11) by omega,
        show ¬((34 : Nat) = 12) by omega, show ¬((34 : Nat) = 13) by omega,
        show ¬((34 : Nat) = 14) by omega, show ¬((34 : Nat) = 15) by omega,
        show ¬((34 : Nat) = 16) by omega, show ¬((34 : Nat) = 17) by omega,
        show ¬((34 : Nat) = 18) by omega, show ¬((34 : Nat) = 19) by omega,
        show ¬((34 : Nat) = 20) by omega, show ¬((34 : Nat) = 21) by omega,
        show ¬((34 : Nat) = 22) by omega, show ¬((34 : Nat) = 23) by omega,
        show ¬((34 : Nat) = 24) by omega, show ¬((34 : Nat) = 25) by omega,
        show ¬((34 : Nat) = 26) by omega, show ¬((34 : Nat) = 27) by omega,
        show ¬((34 : Nat) = 28) by omega, show ¬((34 : Nat) = 29) by omega,
        show ¬((34 : Nat) = 30) by omega, show ¬((34 : Nat) = 31) by omega,
        show ¬((34 : Nat) = 32) by omega, show ¬((34 : Nat) = 33) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_send hw u.ref 0 _ _ _ 0 6 0 0 false none)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some .stop := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((35 : Nat) = 10) by omega, show ¬((35 : Nat) = 11) by omega,
        show ¬((35 : Nat) = 12) by omega, show ¬((35 : Nat) = 13) by omega,
        show ¬((35 : Nat) = 14) by omega, show ¬((35 : Nat) = 15) by omega,
        show ¬((35 : Nat) = 16) by omega, show ¬((35 : Nat) = 17) by omega,
        show ¬((35 : Nat) = 18) by omega, show ¬((35 : Nat) = 19) by omega,
        show ¬((35 : Nat) = 20) by omega, show ¬((35 : Nat) = 21) by omega,
        show ¬((35 : Nat) = 22) by omega, show ¬((35 : Nat) = 23) by omega,
        show ¬((35 : Nat) = 24) by omega, show ¬((35 : Nat) = 25) by omega,
        show ¬((35 : Nat) = 26) by omega, show ¬((35 : Nat) = 27) by omega,
        show ¬((35 : Nat) = 28) by omega, show ¬((35 : Nat) = 29) by omega,
        show ¬((35 : Nat) = 30) by omega, show ¬((35 : Nat) = 31) by omega,
        show ¬((35 : Nat) = 32) by omega, show ¬((35 : Nat) = 33) by omega,
        show ¬((35 : Nat) = 34) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_stop hw u.ref _ _ _)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · rw [hendTrue] at hend
    cases hend

end Gabbro.Core.Goal.M1
