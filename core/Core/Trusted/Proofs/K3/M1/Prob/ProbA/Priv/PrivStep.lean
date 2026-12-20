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
      simp only [show ¬(pPrivD.length + 1 = pPrivD.length) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 8 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 9 2) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 2 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 2 = pPrivD.length + 1) by omega,
        ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 9 2)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 7) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 3 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 3 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 3 = pPrivD.length + 2) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 7)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 7) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 4 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 4 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 4 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 4 = pPrivD.length + 3) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 7)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 5 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 5 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 5 = pPrivD.length + 2) by omega, show ¬(pPrivD.length + 5 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 5 = pPrivD.length + 4) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 2 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 8) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 6 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 6 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 6 = pPrivD.length + 2) by omega, show ¬(pPrivD.length + 6 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 6 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 6 = pPrivD.length + 5) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 8)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 8) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 7 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 7 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 7 = pPrivD.length + 2) by omega, show ¬(pPrivD.length + 7 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 7 = pPrivD.length + 4) by omega, show ¬(pPrivD.length + 7 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 7 = pPrivD.length + 6) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 8)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 3 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 8 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 8 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 8 = pPrivD.length + 2) by omega, show ¬(pPrivD.length + 8 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 8 = pPrivD.length + 4) by omega, show ¬(pPrivD.length + 8 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 8 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 8 = pPrivD.length + 7) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 3 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 9) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 9 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 9 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 9 = pPrivD.length + 2) by omega, show ¬(pPrivD.length + 9 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 9 = pPrivD.length + 4) by omega, show ¬(pPrivD.length + 9 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 9 = pPrivD.length + 6) by omega, show ¬(pPrivD.length + 9 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 9 = pPrivD.length + 8) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 9)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 9) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 10 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 10 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 10 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 10 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 10 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 10 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 10 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 10 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 10 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 10 = pPrivD.length + 9) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 9)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 4 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 11 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 10) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 4 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc =
        some (.arith .land 5 2 8) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 12 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 11) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .land 5 2 8)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc =
        some (.arith .lor 5 5 4) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 13 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 12) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .lor 5 5 4)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc =
        some (.arith .land 6 3 5) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 14 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 13) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .land 6 3 5)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 0 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 15 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 14) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 0 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 1 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 16 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 15) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 1 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 5 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 17 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 16) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 5 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 2 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 18 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 17) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 2 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 3 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 19 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 18) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 3 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 4 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 20 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 19) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 4 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 7 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 21 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 19) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 20) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 7 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 8 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 22 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 19) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 20) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 21) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 8 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.const 9 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 23 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 19) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 20) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 21) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 22) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_const hw u.ref 0 _ _ _ 9 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc =
        some (.send 0 6 0 0 false none) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 24 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 19) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 20) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 21) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 22) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 23) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_send hw u.ref 0 _ _ _ 0 6 0 0 false none)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some .stop := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬(pPrivD.length + 25 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 19) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 20) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 21) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 22) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 23) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 24) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_stop hw u.ref _ _ _)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · rw [hendTrue] at hend
    cases hend

end Gabbro.Core.Goal.M1
