module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivNV
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivGuaranteesRest
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsSeg
public import Core.Trusted.Proofs.AB.Run.Sim
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHistB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

theorem priv_instr_at14 : (elaborateText p_priv).instr (pPrivD.length + 10) = some (.take 1 9) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 10 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 10 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 10 = pPrivD.length + 2) by omega,
    show ¬(pPrivD.length + 10 = pPrivD.length + 3) by omega,
    show ¬(pPrivD.length + 10 = pPrivD.length + 4) by omega,
    show ¬(pPrivD.length + 10 = pPrivD.length + 5) by omega,
    show ¬(pPrivD.length + 10 = pPrivD.length + 6) by omega,
    show ¬(pPrivD.length + 10 = pPrivD.length + 7) by omega,
    show ¬(pPrivD.length + 10 = pPrivD.length + 8) by omega,
    show ¬(pPrivD.length + 10 = pPrivD.length + 9) by omega,
    ↓reduceIte]

theorem priv_instr_at15 : (elaborateText p_priv).instr (pPrivD.length + 11) = some (.msgPayload 4 1) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 11 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 11 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 11 = pPrivD.length + 2) by omega,
    show ¬(pPrivD.length + 11 = pPrivD.length + 3) by omega,
    show ¬(pPrivD.length + 11 = pPrivD.length + 4) by omega,
    show ¬(pPrivD.length + 11 = pPrivD.length + 5) by omega,
    show ¬(pPrivD.length + 11 = pPrivD.length + 6) by omega,
    show ¬(pPrivD.length + 11 = pPrivD.length + 7) by omega,
    show ¬(pPrivD.length + 11 = pPrivD.length + 8) by omega,
    show ¬(pPrivD.length + 11 = pPrivD.length + 9) by omega, show ¬(pPrivD.length + 11 = pPrivD.length + 10) by omega,
    ↓reduceIte]

theorem priv_instr_at16 : (elaborateText p_priv).instr (pPrivD.length + 12) = some (.arith .land 5 2 8) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 12 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 12 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 12 = pPrivD.length + 2) by omega,
    show ¬(pPrivD.length + 12 = pPrivD.length + 3) by omega,
    show ¬(pPrivD.length + 12 = pPrivD.length + 4) by omega,
    show ¬(pPrivD.length + 12 = pPrivD.length + 5) by omega,
    show ¬(pPrivD.length + 12 = pPrivD.length + 6) by omega,
    show ¬(pPrivD.length + 12 = pPrivD.length + 7) by omega,
    show ¬(pPrivD.length + 12 = pPrivD.length + 8) by omega,
    show ¬(pPrivD.length + 12 = pPrivD.length + 9) by omega,
    show ¬(pPrivD.length + 12 = pPrivD.length + 10) by omega,
    show ¬(pPrivD.length + 12 = pPrivD.length + 11) by omega,
    ↓reduceIte]

theorem priv_instr_at17 : (elaborateText p_priv).instr (pPrivD.length + 13) = some (.arith .lor 5 5 4) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 13 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 13 = pPrivD.length + 2) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 3) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 4) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 5) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 6) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 7) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 8) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 9) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 10) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 11) by omega,
    show ¬(pPrivD.length + 13 = pPrivD.length + 12) by omega,
    ↓reduceIte]

theorem priv_instr_at18 : (elaborateText p_priv).instr (pPrivD.length + 14) = some (.arith .land 6 3 5) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 14 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 14 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 14 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 14 = pPrivD.length + 13) by omega,
    ↓reduceIte]

theorem priv_instr_at19 : (elaborateText p_priv).instr (pPrivD.length + 15) = some (.const 0 0) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 15 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 15 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 15 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 15 = pPrivD.length + 14) by omega,
    ↓reduceIte]

theorem priv_instr_at20 : (elaborateText p_priv).instr (pPrivD.length + 16) = some (.const 1 0) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 16 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 16 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 16 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 16 = pPrivD.length + 15) by omega,
    ↓reduceIte]

theorem priv_instr_at21 : (elaborateText p_priv).instr (pPrivD.length + 17) = some (.const 5 0) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 17 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 17 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 17 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 17 = pPrivD.length + 16) by omega,
    ↓reduceIte]

theorem priv_instr_at22 : (elaborateText p_priv).instr (pPrivD.length + 18) = some (.const 2 0) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 18 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 18 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 18 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 18 = pPrivD.length + 17) by omega,
    ↓reduceIte]

theorem priv_instr_at23 : (elaborateText p_priv).instr (pPrivD.length + 19) = some (.const 3 0) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 19 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 19 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 19 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 19 = pPrivD.length + 18) by omega,
    ↓reduceIte]

theorem priv_instr_at24 : (elaborateText p_priv).instr (pPrivD.length + 20) = some (.const 4 0) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 20 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 20 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 20 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 20 = pPrivD.length + 19) by omega,
    ↓reduceIte]

theorem priv_instr_at25 : (elaborateText p_priv).instr (pPrivD.length + 21) = some (.const 7 0) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 21 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 21 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 21 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 21 = pPrivD.length + 20) by omega,
    ↓reduceIte]

theorem priv_instr_at26 : (elaborateText p_priv).instr (pPrivD.length + 22) = some (.const 8 0) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 22 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 22 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 22 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 22 = pPrivD.length + 21) by omega,
    ↓reduceIte]

theorem priv_instr_at27 : (elaborateText p_priv).instr (pPrivD.length + 23) = some (.const 9 0) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 23 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 23 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 23 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 23 = pPrivD.length + 22) by omega,
    ↓reduceIte]

theorem priv_instr_at28 : (elaborateText p_priv).instr (pPrivD.length + 24) = some (.send 0 6 0 0 false none) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 24 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 24 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 24 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 24 = pPrivD.length + 23) by omega,
    ↓reduceIte]

theorem priv_instr_at29 : (elaborateText p_priv).instr (pPrivD.length + 25) = some (.stop) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 25 = pPrivD.length) by omega,
    show ¬(pPrivD.length + 25 = pPrivD.length + 1) by omega, show ¬(pPrivD.length + 25 = pPrivD.length + 2) by omega,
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
    show ¬(pPrivD.length + 25 = pPrivD.length + 24) by omega,
    ↓reduceIte]


end Gabbro.Core.Goal.M1
