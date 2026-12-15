module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInstr

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The instruction at each address of `p_priv` from `14` to `29` (and `4` to
  `13`), read off `priv_instr_elab` at numerals.
-/

theorem priv_instr_at14 : (elaborateText p_priv).instr 14 = some (.take 1 9) := by
  rw [priv_instr_elab]
  simp only [show ¬((14 : Nat) = 4) by omega, show ¬((14 : Nat) = 5) by omega, show ¬((14 : Nat) = 6) by omega,
      show ¬((14 : Nat) = 7) by omega, show ¬((14 : Nat) = 8) by omega, show ¬((14 : Nat) = 9) by omega,
      show ¬((14 : Nat) = 10) by omega, show ¬((14 : Nat) = 11) by omega, show ¬((14 : Nat) = 12) by omega,
      show ¬((14 : Nat) = 13) by omega,
    ↓reduceIte]

theorem priv_instr_at15 : (elaborateText p_priv).instr 15 = some (.msgPayload 4 1) := by
  rw [priv_instr_elab]
  simp only [show ¬((15 : Nat) = 4) by omega, show ¬((15 : Nat) = 5) by omega, show ¬((15 : Nat) = 6) by omega,
      show ¬((15 : Nat) = 7) by omega, show ¬((15 : Nat) = 8) by omega, show ¬((15 : Nat) = 9) by omega,
      show ¬((15 : Nat) = 10) by omega, show ¬((15 : Nat) = 11) by omega, show ¬((15 : Nat) = 12) by omega,
      show ¬((15 : Nat) = 13) by omega, show ¬((15 : Nat) = 14) by omega,
    ↓reduceIte]

theorem priv_instr_at16 : (elaborateText p_priv).instr 16 = some (.arith .land 5 2 8) := by
  rw [priv_instr_elab]
  simp only [show ¬((16 : Nat) = 4) by omega, show ¬((16 : Nat) = 5) by omega, show ¬((16 : Nat) = 6) by omega,
      show ¬((16 : Nat) = 7) by omega, show ¬((16 : Nat) = 8) by omega, show ¬((16 : Nat) = 9) by omega,
      show ¬((16 : Nat) = 10) by omega, show ¬((16 : Nat) = 11) by omega, show ¬((16 : Nat) = 12) by omega,
      show ¬((16 : Nat) = 13) by omega, show ¬((16 : Nat) = 14) by omega, show ¬((16 : Nat) = 15) by omega,
    ↓reduceIte]

theorem priv_instr_at17 : (elaborateText p_priv).instr 17 = some (.arith .lor 5 5 4) := by
  rw [priv_instr_elab]
  simp only [show ¬((17 : Nat) = 4) by omega, show ¬((17 : Nat) = 5) by omega, show ¬((17 : Nat) = 6) by omega,
      show ¬((17 : Nat) = 7) by omega, show ¬((17 : Nat) = 8) by omega, show ¬((17 : Nat) = 9) by omega,
      show ¬((17 : Nat) = 10) by omega, show ¬((17 : Nat) = 11) by omega, show ¬((17 : Nat) = 12) by omega,
      show ¬((17 : Nat) = 13) by omega, show ¬((17 : Nat) = 14) by omega, show ¬((17 : Nat) = 15) by omega,
      show ¬((17 : Nat) = 16) by omega,
    ↓reduceIte]

theorem priv_instr_at18 : (elaborateText p_priv).instr 18 = some (.arith .land 6 3 5) := by
  rw [priv_instr_elab]
  simp only [show ¬((18 : Nat) = 4) by omega, show ¬((18 : Nat) = 5) by omega, show ¬((18 : Nat) = 6) by omega,
      show ¬((18 : Nat) = 7) by omega, show ¬((18 : Nat) = 8) by omega, show ¬((18 : Nat) = 9) by omega,
      show ¬((18 : Nat) = 10) by omega, show ¬((18 : Nat) = 11) by omega, show ¬((18 : Nat) = 12) by omega,
      show ¬((18 : Nat) = 13) by omega, show ¬((18 : Nat) = 14) by omega, show ¬((18 : Nat) = 15) by omega,
      show ¬((18 : Nat) = 16) by omega, show ¬((18 : Nat) = 17) by omega,
    ↓reduceIte]

theorem priv_instr_at19 : (elaborateText p_priv).instr 19 = some (.const 0 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((19 : Nat) = 4) by omega, show ¬((19 : Nat) = 5) by omega, show ¬((19 : Nat) = 6) by omega,
      show ¬((19 : Nat) = 7) by omega, show ¬((19 : Nat) = 8) by omega, show ¬((19 : Nat) = 9) by omega,
      show ¬((19 : Nat) = 10) by omega, show ¬((19 : Nat) = 11) by omega, show ¬((19 : Nat) = 12) by omega,
      show ¬((19 : Nat) = 13) by omega, show ¬((19 : Nat) = 14) by omega, show ¬((19 : Nat) = 15) by omega,
      show ¬((19 : Nat) = 16) by omega, show ¬((19 : Nat) = 17) by omega, show ¬((19 : Nat) = 18) by omega,
    ↓reduceIte]

theorem priv_instr_at20 : (elaborateText p_priv).instr 20 = some (.const 1 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((20 : Nat) = 4) by omega, show ¬((20 : Nat) = 5) by omega, show ¬((20 : Nat) = 6) by omega,
      show ¬((20 : Nat) = 7) by omega, show ¬((20 : Nat) = 8) by omega, show ¬((20 : Nat) = 9) by omega,
      show ¬((20 : Nat) = 10) by omega, show ¬((20 : Nat) = 11) by omega, show ¬((20 : Nat) = 12) by omega,
      show ¬((20 : Nat) = 13) by omega, show ¬((20 : Nat) = 14) by omega, show ¬((20 : Nat) = 15) by omega,
      show ¬((20 : Nat) = 16) by omega, show ¬((20 : Nat) = 17) by omega, show ¬((20 : Nat) = 18) by omega,
      show ¬((20 : Nat) = 19) by omega,
    ↓reduceIte]

theorem priv_instr_at21 : (elaborateText p_priv).instr 21 = some (.const 5 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((21 : Nat) = 4) by omega, show ¬((21 : Nat) = 5) by omega, show ¬((21 : Nat) = 6) by omega,
      show ¬((21 : Nat) = 7) by omega, show ¬((21 : Nat) = 8) by omega, show ¬((21 : Nat) = 9) by omega,
      show ¬((21 : Nat) = 10) by omega, show ¬((21 : Nat) = 11) by omega, show ¬((21 : Nat) = 12) by omega,
      show ¬((21 : Nat) = 13) by omega, show ¬((21 : Nat) = 14) by omega, show ¬((21 : Nat) = 15) by omega,
      show ¬((21 : Nat) = 16) by omega, show ¬((21 : Nat) = 17) by omega, show ¬((21 : Nat) = 18) by omega,
      show ¬((21 : Nat) = 19) by omega, show ¬((21 : Nat) = 20) by omega,
    ↓reduceIte]

theorem priv_instr_at22 : (elaborateText p_priv).instr 22 = some (.const 2 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((22 : Nat) = 4) by omega, show ¬((22 : Nat) = 5) by omega, show ¬((22 : Nat) = 6) by omega,
      show ¬((22 : Nat) = 7) by omega, show ¬((22 : Nat) = 8) by omega, show ¬((22 : Nat) = 9) by omega,
      show ¬((22 : Nat) = 10) by omega, show ¬((22 : Nat) = 11) by omega, show ¬((22 : Nat) = 12) by omega,
      show ¬((22 : Nat) = 13) by omega, show ¬((22 : Nat) = 14) by omega, show ¬((22 : Nat) = 15) by omega,
      show ¬((22 : Nat) = 16) by omega, show ¬((22 : Nat) = 17) by omega, show ¬((22 : Nat) = 18) by omega,
      show ¬((22 : Nat) = 19) by omega, show ¬((22 : Nat) = 20) by omega, show ¬((22 : Nat) = 21) by omega,
    ↓reduceIte]

theorem priv_instr_at23 : (elaborateText p_priv).instr 23 = some (.const 3 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((23 : Nat) = 4) by omega, show ¬((23 : Nat) = 5) by omega, show ¬((23 : Nat) = 6) by omega,
      show ¬((23 : Nat) = 7) by omega, show ¬((23 : Nat) = 8) by omega, show ¬((23 : Nat) = 9) by omega,
      show ¬((23 : Nat) = 10) by omega, show ¬((23 : Nat) = 11) by omega, show ¬((23 : Nat) = 12) by omega,
      show ¬((23 : Nat) = 13) by omega, show ¬((23 : Nat) = 14) by omega, show ¬((23 : Nat) = 15) by omega,
      show ¬((23 : Nat) = 16) by omega, show ¬((23 : Nat) = 17) by omega, show ¬((23 : Nat) = 18) by omega,
      show ¬((23 : Nat) = 19) by omega, show ¬((23 : Nat) = 20) by omega, show ¬((23 : Nat) = 21) by omega,
      show ¬((23 : Nat) = 22) by omega,
    ↓reduceIte]

theorem priv_instr_at24 : (elaborateText p_priv).instr 24 = some (.const 4 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((24 : Nat) = 4) by omega, show ¬((24 : Nat) = 5) by omega, show ¬((24 : Nat) = 6) by omega,
      show ¬((24 : Nat) = 7) by omega, show ¬((24 : Nat) = 8) by omega, show ¬((24 : Nat) = 9) by omega,
      show ¬((24 : Nat) = 10) by omega, show ¬((24 : Nat) = 11) by omega, show ¬((24 : Nat) = 12) by omega,
      show ¬((24 : Nat) = 13) by omega, show ¬((24 : Nat) = 14) by omega, show ¬((24 : Nat) = 15) by omega,
      show ¬((24 : Nat) = 16) by omega, show ¬((24 : Nat) = 17) by omega, show ¬((24 : Nat) = 18) by omega,
      show ¬((24 : Nat) = 19) by omega, show ¬((24 : Nat) = 20) by omega, show ¬((24 : Nat) = 21) by omega,
      show ¬((24 : Nat) = 22) by omega, show ¬((24 : Nat) = 23) by omega,
    ↓reduceIte]

theorem priv_instr_at25 : (elaborateText p_priv).instr 25 = some (.const 7 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((25 : Nat) = 4) by omega, show ¬((25 : Nat) = 5) by omega, show ¬((25 : Nat) = 6) by omega,
      show ¬((25 : Nat) = 7) by omega, show ¬((25 : Nat) = 8) by omega, show ¬((25 : Nat) = 9) by omega,
      show ¬((25 : Nat) = 10) by omega, show ¬((25 : Nat) = 11) by omega, show ¬((25 : Nat) = 12) by omega,
      show ¬((25 : Nat) = 13) by omega, show ¬((25 : Nat) = 14) by omega, show ¬((25 : Nat) = 15) by omega,
      show ¬((25 : Nat) = 16) by omega, show ¬((25 : Nat) = 17) by omega, show ¬((25 : Nat) = 18) by omega,
      show ¬((25 : Nat) = 19) by omega, show ¬((25 : Nat) = 20) by omega, show ¬((25 : Nat) = 21) by omega,
      show ¬((25 : Nat) = 22) by omega, show ¬((25 : Nat) = 23) by omega, show ¬((25 : Nat) = 24) by omega,
    ↓reduceIte]

theorem priv_instr_at26 : (elaborateText p_priv).instr 26 = some (.const 8 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((26 : Nat) = 4) by omega, show ¬((26 : Nat) = 5) by omega, show ¬((26 : Nat) = 6) by omega,
      show ¬((26 : Nat) = 7) by omega, show ¬((26 : Nat) = 8) by omega, show ¬((26 : Nat) = 9) by omega,
      show ¬((26 : Nat) = 10) by omega, show ¬((26 : Nat) = 11) by omega, show ¬((26 : Nat) = 12) by omega,
      show ¬((26 : Nat) = 13) by omega, show ¬((26 : Nat) = 14) by omega, show ¬((26 : Nat) = 15) by omega,
      show ¬((26 : Nat) = 16) by omega, show ¬((26 : Nat) = 17) by omega, show ¬((26 : Nat) = 18) by omega,
      show ¬((26 : Nat) = 19) by omega, show ¬((26 : Nat) = 20) by omega, show ¬((26 : Nat) = 21) by omega,
      show ¬((26 : Nat) = 22) by omega, show ¬((26 : Nat) = 23) by omega, show ¬((26 : Nat) = 24) by omega,
      show ¬((26 : Nat) = 25) by omega,
    ↓reduceIte]

theorem priv_instr_at27 : (elaborateText p_priv).instr 27 = some (.const 9 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((27 : Nat) = 4) by omega, show ¬((27 : Nat) = 5) by omega, show ¬((27 : Nat) = 6) by omega,
      show ¬((27 : Nat) = 7) by omega, show ¬((27 : Nat) = 8) by omega, show ¬((27 : Nat) = 9) by omega,
      show ¬((27 : Nat) = 10) by omega, show ¬((27 : Nat) = 11) by omega, show ¬((27 : Nat) = 12) by omega,
      show ¬((27 : Nat) = 13) by omega, show ¬((27 : Nat) = 14) by omega, show ¬((27 : Nat) = 15) by omega,
      show ¬((27 : Nat) = 16) by omega, show ¬((27 : Nat) = 17) by omega, show ¬((27 : Nat) = 18) by omega,
      show ¬((27 : Nat) = 19) by omega, show ¬((27 : Nat) = 20) by omega, show ¬((27 : Nat) = 21) by omega,
      show ¬((27 : Nat) = 22) by omega, show ¬((27 : Nat) = 23) by omega, show ¬((27 : Nat) = 24) by omega,
      show ¬((27 : Nat) = 25) by omega, show ¬((27 : Nat) = 26) by omega,
    ↓reduceIte]

theorem priv_instr_at28 : (elaborateText p_priv).instr 28 = some (.send 0 6 0 0 false none) := by
  rw [priv_instr_elab]
  simp only [show ¬((28 : Nat) = 4) by omega, show ¬((28 : Nat) = 5) by omega, show ¬((28 : Nat) = 6) by omega,
      show ¬((28 : Nat) = 7) by omega, show ¬((28 : Nat) = 8) by omega, show ¬((28 : Nat) = 9) by omega,
      show ¬((28 : Nat) = 10) by omega, show ¬((28 : Nat) = 11) by omega, show ¬((28 : Nat) = 12) by omega,
      show ¬((28 : Nat) = 13) by omega, show ¬((28 : Nat) = 14) by omega, show ¬((28 : Nat) = 15) by omega,
      show ¬((28 : Nat) = 16) by omega, show ¬((28 : Nat) = 17) by omega, show ¬((28 : Nat) = 18) by omega,
      show ¬((28 : Nat) = 19) by omega, show ¬((28 : Nat) = 20) by omega, show ¬((28 : Nat) = 21) by omega,
      show ¬((28 : Nat) = 22) by omega, show ¬((28 : Nat) = 23) by omega, show ¬((28 : Nat) = 24) by omega,
      show ¬((28 : Nat) = 25) by omega, show ¬((28 : Nat) = 26) by omega, show ¬((28 : Nat) = 27) by omega,
    ↓reduceIte]

theorem priv_instr_at29 : (elaborateText p_priv).instr 29 = some (.stop) := by
  rw [priv_instr_elab]
  simp only [show ¬((29 : Nat) = 4) by omega, show ¬((29 : Nat) = 5) by omega, show ¬((29 : Nat) = 6) by omega,
      show ¬((29 : Nat) = 7) by omega, show ¬((29 : Nat) = 8) by omega, show ¬((29 : Nat) = 9) by omega,
      show ¬((29 : Nat) = 10) by omega, show ¬((29 : Nat) = 11) by omega, show ¬((29 : Nat) = 12) by omega,
      show ¬((29 : Nat) = 13) by omega, show ¬((29 : Nat) = 14) by omega, show ¬((29 : Nat) = 15) by omega,
      show ¬((29 : Nat) = 16) by omega, show ¬((29 : Nat) = 17) by omega, show ¬((29 : Nat) = 18) by omega,
      show ¬((29 : Nat) = 19) by omega, show ¬((29 : Nat) = 20) by omega, show ¬((29 : Nat) = 21) by omega,
      show ¬((29 : Nat) = 22) by omega, show ¬((29 : Nat) = 23) by omega, show ¬((29 : Nat) = 24) by omega,
      show ¬((29 : Nat) = 25) by omega, show ¬((29 : Nat) = 26) by omega, show ¬((29 : Nat) = 27) by omega,
      show ¬((29 : Nat) = 28) by omega,
    ↓reduceIte]


theorem priv_instr_at4 : (elaborateText p_priv).instr 4 = some (.const 7 0) := by
  rw [priv_instr_elab]
  simp only [↓reduceIte]

theorem priv_instr_at5 : (elaborateText p_priv).instr 5 = some (.const 8 1) := by
  rw [priv_instr_elab]
  simp only [show ¬((5 : Nat) = 4) by omega,
    ↓reduceIte]

theorem priv_instr_at6 : (elaborateText p_priv).instr 6 = some (.const 9 2) := by
  rw [priv_instr_elab]
  simp only [show ¬((6 : Nat) = 4) by omega, show ¬((6 : Nat) = 5) by omega,
    ↓reduceIte]

theorem priv_instr_at7 : (elaborateText p_priv).instr 7 = some (.ask 7) := by
  rw [priv_instr_elab]
  simp only [show ¬((7 : Nat) = 4) by omega, show ¬((7 : Nat) = 5) by omega, show ¬((7 : Nat) = 6) by omega,
    ↓reduceIte]

theorem priv_instr_at8 : (elaborateText p_priv).instr 8 = some (.take 1 7) := by
  rw [priv_instr_elab]
  simp only [show ¬((8 : Nat) = 4) by omega, show ¬((8 : Nat) = 5) by omega, show ¬((8 : Nat) = 6) by omega,
      show ¬((8 : Nat) = 7) by omega,
    ↓reduceIte]

theorem priv_instr_at9 : (elaborateText p_priv).instr 9 = some (.msgPayload 2 1) := by
  rw [priv_instr_elab]
  simp only [show ¬((9 : Nat) = 4) by omega, show ¬((9 : Nat) = 5) by omega, show ¬((9 : Nat) = 6) by omega,
      show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega,
    ↓reduceIte]

theorem priv_instr_at10 : (elaborateText p_priv).instr 10 = some (.ask 8) := by
  rw [priv_instr_elab]
  simp only [show ¬((10 : Nat) = 4) by omega, show ¬((10 : Nat) = 5) by omega, show ¬((10 : Nat) = 6) by omega,
      show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega, show ¬((10 : Nat) = 9) by omega,
    ↓reduceIte]

theorem priv_instr_at11 : (elaborateText p_priv).instr 11 = some (.take 1 8) := by
  rw [priv_instr_elab]
  simp only [show ¬((11 : Nat) = 4) by omega, show ¬((11 : Nat) = 5) by omega, show ¬((11 : Nat) = 6) by omega,
      show ¬((11 : Nat) = 7) by omega, show ¬((11 : Nat) = 8) by omega, show ¬((11 : Nat) = 9) by omega,
      show ¬((11 : Nat) = 10) by omega,
    ↓reduceIte]

theorem priv_instr_at12 : (elaborateText p_priv).instr 12 = some (.msgPayload 3 1) := by
  rw [priv_instr_elab]
  simp only [show ¬((12 : Nat) = 4) by omega, show ¬((12 : Nat) = 5) by omega, show ¬((12 : Nat) = 6) by omega,
      show ¬((12 : Nat) = 7) by omega, show ¬((12 : Nat) = 8) by omega, show ¬((12 : Nat) = 9) by omega,
      show ¬((12 : Nat) = 10) by omega, show ¬((12 : Nat) = 11) by omega,
    ↓reduceIte]

theorem priv_instr_at13 : (elaborateText p_priv).instr 13 = some (.ask 9) := by
  rw [priv_instr_elab]
  simp only [show ¬((13 : Nat) = 4) by omega, show ¬((13 : Nat) = 5) by omega, show ¬((13 : Nat) = 6) by omega,
      show ¬((13 : Nat) = 7) by omega, show ¬((13 : Nat) = 8) by omega, show ¬((13 : Nat) = 9) by omega,
      show ¬((13 : Nat) = 10) by omega, show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega,
    ↓reduceIte]

end Gabbro.Core.Goal.M1
