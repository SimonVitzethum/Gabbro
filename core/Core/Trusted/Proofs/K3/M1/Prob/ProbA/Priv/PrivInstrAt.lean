module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInstr

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The instruction at each address of `p_priv` from `20` to `35` (and `10` to
  `19`), read off `priv_instr_elab` at numerals.
-/

theorem priv_instr_at14 : (elaborateText p_priv).instr 20 = some (.take 1 9) := by
  rw [priv_instr_elab]
  simp only [show ¬((20 : Nat) = 10) by omega, show ¬((20 : Nat) = 11) by omega, show ¬((20 : Nat) = 12) by omega,
      show ¬((20 : Nat) = 13) by omega, show ¬((20 : Nat) = 14) by omega, show ¬((20 : Nat) = 15) by omega,
      show ¬((20 : Nat) = 16) by omega, show ¬((20 : Nat) = 17) by omega, show ¬((20 : Nat) = 18) by omega,
      show ¬((20 : Nat) = 19) by omega,
    ↓reduceIte]

theorem priv_instr_at15 : (elaborateText p_priv).instr 21 = some (.msgPayload 4 1) := by
  rw [priv_instr_elab]
  simp only [show ¬((21 : Nat) = 10) by omega, show ¬((21 : Nat) = 11) by omega, show ¬((21 : Nat) = 12) by omega,
      show ¬((21 : Nat) = 13) by omega, show ¬((21 : Nat) = 14) by omega, show ¬((21 : Nat) = 15) by omega,
      show ¬((21 : Nat) = 16) by omega, show ¬((21 : Nat) = 17) by omega, show ¬((21 : Nat) = 18) by omega,
      show ¬((21 : Nat) = 19) by omega, show ¬((21 : Nat) = 20) by omega,
    ↓reduceIte]

theorem priv_instr_at16 : (elaborateText p_priv).instr 22 = some (.arith .land 5 2 8) := by
  rw [priv_instr_elab]
  simp only [show ¬((22 : Nat) = 10) by omega, show ¬((22 : Nat) = 11) by omega, show ¬((22 : Nat) = 12) by omega,
      show ¬((22 : Nat) = 13) by omega, show ¬((22 : Nat) = 14) by omega, show ¬((22 : Nat) = 15) by omega,
      show ¬((22 : Nat) = 16) by omega, show ¬((22 : Nat) = 17) by omega, show ¬((22 : Nat) = 18) by omega,
      show ¬((22 : Nat) = 19) by omega, show ¬((22 : Nat) = 20) by omega, show ¬((22 : Nat) = 21) by omega,
    ↓reduceIte]

theorem priv_instr_at17 : (elaborateText p_priv).instr 23 = some (.arith .lor 5 5 4) := by
  rw [priv_instr_elab]
  simp only [show ¬((23 : Nat) = 10) by omega, show ¬((23 : Nat) = 11) by omega, show ¬((23 : Nat) = 12) by omega,
      show ¬((23 : Nat) = 13) by omega, show ¬((23 : Nat) = 14) by omega, show ¬((23 : Nat) = 15) by omega,
      show ¬((23 : Nat) = 16) by omega, show ¬((23 : Nat) = 17) by omega, show ¬((23 : Nat) = 18) by omega,
      show ¬((23 : Nat) = 19) by omega, show ¬((23 : Nat) = 20) by omega, show ¬((23 : Nat) = 21) by omega,
      show ¬((23 : Nat) = 22) by omega,
    ↓reduceIte]

theorem priv_instr_at18 : (elaborateText p_priv).instr 24 = some (.arith .land 6 3 5) := by
  rw [priv_instr_elab]
  simp only [show ¬((24 : Nat) = 10) by omega, show ¬((24 : Nat) = 11) by omega, show ¬((24 : Nat) = 12) by omega,
      show ¬((24 : Nat) = 13) by omega, show ¬((24 : Nat) = 14) by omega, show ¬((24 : Nat) = 15) by omega,
      show ¬((24 : Nat) = 16) by omega, show ¬((24 : Nat) = 17) by omega, show ¬((24 : Nat) = 18) by omega,
      show ¬((24 : Nat) = 19) by omega, show ¬((24 : Nat) = 20) by omega, show ¬((24 : Nat) = 21) by omega,
      show ¬((24 : Nat) = 22) by omega, show ¬((24 : Nat) = 23) by omega,
    ↓reduceIte]

theorem priv_instr_at19 : (elaborateText p_priv).instr 25 = some (.const 0 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((25 : Nat) = 10) by omega, show ¬((25 : Nat) = 11) by omega, show ¬((25 : Nat) = 12) by omega,
      show ¬((25 : Nat) = 13) by omega, show ¬((25 : Nat) = 14) by omega, show ¬((25 : Nat) = 15) by omega,
      show ¬((25 : Nat) = 16) by omega, show ¬((25 : Nat) = 17) by omega, show ¬((25 : Nat) = 18) by omega,
      show ¬((25 : Nat) = 19) by omega, show ¬((25 : Nat) = 20) by omega, show ¬((25 : Nat) = 21) by omega,
      show ¬((25 : Nat) = 22) by omega, show ¬((25 : Nat) = 23) by omega, show ¬((25 : Nat) = 24) by omega,
    ↓reduceIte]

theorem priv_instr_at20 : (elaborateText p_priv).instr 26 = some (.const 1 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((26 : Nat) = 10) by omega, show ¬((26 : Nat) = 11) by omega, show ¬((26 : Nat) = 12) by omega,
      show ¬((26 : Nat) = 13) by omega, show ¬((26 : Nat) = 14) by omega, show ¬((26 : Nat) = 15) by omega,
      show ¬((26 : Nat) = 16) by omega, show ¬((26 : Nat) = 17) by omega, show ¬((26 : Nat) = 18) by omega,
      show ¬((26 : Nat) = 19) by omega, show ¬((26 : Nat) = 20) by omega, show ¬((26 : Nat) = 21) by omega,
      show ¬((26 : Nat) = 22) by omega, show ¬((26 : Nat) = 23) by omega, show ¬((26 : Nat) = 24) by omega,
      show ¬((26 : Nat) = 25) by omega,
    ↓reduceIte]

theorem priv_instr_at21 : (elaborateText p_priv).instr 27 = some (.const 5 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((27 : Nat) = 10) by omega, show ¬((27 : Nat) = 11) by omega, show ¬((27 : Nat) = 12) by omega,
      show ¬((27 : Nat) = 13) by omega, show ¬((27 : Nat) = 14) by omega, show ¬((27 : Nat) = 15) by omega,
      show ¬((27 : Nat) = 16) by omega, show ¬((27 : Nat) = 17) by omega, show ¬((27 : Nat) = 18) by omega,
      show ¬((27 : Nat) = 19) by omega, show ¬((27 : Nat) = 20) by omega, show ¬((27 : Nat) = 21) by omega,
      show ¬((27 : Nat) = 22) by omega, show ¬((27 : Nat) = 23) by omega, show ¬((27 : Nat) = 24) by omega,
      show ¬((27 : Nat) = 25) by omega, show ¬((27 : Nat) = 26) by omega,
    ↓reduceIte]

theorem priv_instr_at22 : (elaborateText p_priv).instr 28 = some (.const 2 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((28 : Nat) = 10) by omega, show ¬((28 : Nat) = 11) by omega, show ¬((28 : Nat) = 12) by omega,
      show ¬((28 : Nat) = 13) by omega, show ¬((28 : Nat) = 14) by omega, show ¬((28 : Nat) = 15) by omega,
      show ¬((28 : Nat) = 16) by omega, show ¬((28 : Nat) = 17) by omega, show ¬((28 : Nat) = 18) by omega,
      show ¬((28 : Nat) = 19) by omega, show ¬((28 : Nat) = 20) by omega, show ¬((28 : Nat) = 21) by omega,
      show ¬((28 : Nat) = 22) by omega, show ¬((28 : Nat) = 23) by omega, show ¬((28 : Nat) = 24) by omega,
      show ¬((28 : Nat) = 25) by omega, show ¬((28 : Nat) = 26) by omega, show ¬((28 : Nat) = 27) by omega,
    ↓reduceIte]

theorem priv_instr_at23 : (elaborateText p_priv).instr 29 = some (.const 3 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((29 : Nat) = 10) by omega, show ¬((29 : Nat) = 11) by omega, show ¬((29 : Nat) = 12) by omega,
      show ¬((29 : Nat) = 13) by omega, show ¬((29 : Nat) = 14) by omega, show ¬((29 : Nat) = 15) by omega,
      show ¬((29 : Nat) = 16) by omega, show ¬((29 : Nat) = 17) by omega, show ¬((29 : Nat) = 18) by omega,
      show ¬((29 : Nat) = 19) by omega, show ¬((29 : Nat) = 20) by omega, show ¬((29 : Nat) = 21) by omega,
      show ¬((29 : Nat) = 22) by omega, show ¬((29 : Nat) = 23) by omega, show ¬((29 : Nat) = 24) by omega,
      show ¬((29 : Nat) = 25) by omega, show ¬((29 : Nat) = 26) by omega, show ¬((29 : Nat) = 27) by omega,
      show ¬((29 : Nat) = 28) by omega,
    ↓reduceIte]

theorem priv_instr_at24 : (elaborateText p_priv).instr 30 = some (.const 4 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((30 : Nat) = 10) by omega, show ¬((30 : Nat) = 11) by omega, show ¬((30 : Nat) = 12) by omega,
      show ¬((30 : Nat) = 13) by omega, show ¬((30 : Nat) = 14) by omega, show ¬((30 : Nat) = 15) by omega,
      show ¬((30 : Nat) = 16) by omega, show ¬((30 : Nat) = 17) by omega, show ¬((30 : Nat) = 18) by omega,
      show ¬((30 : Nat) = 19) by omega, show ¬((30 : Nat) = 20) by omega, show ¬((30 : Nat) = 21) by omega,
      show ¬((30 : Nat) = 22) by omega, show ¬((30 : Nat) = 23) by omega, show ¬((30 : Nat) = 24) by omega,
      show ¬((30 : Nat) = 25) by omega, show ¬((30 : Nat) = 26) by omega, show ¬((30 : Nat) = 27) by omega,
      show ¬((30 : Nat) = 28) by omega, show ¬((30 : Nat) = 29) by omega,
    ↓reduceIte]

theorem priv_instr_at25 : (elaborateText p_priv).instr 31 = some (.const 7 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((31 : Nat) = 10) by omega, show ¬((31 : Nat) = 11) by omega, show ¬((31 : Nat) = 12) by omega,
      show ¬((31 : Nat) = 13) by omega, show ¬((31 : Nat) = 14) by omega, show ¬((31 : Nat) = 15) by omega,
      show ¬((31 : Nat) = 16) by omega, show ¬((31 : Nat) = 17) by omega, show ¬((31 : Nat) = 18) by omega,
      show ¬((31 : Nat) = 19) by omega, show ¬((31 : Nat) = 20) by omega, show ¬((31 : Nat) = 21) by omega,
      show ¬((31 : Nat) = 22) by omega, show ¬((31 : Nat) = 23) by omega, show ¬((31 : Nat) = 24) by omega,
      show ¬((31 : Nat) = 25) by omega, show ¬((31 : Nat) = 26) by omega, show ¬((31 : Nat) = 27) by omega,
      show ¬((31 : Nat) = 28) by omega, show ¬((31 : Nat) = 29) by omega, show ¬((31 : Nat) = 30) by omega,
    ↓reduceIte]

theorem priv_instr_at26 : (elaborateText p_priv).instr 32 = some (.const 8 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((32 : Nat) = 10) by omega, show ¬((32 : Nat) = 11) by omega, show ¬((32 : Nat) = 12) by omega,
      show ¬((32 : Nat) = 13) by omega, show ¬((32 : Nat) = 14) by omega, show ¬((32 : Nat) = 15) by omega,
      show ¬((32 : Nat) = 16) by omega, show ¬((32 : Nat) = 17) by omega, show ¬((32 : Nat) = 18) by omega,
      show ¬((32 : Nat) = 19) by omega, show ¬((32 : Nat) = 20) by omega, show ¬((32 : Nat) = 21) by omega,
      show ¬((32 : Nat) = 22) by omega, show ¬((32 : Nat) = 23) by omega, show ¬((32 : Nat) = 24) by omega,
      show ¬((32 : Nat) = 25) by omega, show ¬((32 : Nat) = 26) by omega, show ¬((32 : Nat) = 27) by omega,
      show ¬((32 : Nat) = 28) by omega, show ¬((32 : Nat) = 29) by omega, show ¬((32 : Nat) = 30) by omega,
      show ¬((32 : Nat) = 31) by omega,
    ↓reduceIte]

theorem priv_instr_at27 : (elaborateText p_priv).instr 33 = some (.const 9 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((33 : Nat) = 10) by omega, show ¬((33 : Nat) = 11) by omega, show ¬((33 : Nat) = 12) by omega,
      show ¬((33 : Nat) = 13) by omega, show ¬((33 : Nat) = 14) by omega, show ¬((33 : Nat) = 15) by omega,
      show ¬((33 : Nat) = 16) by omega, show ¬((33 : Nat) = 17) by omega, show ¬((33 : Nat) = 18) by omega,
      show ¬((33 : Nat) = 19) by omega, show ¬((33 : Nat) = 20) by omega, show ¬((33 : Nat) = 21) by omega,
      show ¬((33 : Nat) = 22) by omega, show ¬((33 : Nat) = 23) by omega, show ¬((33 : Nat) = 24) by omega,
      show ¬((33 : Nat) = 25) by omega, show ¬((33 : Nat) = 26) by omega, show ¬((33 : Nat) = 27) by omega,
      show ¬((33 : Nat) = 28) by omega, show ¬((33 : Nat) = 29) by omega, show ¬((33 : Nat) = 30) by omega,
      show ¬((33 : Nat) = 31) by omega, show ¬((33 : Nat) = 32) by omega,
    ↓reduceIte]

theorem priv_instr_at28 : (elaborateText p_priv).instr 34 = some (.send 0 6 0 0 false none) := by
  rw [priv_instr_elab]
  simp only [show ¬((34 : Nat) = 10) by omega, show ¬((34 : Nat) = 11) by omega, show ¬((34 : Nat) = 12) by omega,
      show ¬((34 : Nat) = 13) by omega, show ¬((34 : Nat) = 14) by omega, show ¬((34 : Nat) = 15) by omega,
      show ¬((34 : Nat) = 16) by omega, show ¬((34 : Nat) = 17) by omega, show ¬((34 : Nat) = 18) by omega,
      show ¬((34 : Nat) = 19) by omega, show ¬((34 : Nat) = 20) by omega, show ¬((34 : Nat) = 21) by omega,
      show ¬((34 : Nat) = 22) by omega, show ¬((34 : Nat) = 23) by omega, show ¬((34 : Nat) = 24) by omega,
      show ¬((34 : Nat) = 25) by omega, show ¬((34 : Nat) = 26) by omega, show ¬((34 : Nat) = 27) by omega,
      show ¬((34 : Nat) = 28) by omega, show ¬((34 : Nat) = 29) by omega, show ¬((34 : Nat) = 30) by omega,
      show ¬((34 : Nat) = 31) by omega, show ¬((34 : Nat) = 32) by omega, show ¬((34 : Nat) = 33) by omega,
    ↓reduceIte]

theorem priv_instr_at29 : (elaborateText p_priv).instr 35 = some (.stop) := by
  rw [priv_instr_elab]
  simp only [show ¬((35 : Nat) = 10) by omega, show ¬((35 : Nat) = 11) by omega, show ¬((35 : Nat) = 12) by omega,
      show ¬((35 : Nat) = 13) by omega, show ¬((35 : Nat) = 14) by omega, show ¬((35 : Nat) = 15) by omega,
      show ¬((35 : Nat) = 16) by omega, show ¬((35 : Nat) = 17) by omega, show ¬((35 : Nat) = 18) by omega,
      show ¬((35 : Nat) = 19) by omega, show ¬((35 : Nat) = 20) by omega, show ¬((35 : Nat) = 21) by omega,
      show ¬((35 : Nat) = 22) by omega, show ¬((35 : Nat) = 23) by omega, show ¬((35 : Nat) = 24) by omega,
      show ¬((35 : Nat) = 25) by omega, show ¬((35 : Nat) = 26) by omega, show ¬((35 : Nat) = 27) by omega,
      show ¬((35 : Nat) = 28) by omega, show ¬((35 : Nat) = 29) by omega, show ¬((35 : Nat) = 30) by omega,
      show ¬((35 : Nat) = 31) by omega, show ¬((35 : Nat) = 32) by omega, show ¬((35 : Nat) = 33) by omega,
      show ¬((35 : Nat) = 34) by omega,
    ↓reduceIte]


theorem priv_instr_at4 : (elaborateText p_priv).instr 10 = some (.const 7 0) := by
  rw [priv_instr_elab]
  simp only [↓reduceIte]

theorem priv_instr_at5 : (elaborateText p_priv).instr 11 = some (.const 8 1) := by
  rw [priv_instr_elab]
  simp only [show ¬((11 : Nat) = 10) by omega,
    ↓reduceIte]

theorem priv_instr_at6 : (elaborateText p_priv).instr 12 = some (.const 9 2) := by
  rw [priv_instr_elab]
  simp only [show ¬((12 : Nat) = 10) by omega, show ¬((12 : Nat) = 11) by omega,
    ↓reduceIte]

theorem priv_instr_at7 : (elaborateText p_priv).instr 13 = some (.ask 7) := by
  rw [priv_instr_elab]
  simp only [show ¬((13 : Nat) = 10) by omega, show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega,
    ↓reduceIte]

theorem priv_instr_at8 : (elaborateText p_priv).instr 14 = some (.take 1 7) := by
  rw [priv_instr_elab]
  simp only [show ¬((14 : Nat) = 10) by omega, show ¬((14 : Nat) = 11) by omega, show ¬((14 : Nat) = 12) by omega,
      show ¬((14 : Nat) = 13) by omega,
    ↓reduceIte]

theorem priv_instr_at9 : (elaborateText p_priv).instr 15 = some (.msgPayload 2 1) := by
  rw [priv_instr_elab]
  simp only [show ¬((15 : Nat) = 10) by omega, show ¬((15 : Nat) = 11) by omega, show ¬((15 : Nat) = 12) by omega,
      show ¬((15 : Nat) = 13) by omega, show ¬((15 : Nat) = 14) by omega,
    ↓reduceIte]

theorem priv_instr_at10 : (elaborateText p_priv).instr 16 = some (.ask 8) := by
  rw [priv_instr_elab]
  simp only [show ¬((16 : Nat) = 10) by omega, show ¬((16 : Nat) = 11) by omega, show ¬((16 : Nat) = 12) by omega,
      show ¬((16 : Nat) = 13) by omega, show ¬((16 : Nat) = 14) by omega, show ¬((16 : Nat) = 15) by omega,
    ↓reduceIte]

theorem priv_instr_at11 : (elaborateText p_priv).instr 17 = some (.take 1 8) := by
  rw [priv_instr_elab]
  simp only [show ¬((17 : Nat) = 10) by omega, show ¬((17 : Nat) = 11) by omega, show ¬((17 : Nat) = 12) by omega,
      show ¬((17 : Nat) = 13) by omega, show ¬((17 : Nat) = 14) by omega, show ¬((17 : Nat) = 15) by omega,
      show ¬((17 : Nat) = 16) by omega,
    ↓reduceIte]

theorem priv_instr_at12 : (elaborateText p_priv).instr 18 = some (.msgPayload 3 1) := by
  rw [priv_instr_elab]
  simp only [show ¬((18 : Nat) = 10) by omega, show ¬((18 : Nat) = 11) by omega, show ¬((18 : Nat) = 12) by omega,
      show ¬((18 : Nat) = 13) by omega, show ¬((18 : Nat) = 14) by omega, show ¬((18 : Nat) = 15) by omega,
      show ¬((18 : Nat) = 16) by omega, show ¬((18 : Nat) = 17) by omega,
    ↓reduceIte]

theorem priv_instr_at13 : (elaborateText p_priv).instr 19 = some (.ask 9) := by
  rw [priv_instr_elab]
  simp only [show ¬((19 : Nat) = 10) by omega, show ¬((19 : Nat) = 11) by omega, show ¬((19 : Nat) = 12) by omega,
      show ¬((19 : Nat) = 13) by omega, show ¬((19 : Nat) = 14) by omega, show ¬((19 : Nat) = 15) by omega,
      show ¬((19 : Nat) = 16) by omega, show ¬((19 : Nat) = 17) by omega, show ¬((19 : Nat) = 18) by omega,
    ↓reduceIte]

end Gabbro.Core.Goal.M1
