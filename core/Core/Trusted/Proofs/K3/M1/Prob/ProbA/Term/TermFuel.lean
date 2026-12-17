module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.TermInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The fuel of an invariant state of `p_term`: acting steps to the
  synchronising stop step, by address and loop counter. At the ask the
  acting step itself synchronises, and at the stop address the acting step
  ends the context.
-/

/-- The fuel of a state of `p_term`. -/
def termFuel (u : CSys) : Nat :=
  match (u.ctl 0).pc with
  | 7 => 0
  | 8 => 63
  | 9 => 62
  | 10 => 61
  | 11 => 60 - 6 * (u.ctl 0).reg 3
  | 12 => 59 - 6 * (u.ctl 0).reg 3
  | 13 => 58 - 6 * (u.ctl 0).reg 3
  | 14 => 57 - 6 * (u.ctl 0).reg 3
  | 15 => 2 + 6 * (10 - (u.ctl 0).reg 3)
  | 16 => 1 + 6 * (10 - (u.ctl 0).reg 3)
  | _ => 0

theorem termFuel_pc3 {u : CSys} (hpc : (u.ctl 0).pc = 7) : termFuel u = 0 := by
  simp only [termFuel, hpc, ↓reduceIte]

theorem termFuel_pc4 {u : CSys} (hpc : (u.ctl 0).pc = 8) : termFuel u = 63 := by
  simp only [termFuel, hpc, show ¬((8 : Nat) = 7) by omega, ↓reduceIte]

theorem termFuel_pc5 {u : CSys} (hpc : (u.ctl 0).pc = 9) : termFuel u = 62 := by
  simp only [termFuel, hpc, show ¬((9 : Nat) = 7) by omega,
    show ¬((9 : Nat) = 8) by omega, ↓reduceIte]

theorem termFuel_pc6 {u : CSys} (hpc : (u.ctl 0).pc = 10) : termFuel u = 61 := by
  simp only [termFuel, hpc, show ¬((10 : Nat) = 7) by omega,
    show ¬((10 : Nat) = 8) by omega, show ¬((10 : Nat) = 9) by omega, ↓reduceIte]

theorem termFuel_pc7 {u : CSys} (hpc : (u.ctl 0).pc = 11) :
    termFuel u = 60 - 6 * (u.ctl 0).reg 3 := by
  simp only [termFuel, hpc, show ¬((11 : Nat) = 7) by omega,
    show ¬((11 : Nat) = 8) by omega, show ¬((11 : Nat) = 9) by omega,
    show ¬((11 : Nat) = 10) by omega, ↓reduceIte]

theorem termFuel_pc8 {u : CSys} (hpc : (u.ctl 0).pc = 12) :
    termFuel u = 59 - 6 * (u.ctl 0).reg 3 := by
  simp only [termFuel, hpc, show ¬((12 : Nat) = 7) by omega,
    show ¬((12 : Nat) = 8) by omega, show ¬((12 : Nat) = 9) by omega,
    show ¬((12 : Nat) = 10) by omega, show ¬((12 : Nat) = 11) by omega, ↓reduceIte]

theorem termFuel_pc9 {u : CSys} (hpc : (u.ctl 0).pc = 13) :
    termFuel u = 58 - 6 * (u.ctl 0).reg 3 := by
  simp only [termFuel, hpc, show ¬((13 : Nat) = 7) by omega,
    show ¬((13 : Nat) = 8) by omega, show ¬((13 : Nat) = 9) by omega,
    show ¬((13 : Nat) = 10) by omega, show ¬((13 : Nat) = 11) by omega,
    show ¬((13 : Nat) = 12) by omega, ↓reduceIte]

theorem termFuel_pc10 {u : CSys} (hpc : (u.ctl 0).pc = 14) :
    termFuel u = 57 - 6 * (u.ctl 0).reg 3 := by
  simp only [termFuel, hpc, show ¬((14 : Nat) = 7) by omega,
    show ¬((14 : Nat) = 8) by omega, show ¬((14 : Nat) = 9) by omega,
    show ¬((14 : Nat) = 10) by omega, show ¬((14 : Nat) = 11) by omega,
    show ¬((14 : Nat) = 12) by omega, show ¬((14 : Nat) = 13) by omega, ↓reduceIte]

theorem termFuel_pc11 {u : CSys} (hpc : (u.ctl 0).pc = 15) :
    termFuel u = 2 + 6 * (10 - (u.ctl 0).reg 3) := by
  simp only [termFuel, hpc, show ¬((15 : Nat) = 7) by omega,
    show ¬((15 : Nat) = 8) by omega, show ¬((15 : Nat) = 9) by omega,
    show ¬((15 : Nat) = 10) by omega, show ¬((15 : Nat) = 11) by omega,
    show ¬((15 : Nat) = 12) by omega, show ¬((15 : Nat) = 13) by omega,
    show ¬((15 : Nat) = 14) by omega, ↓reduceIte]

theorem termFuel_pc12 {u : CSys} (hpc : (u.ctl 0).pc = 16) :
    termFuel u = 1 + 6 * (10 - (u.ctl 0).reg 3) := by
  simp only [termFuel, hpc, show ¬((16 : Nat) = 7) by omega,
    show ¬((16 : Nat) = 8) by omega, show ¬((16 : Nat) = 9) by omega,
    show ¬((16 : Nat) = 10) by omega, show ¬((16 : Nat) = 11) by omega,
    show ¬((16 : Nat) = 12) by omega, show ¬((16 : Nat) = 13) by omega,
    show ¬((16 : Nat) = 14) by omega, show ¬((16 : Nat) = 15) by omega, ↓reduceIte]

theorem termFuel_pc13 {u : CSys} (hpc : (u.ctl 0).pc = 17) : termFuel u = 0 := by
  simp only [termFuel, hpc, show ¬((17 : Nat) = 7) by omega,
    show ¬((17 : Nat) = 8) by omega, show ¬((17 : Nat) = 9) by omega,
    show ¬((17 : Nat) = 10) by omega, show ¬((17 : Nat) = 11) by omega,
    show ¬((17 : Nat) = 12) by omega, show ¬((17 : Nat) = 13) by omega,
    show ¬((17 : Nat) = 14) by omega, show ¬((17 : Nat) = 15) by omega,
    show ¬((17 : Nat) = 16) by omega, ↓reduceIte]

end Gabbro.Core.Goal.M1
