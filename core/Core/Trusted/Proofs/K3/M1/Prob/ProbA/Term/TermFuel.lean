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
  if (u.ctl 0).pc = pTermD.length then 0
  else if (u.ctl 0).pc = pTermD.length + 1 then 63
  else if (u.ctl 0).pc = pTermD.length + 2 then 62
  else if (u.ctl 0).pc = pTermD.length + 3 then 61
  else if (u.ctl 0).pc = pTermD.length + 4 then 60 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = pTermD.length + 5 then 59 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = pTermD.length + 6 then 58 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = pTermD.length + 7 then 57 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = pTermD.length + 8 then 2 + 6 * (10 - (u.ctl 0).reg 3)
  else if (u.ctl 0).pc = pTermD.length + 9 then 1 + 6 * (10 - (u.ctl 0).reg 3)
  else 0

theorem termFuel_pc3 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length) : termFuel u = 0 := by
  simp only [termFuel, hpc, ↓reduceIte]

theorem termFuel_pc4 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length + 1) : termFuel u = 63 := by
  simp only [termFuel, hpc, show ¬(pTermD.length + 1 = pTermD.length) by omega, ↓reduceIte]

theorem termFuel_pc5 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length + 2) : termFuel u = 62 := by
  simp only [termFuel, hpc, show ¬(pTermD.length + 2 = pTermD.length) by omega,
    show ¬(pTermD.length + 2 = pTermD.length + 1) by omega, ↓reduceIte]

theorem termFuel_pc6 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length + 3) : termFuel u = 61 := by
  simp only [termFuel, hpc, show ¬(pTermD.length + 3 = pTermD.length) by omega,
    show ¬(pTermD.length + 3 = pTermD.length + 1) by omega,
    show ¬(pTermD.length + 3 = pTermD.length + 2) by omega, ↓reduceIte]

theorem termFuel_pc7 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length + 4) :
    termFuel u = 60 - 6 * (u.ctl 0).reg 3 := by
  simp only [termFuel, hpc, show ¬(pTermD.length + 4 = pTermD.length) by omega,
    show ¬(pTermD.length + 4 = pTermD.length + 1) by omega, show ¬(pTermD.length + 4 = pTermD.length + 2) by omega,
    show ¬(pTermD.length + 4 = pTermD.length + 3) by omega, ↓reduceIte]

theorem termFuel_pc8 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length + 5) :
    termFuel u = 59 - 6 * (u.ctl 0).reg 3 := by
  simp only [termFuel, hpc, show ¬(pTermD.length + 5 = pTermD.length) by omega,
    show ¬(pTermD.length + 5 = pTermD.length + 1) by omega, show ¬(pTermD.length + 5 = pTermD.length + 2) by omega,
    show ¬(pTermD.length + 5 = pTermD.length + 3) by omega,
    show ¬(pTermD.length + 5 = pTermD.length + 4) by omega, ↓reduceIte]

theorem termFuel_pc9 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length + 6) :
    termFuel u = 58 - 6 * (u.ctl 0).reg 3 := by
  simp only [termFuel, hpc, show ¬(pTermD.length + 6 = pTermD.length) by omega,
    show ¬(pTermD.length + 6 = pTermD.length + 1) by omega, show ¬(pTermD.length + 6 = pTermD.length + 2) by omega,
    show ¬(pTermD.length + 6 = pTermD.length + 3) by omega, show ¬(pTermD.length + 6 = pTermD.length + 4) by omega,
    show ¬(pTermD.length + 6 = pTermD.length + 5) by omega, ↓reduceIte]

theorem termFuel_pc10 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length + 7) :
    termFuel u = 57 - 6 * (u.ctl 0).reg 3 := by
  simp only [termFuel, hpc, show ¬(pTermD.length + 7 = pTermD.length) by omega,
    show ¬(pTermD.length + 7 = pTermD.length + 1) by omega, show ¬(pTermD.length + 7 = pTermD.length + 2) by omega,
    show ¬(pTermD.length + 7 = pTermD.length + 3) by omega, show ¬(pTermD.length + 7 = pTermD.length + 4) by omega,
    show ¬(pTermD.length + 7 = pTermD.length + 5) by omega,
    show ¬(pTermD.length + 7 = pTermD.length + 6) by omega, ↓reduceIte]

theorem termFuel_pc11 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length + 8) :
    termFuel u = 2 + 6 * (10 - (u.ctl 0).reg 3) := by
  simp only [termFuel, hpc, show ¬(pTermD.length + 8 = pTermD.length) by omega,
    show ¬(pTermD.length + 8 = pTermD.length + 1) by omega, show ¬(pTermD.length + 8 = pTermD.length + 2) by omega,
    show ¬(pTermD.length + 8 = pTermD.length + 3) by omega, show ¬(pTermD.length + 8 = pTermD.length + 4) by omega,
    show ¬(pTermD.length + 8 = pTermD.length + 5) by omega, show ¬(pTermD.length + 8 = pTermD.length + 6) by omega,
    show ¬(pTermD.length + 8 = pTermD.length + 7) by omega, ↓reduceIte]

theorem termFuel_pc12 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length + 9) :
    termFuel u = 1 + 6 * (10 - (u.ctl 0).reg 3) := by
  simp only [termFuel, hpc, show ¬(pTermD.length + 9 = pTermD.length) by omega,
    show ¬(pTermD.length + 9 = pTermD.length + 1) by omega, show ¬(pTermD.length + 9 = pTermD.length + 2) by omega,
    show ¬(pTermD.length + 9 = pTermD.length + 3) by omega, show ¬(pTermD.length + 9 = pTermD.length + 4) by omega,
    show ¬(pTermD.length + 9 = pTermD.length + 5) by omega, show ¬(pTermD.length + 9 = pTermD.length + 6) by omega,
    show ¬(pTermD.length + 9 = pTermD.length + 7) by omega,
    show ¬(pTermD.length + 9 = pTermD.length + 8) by omega, ↓reduceIte]

theorem termFuel_pc13 {u : CSys} (hpc : (u.ctl 0).pc = pTermD.length + 10) : termFuel u = 0 := by
  simp only [termFuel, hpc, show ¬(pTermD.length + 10 = pTermD.length) by omega,
    show ¬(pTermD.length + 10 = pTermD.length + 1) by omega, show ¬(pTermD.length + 10 = pTermD.length + 2) by omega,
    show ¬(pTermD.length + 10 = pTermD.length + 3) by omega, show ¬(pTermD.length + 10 = pTermD.length + 4) by omega,
    show ¬(pTermD.length + 10 = pTermD.length + 5) by omega, show ¬(pTermD.length + 10 = pTermD.length + 6) by omega,
    show ¬(pTermD.length + 10 = pTermD.length + 7) by omega, show ¬(pTermD.length + 10 = pTermD.length + 8) by omega,
    show ¬(pTermD.length + 10 = pTermD.length + 9) by omega, ↓reduceIte]

end Gabbro.Core.Goal.M1
