module

public import Core.Trusted.Proofs.K3.M1.ProbA.Term.TermInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The remaining acting steps of a state of p_term, by address and loop
  counter.
-/

/-- The maximum number of further acting steps from a state of `p_term`. -/
def termRem (u : CSys) : Nat :=
  if u.ref.ended 0 then 0
  else if (u.ctl 0).pc = 3 then 65
  else if (u.ctl 0).pc = 4 then 64
  else if (u.ctl 0).pc = 5 then 63
  else if (u.ctl 0).pc = 6 then 62
  else if (u.ctl 0).pc = 7 then 61 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = 8 then 60 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = 9 then 59 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = 10 then 58 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = 11 then 3 + 6 * (10 - (u.ctl 0).reg 3)
  else if (u.ctl 0).pc = 12 then 2 + 6 * (10 - (u.ctl 0).reg 3)
  else if (u.ctl 0).pc = 13 then 1
  else 65

theorem termRem_ended {u : CSys} (hend : u.ref.ended 0 = true) : termRem u = 0 := by
  simp only [termRem, hend, ↓reduceIte]

theorem termRem_pc3 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 3) :
    termRem u = 65 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true, ↓reduceIte]

theorem termRem_pc4 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 4) :
    termRem u = 64 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((4 : Nat) = 3) by omega, ↓reduceIte]

theorem termRem_pc5 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 5) :
    termRem u = 63 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((5 : Nat) = 3) by omega, show ¬((5 : Nat) = 4) by omega, ↓reduceIte]

theorem termRem_pc6 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 6) :
    termRem u = 62 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((6 : Nat) = 3) by omega, show ¬((6 : Nat) = 4) by omega,
    show ¬((6 : Nat) = 5) by omega, ↓reduceIte]

theorem termRem_pc7 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 7) :
    termRem u = 61 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((7 : Nat) = 3) by omega, show ¬((7 : Nat) = 4) by omega,
    show ¬((7 : Nat) = 5) by omega, show ¬((7 : Nat) = 6) by omega, ↓reduceIte]

theorem termRem_pc8 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 8) :
    termRem u = 60 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((8 : Nat) = 3) by omega, show ¬((8 : Nat) = 4) by omega,
    show ¬((8 : Nat) = 5) by omega, show ¬((8 : Nat) = 6) by omega,
    show ¬((8 : Nat) = 7) by omega, ↓reduceIte]

theorem termRem_pc9 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 9) :
    termRem u = 59 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((9 : Nat) = 3) by omega, show ¬((9 : Nat) = 4) by omega,
    show ¬((9 : Nat) = 5) by omega, show ¬((9 : Nat) = 6) by omega,
    show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega, ↓reduceIte]

theorem termRem_pc10 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 10) :
    termRem u = 58 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((10 : Nat) = 3) by omega, show ¬((10 : Nat) = 4) by omega,
    show ¬((10 : Nat) = 5) by omega, show ¬((10 : Nat) = 6) by omega,
    show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega,
    show ¬((10 : Nat) = 9) by omega, ↓reduceIte]

theorem termRem_pc11 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 11) :
    termRem u = 3 + 6 * (10 - (u.ctl 0).reg 3) := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((11 : Nat) = 3) by omega, show ¬((11 : Nat) = 4) by omega,
    show ¬((11 : Nat) = 5) by omega, show ¬((11 : Nat) = 6) by omega,
    show ¬((11 : Nat) = 7) by omega, show ¬((11 : Nat) = 8) by omega,
    show ¬((11 : Nat) = 9) by omega, show ¬((11 : Nat) = 10) by omega, ↓reduceIte]

theorem termRem_pc12 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 12) :
    termRem u = 2 + 6 * (10 - (u.ctl 0).reg 3) := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((12 : Nat) = 3) by omega, show ¬((12 : Nat) = 4) by omega,
    show ¬((12 : Nat) = 5) by omega, show ¬((12 : Nat) = 6) by omega,
    show ¬((12 : Nat) = 7) by omega, show ¬((12 : Nat) = 8) by omega,
    show ¬((12 : Nat) = 9) by omega, show ¬((12 : Nat) = 10) by omega,
    show ¬((12 : Nat) = 11) by omega, ↓reduceIte]

theorem termRem_pc13 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 13) :
    termRem u = 1 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((13 : Nat) = 3) by omega, show ¬((13 : Nat) = 4) by omega,
    show ¬((13 : Nat) = 5) by omega, show ¬((13 : Nat) = 6) by omega,
    show ¬((13 : Nat) = 7) by omega, show ¬((13 : Nat) = 8) by omega,
    show ¬((13 : Nat) = 9) by omega, show ¬((13 : Nat) = 10) by omega,
    show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega, ↓reduceIte]

end Gabbro.Core.Goal.M1
