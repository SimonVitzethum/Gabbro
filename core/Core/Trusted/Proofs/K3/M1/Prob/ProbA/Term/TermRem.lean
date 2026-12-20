module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.TermInv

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
  else if (u.ctl 0).pc = pTermD.length then 65
  else if (u.ctl 0).pc = pTermD.length + 1 then 64
  else if (u.ctl 0).pc = pTermD.length + 2 then 63
  else if (u.ctl 0).pc = pTermD.length + 3 then 62
  else if (u.ctl 0).pc = pTermD.length + 4 then 61 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = pTermD.length + 5 then 60 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = pTermD.length + 6 then 59 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = pTermD.length + 7 then 58 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = pTermD.length + 8 then 3 + 6 * (10 - (u.ctl 0).reg 3)
  else if (u.ctl 0).pc = pTermD.length + 9 then 2 + 6 * (10 - (u.ctl 0).reg 3)
  else if (u.ctl 0).pc = pTermD.length + 10 then 1
  else 65

theorem termRem_ended {u : CSys} (hend : u.ref.ended 0 = true) : termRem u = 0 := by
  simp only [termRem, hend, ↓reduceIte]

theorem termRem_pc3 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length) :
    termRem u = 65 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true, ↓reduceIte]

theorem termRem_pc4 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length + 1) :
    termRem u = 64 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬(pTermD.length + 1 = pTermD.length) by omega, ↓reduceIte]

theorem termRem_pc5 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length + 2) :
    termRem u = 63 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬(pTermD.length + 2 = pTermD.length) by omega,
    show ¬(pTermD.length + 2 = pTermD.length + 1) by omega, ↓reduceIte]

theorem termRem_pc6 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length + 3) :
    termRem u = 62 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬(pTermD.length + 3 = pTermD.length) by omega, show ¬(pTermD.length + 3 = pTermD.length + 1) by omega,
    show ¬(pTermD.length + 3 = pTermD.length + 2) by omega, ↓reduceIte]

theorem termRem_pc7 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length + 4) :
    termRem u = 61 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬(pTermD.length + 4 = pTermD.length) by omega, show ¬(pTermD.length + 4 = pTermD.length + 1) by omega,
    show ¬(pTermD.length + 4 = pTermD.length + 2) by omega,
    show ¬(pTermD.length + 4 = pTermD.length + 3) by omega, ↓reduceIte]

theorem termRem_pc8 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length + 5) :
    termRem u = 60 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬(pTermD.length + 5 = pTermD.length) by omega, show ¬(pTermD.length + 5 = pTermD.length + 1) by omega,
    show ¬(pTermD.length + 5 = pTermD.length + 2) by omega, show ¬(pTermD.length + 5 = pTermD.length + 3) by omega,
    show ¬(pTermD.length + 5 = pTermD.length + 4) by omega, ↓reduceIte]

theorem termRem_pc9 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length + 6) :
    termRem u = 59 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬(pTermD.length + 6 = pTermD.length) by omega, show ¬(pTermD.length + 6 = pTermD.length + 1) by omega,
    show ¬(pTermD.length + 6 = pTermD.length + 2) by omega, show ¬(pTermD.length + 6 = pTermD.length + 3) by omega,
    show ¬(pTermD.length + 6 = pTermD.length + 4) by omega,
    show ¬(pTermD.length + 6 = pTermD.length + 5) by omega, ↓reduceIte]

theorem termRem_pc10 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length + 7) :
    termRem u = 58 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬(pTermD.length + 7 = pTermD.length) by omega, show ¬(pTermD.length + 7 = pTermD.length + 1) by omega,
    show ¬(pTermD.length + 7 = pTermD.length + 2) by omega, show ¬(pTermD.length + 7 = pTermD.length + 3) by omega,
    show ¬(pTermD.length + 7 = pTermD.length + 4) by omega, show ¬(pTermD.length + 7 = pTermD.length + 5) by omega,
    show ¬(pTermD.length + 7 = pTermD.length + 6) by omega, ↓reduceIte]

theorem termRem_pc11 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length + 8) :
    termRem u = 3 + 6 * (10 - (u.ctl 0).reg 3) := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬(pTermD.length + 8 = pTermD.length) by omega, show ¬(pTermD.length + 8 = pTermD.length + 1) by omega,
    show ¬(pTermD.length + 8 = pTermD.length + 2) by omega, show ¬(pTermD.length + 8 = pTermD.length + 3) by omega,
    show ¬(pTermD.length + 8 = pTermD.length + 4) by omega, show ¬(pTermD.length + 8 = pTermD.length + 5) by omega,
    show ¬(pTermD.length + 8 = pTermD.length + 6) by omega,
    show ¬(pTermD.length + 8 = pTermD.length + 7) by omega, ↓reduceIte]

theorem termRem_pc12 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length + 9) :
    termRem u = 2 + 6 * (10 - (u.ctl 0).reg 3) := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬(pTermD.length + 9 = pTermD.length) by omega, show ¬(pTermD.length + 9 = pTermD.length + 1) by omega,
    show ¬(pTermD.length + 9 = pTermD.length + 2) by omega, show ¬(pTermD.length + 9 = pTermD.length + 3) by omega,
    show ¬(pTermD.length + 9 = pTermD.length + 4) by omega, show ¬(pTermD.length + 9 = pTermD.length + 5) by omega,
    show ¬(pTermD.length + 9 = pTermD.length + 6) by omega, show ¬(pTermD.length + 9 = pTermD.length + 7) by omega,
    show ¬(pTermD.length + 9 = pTermD.length + 8) by omega, ↓reduceIte]

theorem termRem_pc13 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = pTermD.length + 10) :
    termRem u = 1 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬(pTermD.length + 10 = pTermD.length) by omega, show ¬(pTermD.length + 10 = pTermD.length + 1) by omega,
    show ¬(pTermD.length + 10 = pTermD.length + 2) by omega, show ¬(pTermD.length + 10 = pTermD.length + 3) by omega,
    show ¬(pTermD.length + 10 = pTermD.length + 4) by omega, show ¬(pTermD.length + 10 = pTermD.length + 5) by omega,
    show ¬(pTermD.length + 10 = pTermD.length + 6) by omega, show ¬(pTermD.length + 10 = pTermD.length + 7) by omega,
    show ¬(pTermD.length + 10 = pTermD.length + 8) by omega,
    show ¬(pTermD.length + 10 = pTermD.length + 9) by omega, ↓reduceIte]

end Gabbro.Core.Goal.M1
