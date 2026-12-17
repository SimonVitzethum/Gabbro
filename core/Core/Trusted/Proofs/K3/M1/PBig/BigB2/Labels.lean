module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Facts

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Labels of allocations by threads of `p_big` over machine B (assignment
  K3-BB1, step 2): every allocation instruction of `p_big` as listed in
  `PBigFacts.instrCases` carries label `0`, the only branch stands at
  `pBigBase + 1` and goes to `pBigBase + 3`, `stop` stands only at the last
  body address, and there is no jump. Hence every cell a thread of `p_big`
  creates has label `0`, which the load, swap and comparison obligations read
  through `Execution.CellLabel`.
-/

/-- The instruction at the last body address of `p_big` is `stop`. -/
theorem pBig_stop_at {M : CodeModel} (F : PBigFacts M) {ins : Instr}
    (hins : (M.code p_big).instr (pBigBase + 109) = some ins) : ins = .stop := by
    rcases F.instrCases (pBigBase + 109) ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> first | exact absurd h1 (by omega) | exact h2

/-- `stop` stands only at the last body address of `p_big`. -/
theorem pBig_stop_unique {M : CodeModel} (F : PBigFacts M) {pc : Nat} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins) (hstop : ins = .stop) :
    pc = pBigBase + 109 := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] at hstop <;> cases hstop <;> exact h1

/-- The only branch of `p_big` stands at `pBigBase + 1` and goes to `pBigBase + 3`. -/
theorem pBig_branch_form {M : CodeModel} (F : PBigFacts M) {pc r k : Nat} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins) (hbranch : ins = .branch r k) :
    pc = pBigBase + 1 ∧ k = pBigBase + 3 := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] at hbranch <;> cases hbranch <;> exact ⟨h1, rfl⟩

/-- Every allocation instruction of `p_big` has label `0`. -/
theorem pBig_alloc_label_instr {M : CodeModel} (F : PBigFacts M) {pc : Nat}
    {k sz lb kd pu : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins)
    (halloc : ins = .alloc k sz lb kd pu ly ex) : lb = 0 := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] at halloc <;> cases halloc <;> rfl

/-- Every page allocation instruction of `p_big` has label `0`. -/
theorem pBig_allocP_label_instr {M : CodeModel} (F : PBigFacts M) {pc : Nat}
    {k st pg lb pu : Nat} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins)
    (halloc : ins = .allocP k st pg lb pu) : lb = 0 := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] at halloc <;> cases halloc <;> rfl

/-- No instruction of `p_big` is a jump. -/
theorem pBig_no_jump {M : CodeModel} (F : PBigFacts M) {pc : Nat} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins) (k : Nat) : ins ≠ .jump k := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] <;> intro hj <;> cases hj


/-- No instruction of `p_big` is a reporting allocation. -/
theorem pBig_no_allocS {M : CodeModel} (F : PBigFacts M) {pc : Nat} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins) {k st sz lb kd pu : Nat}
    {ly : Nat → Option (Nat × Nat)} {ex : Bool} :
    ins ≠ .allocS k st sz lb kd pu ly ex := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      <;> rw [h2] <;> intro h <;> cases h

/-- Every cell a thread of `p_big` creates has label `0`. -/
theorem pBig_thread_alloc_label {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code p_big) hw c t evs →
      pBigBase ≤ t.pc ∧ t.pc ≤ pBigBase + 109 →
      ∀ (p : Nat × Ev) (base size gen owner label purpose d : Nat) (kind : CellKind)
        (ly : Nat → Option (Nat × Nat)),
        p ∈ evs → p.2 = .alloc c base size gen owner label kind purpose d ly →
        label = 0 := by
  intro t evs hth
  induction hth with
  | done t =>
    intro _ p base size gen owner label purpose d kind ly hp0 _
    exact absurd hp0 List.not_mem_nil
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    have hpc109 : t.pc ≠ pBigBase + 109 := by
      intro h109
      have hstop : ins = .stop := pBig_stop_at F (h109 ▸ hins)
      rw [hstop] at hs
      cases hs
    intro htpc p base size gen owner label purpose d kind ly hp0 hp1
    cases hs with
    | @const _ _ =>
      exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @arith _ _ _ _ =>
      exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @jump k0 =>
      exact (pBig_no_jump F hins k0 rfl).elim
    | @branchTaken r0 k0 _ =>
      obtain ⟨_, hk⟩ := pBig_branch_form F hins rfl
      subst hk
      exact ih (show pBigBase ≤ pBigBase + 3 ∧ pBigBase + 3 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @branchNext r0 k0 _ =>
      exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @take _ _ _ _ _ _ _ _ _ =>
      exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @takeNone _ _ _ =>
      exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @hash _ _ _ =>
      exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @msgPresent _ _ =>
      exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @msgPayload _ _ =>
      exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @pick _ _ =>
      exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @flushTiming =>
      exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
        ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    have hpc109 : t.pc ≠ pBigBase + 109 := by
      intro h109
      have hstop : ins = .stop := pBig_stop_at F (h109 ▸ hins)
      rw [hstop] at hem
      cases hem
    intro htpc p base size gen owner label purpose d kind ly hp0 hp1
    cases hem with
    | @alloc _ _ _ _ _ _ _ ba gn ow _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
        exact pBig_alloc_label_instr F hins rfl
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @free _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @load _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @store _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @swap _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @fence _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @send _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @ask _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @grant _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @quarantine _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @revoke _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @erase _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @persist _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @protect _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @spawn _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @join _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @switchDomain _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @clock _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @crypto _ _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @wrap _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @lock _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @lockWait _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih htpc p base size gen owner label purpose d kind ly hp0 hp1
    | @unlock _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @ctEq _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @mark _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @require _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @assert _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @share _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @mac _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @preempt _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih ⟨Nat.le_trans htpc.1 (Nat.le_succ t.pc),
          Nat.succ_le_of_lt (lt_of_le_of_ne htpc.2 hpc109)⟩
          p base size gen owner label purpose d kind ly hp0 hp1
    | @allocFail _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @allocS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
        exact (pBig_no_allocS F hins rfl).elim
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @allocSFail _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @allocP _ _ _ _ _ ba gn ow _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
        exact pBig_allocP_label_instr F hins rfl
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
    | @allocPFail _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0
      rcases hp0 with rfl | hp0
      · cases hp1
      · exact ih (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 109 from
          ⟨by omega, by omega⟩) p base size gen owner label purpose d kind ly hp0 hp1
  | @tick t pd i evs hown htk hu _ ih =>
    intro htpc p base size gen owner label purpose d kind ly hp0 hp1
    simp only [List.mem_cons] at hp0
    rcases hp0 with rfl | hp0
    · cases hp1
    · exact ih htpc p base size gen owner label purpose d kind ly hp0 hp1
  | @touch t pd i evs hown htk _ ih =>
    intro htpc p base size gen owner label purpose d kind ly hp0 hp1
    simp only [List.mem_cons] at hp0
    rcases hp0 with rfl | hp0
    · cases hp1
    · exact ih htpc p base size gen owner label purpose d kind ly hp0 hp1
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro htpc p base size gen owner label purpose d kind ly hp0 hp1
    simp only [List.mem_cons] at hp0
    rcases hp0 with rfl | hp0
    · cases hp1
    · exact ih htpc p base size gen owner label purpose d kind ly hp0 hp1
  | @stop t i evs dm hown hins hdom htail =>
    intro _ p base size gen owner label purpose d kind ly hp0 hp1
    simp only [List.mem_cons] at hp0
    rcases hp0 with rfl | hp0
    · cases hp1
    · rcases htail.1 p hp0 with ⟨m, hm⟩ | hm | ⟨cell, w, hm⟩ <;> exact absurd hp1 (by simp only [hm, reduceCtorEq, not_false_eq_true])
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ p base size gen owner label purpose d kind ly hp0 hp1
    simp only [List.mem_cons] at hp0
    rcases hp0 with rfl | hp0
    · cases hp1
    · rcases List.mem_append.mp hp0 with hp1' | hp1'
      · rcases htail.1 p hp1' with ⟨m, hm⟩ | hm | ⟨cell, w, hm⟩ <;> exact absurd hp1 (by simp only [hm, reduceCtorEq, not_false_eq_true])
      · simp only [List.mem_cons] at hp1'
        rcases hp1' with rfl | hp1'
        · cases hp1
        · exact ih (show pBigBase ≤ (TCtl.init (M.code p_big) c).pc ∧
            (TCtl.init (M.code p_big) c).pc ≤ pBigBase + 109 from by
            have hinitpc : (TCtl.init (M.code p_big) c).pc = pBigBase := F.entryEq c
            omega) p base size gen owner label purpose d kind ly hp1' hp1
  | @answer t i m evs _ ih =>
    intro htpc p base size gen owner label purpose d kind ly hp0 hp1
    simp only [List.mem_cons] at hp0
    rcases hp0 with rfl | hp0
    · cases hp1
    · exact ih htpc p base size gen owner label purpose d kind ly hp0 hp1
  | @crash t i evs _ ih =>
    intro _ p base size gen owner label purpose d kind ly hp0 hp1
    simp only [List.mem_cons] at hp0
    rcases hp0 with rfl | hp0
    · cases hp1
    · exact ih (show pBigBase ≤ (TCtl.init (M.code p_big) c).pc ∧
        (TCtl.init (M.code p_big) c).pc ≤ pBigBase + 109 from by
        have hinitpc : (TCtl.init (M.code p_big) c).pc = pBigBase := F.entryEq c
        omega) p base size gen owner label purpose d kind ly hp0 hp1
  | @glitch t i r v h evs hg hown _ ih =>
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.BigB
