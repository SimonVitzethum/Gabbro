module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Facts

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Labels of allocations by threads of `p_big` over machine B (assignment
  K3-BB1, step 2): every allocation instruction of `p_big` as listed in
  `PBigFacts.instrCases` carries label `0` (plain, reporting and page
  allocations alike), the branches of `p_big` are its status branches and
  the branch segment branch, the jumps are its failure jumps and segment
  jumps, and `stop` stands only at the last body address `pBigBase + 147`.
  Hence every cell a thread of `p_big` creates has label `0`, which the
  load, swap and comparison obligations read through `Execution.CellLabel`.
-/

/-- The instruction at the last body address of `p_big` is `stop`. -/
theorem pBig_stop_at {M : CodeModel} (F : PBigFacts M) {ins : Instr}
    (hins : (M.code p_big).instr (pBigBase + 147) = some ins) : ins = .stop := by
    rcases F.instrCases (pBigBase + 147) ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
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
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> first | exact absurd h1 (by omega) | exact h2

/-- `stop` stands only at the last body address of `p_big`. -/
theorem pBig_stop_unique {M : CodeModel} (F : PBigFacts M) {pc : Nat} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins) (hstop : ins = .stop) :
    pc = pBigBase + 147 := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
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
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] at hstop <;> cases hstop <;> exact h1

/-- The branches of `p_big` are the branch-segment branch and the allocation
    status branches. -/
theorem pBig_branch_form {M : CodeModel} (F : PBigFacts M) {pc r k : Nat} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins) (hbranch : ins = .branch r k) :
    (pc = pBigBase + 1 ∧ k = pBigBase + 3) ∨ (pc = pBigBase + 6 ∧ k = pBigBase + 8) ∨
    (pc = pBigBase + 9 ∧ k = pBigBase + 11) ∨ (pc = pBigBase + 12 ∧ k = pBigBase + 14) ∨
    (pc = pBigBase + 24 ∧ k = pBigBase + 26) ∨ (pc = pBigBase + 31 ∧ k = pBigBase + 33) ∨
    (pc = pBigBase + 40 ∧ k = pBigBase + 42) ∨ (pc = pBigBase + 49 ∧ k = pBigBase + 51) ∨
    (pc = pBigBase + 54 ∧ k = pBigBase + 56) ∨ (pc = pBigBase + 62 ∧ k = pBigBase + 64) ∨
    (pc = pBigBase + 71 ∧ k = pBigBase + 73) ∨ (pc = pBigBase + 80 ∧ k = pBigBase + 82) ∨
    (pc = pBigBase + 88 ∧ k = pBigBase + 90) ∨ (pc = pBigBase + 96 ∧ k = pBigBase + 98) ∨
    (pc = pBigBase + 102 ∧ k = pBigBase + 104) ∨ (pc = pBigBase + 109 ∧ k = pBigBase + 111) ∨
    (pc = pBigBase + 112 ∧ k = pBigBase + 114) ∨ (pc = pBigBase + 129 ∧ k = pBigBase + 131) := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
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
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] at hbranch <;> cases hbranch <;>
      first
        | exact absurd h1 (by omega)
        | exact Or.inl ⟨h1, rfl⟩
        | exact Or.inr (Or.inl ⟨h1, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inl ⟨h1, rfl⟩)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h1, rfl⟩)))))))))))))))))
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h1, rfl⟩)))))))))))))))))

/-- The jumps of `p_big` are the allocation-failure jumps and segment jumps. -/
theorem pBig_jump_form {M : CodeModel} (F : PBigFacts M) {pc k : Nat} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins) (hjump : ins = .jump k) :
    (pc = pBigBase + 7 ∧ k = pBigBase + 22) ∨ (pc = pBigBase + 10 ∧ k = pBigBase + 21) ∨
    (pc = pBigBase + 13 ∧ k = pBigBase + 20) ∨ (pc = pBigBase + 19 ∧ k = pBigBase + 22) ∨
    (pc = pBigBase + 25 ∧ k = pBigBase + 27) ∨ (pc = pBigBase + 32 ∧ k = pBigBase + 38) ∨
    (pc = pBigBase + 41 ∧ k = pBigBase + 47) ∨ (pc = pBigBase + 50 ∧ k = pBigBase + 52) ∨
    (pc = pBigBase + 55 ∧ k = pBigBase + 60) ∨ (pc = pBigBase + 63 ∧ k = pBigBase + 69) ∨
    (pc = pBigBase + 72 ∧ k = pBigBase + 78) ∨ (pc = pBigBase + 81 ∧ k = pBigBase + 86) ∨
    (pc = pBigBase + 89 ∧ k = pBigBase + 94) ∨ (pc = pBigBase + 97 ∧ k = pBigBase + 100) ∨
    (pc = pBigBase + 103 ∧ k = pBigBase + 107) ∨ (pc = pBigBase + 110 ∧ k = pBigBase + 123) ∨
    (pc = pBigBase + 113 ∧ k = pBigBase + 122) ∨ (pc = pBigBase + 121 ∧ k = pBigBase + 123) ∨
    (pc = pBigBase + 130 ∧ k = pBigBase + 134) := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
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
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] at hjump <;> cases hjump <;>
      first
        | exact absurd h1 (by omega)
        | exact Or.inl ⟨h1, rfl⟩
        | exact Or.inr (Or.inl ⟨h1, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inl ⟨h1, rfl⟩)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        |   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h1, rfl⟩))))))))))))))))))
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))))))))))))))
| exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h1, rfl⟩))))))))))))))))))

/-- Every plain allocation instruction of `p_big` has label `0` (vacuously:
    `p_big` has none). -/
theorem pBig_alloc_label_instr {M : CodeModel} (F : PBigFacts M) {pc : Nat}
    {k sz lb kd pu : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins)
    (halloc : ins = .alloc k sz lb kd pu ly ex) : lb = 0 := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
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
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] at halloc <;> cases halloc <;> rfl

/-- Every reporting allocation instruction of `p_big` has label `0`. -/
theorem pBig_allocS_label_instr {M : CodeModel} (F : PBigFacts M) {pc : Nat}
    {k st sz lb kd pu : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins)
    (halloc : ins = .allocS k st sz lb kd pu ly ex) : lb = 0 := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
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
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] at halloc <;> cases halloc <;> rfl

/-- Every page allocation instruction of `p_big` has label `0`. -/
theorem pBig_allocP_label_instr {M : CodeModel} (F : PBigFacts M) {pc : Nat}
    {k st pg lb pu : Nat} {ins : Instr}
    (hins : (M.code p_big).instr pc = some ins)
    (halloc : ins = .allocP k st pg lb pu) : lb = 0 := by
    rcases F.instrCases pc ins hins with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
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
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩
    <;> rw [h2] at halloc <;> cases halloc <;> rfl

/-- Every cell a thread of `p_big` creates has label `0`. -/
theorem pBig_thread_alloc_label {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code p_big) hw c t evs →
      ∀ (p : Nat × Ev) (base size gen owner label purpose d shp : Nat) (kind : CellKind)
        (ly : Nat → Option (Nat × Nat)),
        p ∈ evs → p.2 = .alloc c base size gen owner label kind purpose d ly shp →
        label = 0 := by
  intro t evs hth
  induction hth with
  | done t =>
    intro p base size gen owner label purpose d shp kind ly hp0 _
    exact absurd hp0 List.not_mem_nil
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro p base size gen owner label purpose d shp kind ly hp0 hp1
    exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro p base size gen owner label purpose d shp kind ly hp0 hp1
    cases hem with
    | @alloc _ _ _ _ _ _ _ ba gn ow _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0
      · cases hp1
        exact pBig_alloc_label_instr F hins rfl
      · exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @free _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @load _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @store _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @swap _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @fence _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @send _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @ask _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @grant _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @quarantine _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @revoke _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @erase _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @persist _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @protect _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @spawn _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @join _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @switchDomain _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @clock _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @crypto _ _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @wrap _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @lock _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @lockWait _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @unlock _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @ctEq _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @mark _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @require _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @assert _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @share _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @mac _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @preempt _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @allocFail _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @allocS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0
      · cases hp1
        exact pBig_allocS_label_instr F hins rfl
      · exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @allocSFail _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @allocP _ _ _ _ _ ba gn ow _ _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0
      · cases hp1
        exact pBig_allocP_label_instr F hins rfl
      · exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
    | @allocPFail _ _ _ _ _ =>
      simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
        first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
  | @tick t pd i evs hown htk hu _ ih =>
    intro p base size gen owner label purpose d shp kind ly hp0 hp1
    simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
      first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
  | @touch t pd i evs hown htk _ ih =>
    intro p base size gen owner label purpose d shp kind ly hp0 hp1
    simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
      first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro p base size gen owner label purpose d shp kind ly hp0 hp1
    simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
      first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
  | @stop t i evs dm hown hins hdom htail =>
    intro p base size gen owner label purpose d shp kind ly hp0 hp1
    simp only [List.mem_cons] at hp0
    rcases hp0 with rfl | hp0
    · cases hp1
    · rcases htail.1 p hp0 with ⟨m, hm⟩ | hm | hm <;>
        exact Ev.noConfusion (hm.symm.trans hp1)
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro p base size gen owner label purpose d shp kind ly hp0 hp1
    simp only [List.mem_cons] at hp0
    rcases hp0 with rfl | hp0
    · cases hp1
    · rcases List.mem_append.mp hp0 with hp1' | hp1'
      · rcases htail.1 p hp1' with ⟨m, hm⟩ | hm | hm <;>
          exact Ev.noConfusion (hm.symm.trans hp1)
      · simp only [List.mem_cons] at hp1'
        rcases hp1' with rfl | hp1'
        · cases hp1
        · exact ih p base size gen owner label purpose d shp kind ly hp1' hp1
  | @answer t i m evs _ ih =>
    intro p base size gen owner label purpose d shp kind ly hp0 hp1
    simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
      first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
  | @crash t i evs _ ih =>
    intro p base size gen owner label purpose d shp kind ly hp0 hp1
    simp only [List.mem_cons] at hp0; rcases hp0 with rfl | hp0 <;>
      first | cases hp1 | exact ih p base size gen owner label purpose d shp kind ly hp0 hp1
  | @glitch t i r v h evs hg hown _ ih =>
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.BigB
