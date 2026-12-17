module
public import Core.Trusted.Code
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
theorem test_branch_comp {pc : Nat} (hkpc : pc = 4 + (94 + 2))
    (hi : Instr.branch 9 (4 + 98) = Instr.branch 9 (4 + 98)) :
    (∀ r tg, Instr.branch 9 (4 + 98) = .branch r tg →
      (pc = 4 + 1 ∧ r = 5 ∧ tg = pc + 2) ∨
      ((pc = 4 + 6 ∨ pc = 4 + 9 ∨ pc = 4 + 12 ∨ pc = 4 + 24 ∨ pc = 4 + 31 ∨
        pc = 4 + 40 ∨ pc = 4 + 49 ∨ pc = 4 + 54 ∨ pc = 4 + 62 ∨ pc = 4 + 71 ∨
        pc = 4 + 80 ∨ pc = 4 + 88 ∨ pc = 4 + 109 ∨ pc = 4 + 112 ∨ pc = 4 + 129) ∧
        r = 8 ∧ tg = pc + 2) ∨
      ((pc = 4 + 96 ∨ pc = 4 + 102) ∧ r = 9 ∧ tg = pc + 2)) := by
  intro r tg he
  cases he
  first
    | exact Or.inl ⟨by omega, rfl, by omega⟩
    | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
    | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)
theorem test_branch9 {pc : Nat} (hkpc : pc = 4 + (94 + 2)) :
    (∀ r tg, Instr.branch 9 (4 + 98) = .branch r tg →
      (pc = 4 + 1 ∧ r = 5 ∧ tg = pc + 2) ∨
      ((pc = 4 + 6 ∨ pc = 4 + 9) ∧ r = 8 ∧ tg = pc + 2) ∨
      ((pc = 4 + 96 ∨ pc = 4 + 102) ∧ r = 9 ∧ tg = pc + 2)) := by
  intro r tg he
  cases he
  exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)
end Gabbro.Core.Goal.M1
