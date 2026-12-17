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
theorem test_jump_list {b pc : Nat} (hkpc : pc = b + (94 + 3)) :
    pc = b + 7 ∨ pc = b + 10 ∨ pc = b + 13 ∨ pc = b + 25 ∨ pc = b + 32 ∨
      pc = b + 41 ∨ pc = b + 50 ∨ pc = b + 55 ∨ pc = b + 63 ∨ pc = b + 72 ∨
      pc = b + 81 ∨ pc = b + 89 ∨ pc = b + 97 ∨ pc = b + 103 ∨ pc = b + 110 ∨
      pc = b + 113 ∨ pc = b + 130 := by
  omega
theorem test_jump_comp {b pc : Nat} (hkpc : pc = b + (94 + 3)) :
    (∀ tg, Instr.jump (b + 100) = .jump tg →
      (pc = b + 19 ∧ tg = b + 22) ∨ (pc = b + 121 ∧ tg = b + 123) ∨
      (pc = b + 7 ∨ pc = b + 10 ∨ pc = b + 13 ∨ pc = b + 25 ∨ pc = b + 32 ∨
        pc = b + 41 ∨ pc = b + 50 ∨ pc = b + 55 ∨ pc = b + 63 ∨ pc = b + 72 ∨
        pc = b + 81 ∨ pc = b + 89 ∨ pc = b + 97 ∨ pc = b + 103 ∨ pc = b + 110 ∨
        pc = b + 113 ∨ pc = b + 130)) := by
  intro tg he
  cases he
  exact Or.inr (Or.inr (by omega))
theorem test_lock_alt {b pc : Nat} (hkpc : pc = b + (94 + 2)) :
    (∀ r tg, Instr.branch 9 (b + 98) = .branch r tg →
      (pc = b + 1 ∧ r = 5 ∧ tg = pc + 2) ∨
      ((pc = b + 6 ∨ pc = b + 9 ∨ pc = b + 12 ∨ pc = b + 24 ∨ pc = b + 31 ∨
        pc = b + 40 ∨ pc = b + 49 ∨ pc = b + 54 ∨ pc = b + 62 ∨ pc = b + 71 ∨
        pc = b + 80 ∨ pc = b + 88 ∨ pc = b + 109 ∨ pc = b + 112 ∨ pc = b + 129) ∧
        r = 8 ∧ tg = pc + 2) ∨
      ((pc = b + 96 ∨ pc = b + 102) ∧ r = 9 ∧ tg = pc + 2)) := by
  intro lk rk he
  cases he
  omega
end Gabbro.Core.Goal.M1
