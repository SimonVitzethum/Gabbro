module

public import Core.Katalog.Rows.LibAB.Platform.Translation

/-
  libAB: the protocol of the translation engine, proved from its code. The handle of a mapped region is put
  into handle register 3 at exactly one address (31), it is used at no address outside the region block
  31–38, and control enters that block only by the branch at address 24, which is taken when the table entry
  (or its cached copy) is not zero; the instruction before the block jumps back to the loop. So a request to
  an unmapped page never reaches a region: it takes the fault path.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The four facts of the protocol as one check over the program. -/
def translationGuardCheck : Bool :=
  allAt translationProgram fun a i =>
    (!(Instr.handles i).contains 3 || (decide (31 ≤ a) && decide (a ≤ 38))) &&
    (!Instr.setsHandle 3 i || decide (a = 31)) &&
    (match Instr.target i with
      | some t => !(decide (31 ≤ t) && decide (t ≤ 38)) || decide (a = 24) || (decide (31 ≤ a) && decide (a ≤ 38))
      | none => true)

theorem translationGuardCheck_true : translationGuardCheck = true := rfl

/-- Region accesses of the translation engine are guarded by a nonzero table entry. -/
theorem translation_region_guarded :
    (∀ a i, translationProgram[a]? = some i → (Instr.handles i).contains 3 = true → 31 ≤ a ∧ a ≤ 38) ∧
    (∀ a i, translationProgram[a]? = some i → Instr.setsHandle 3 i = true → a = 31) ∧
    (∀ a i t, translationProgram[a]? = some i → Instr.target i = some t → 31 ≤ t → t ≤ 38 →
      a = 24 ∨ (31 ≤ a ∧ a ≤ 38)) ∧
    translationProgram[24]? = some (.branch 8 31) ∧ translationProgram[30]? = some (.jump 9) := by
  refine ⟨fun a i hi hh => ?_, fun a i hi hs => ?_, fun a i t hi ht h1 h2 => ?_, rfl, rfl⟩
  · have hc := allAt_spec translationGuardCheck_true hi
    simp only [hh, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1
  · have hc := allAt_spec translationGuardCheck_true hi
    simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.2
  · have hc := allAt_spec translationGuardCheck_true hi
    have h1' : decide (31 ≤ t) = true := decide_eq_true h1
    have h2' : decide (t ≤ 38) = true := decide_eq_true h2
    simp only [ht, h1', h2', Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hc
    exact hc.2

end Gabbro.Core.LibAB
