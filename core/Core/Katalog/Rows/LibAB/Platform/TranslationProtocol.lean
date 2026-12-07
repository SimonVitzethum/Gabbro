module

public import Core.Katalog.Rows.LibAB.Platform.Translation
public import Core.Katalog.Rows.LibAB.Protocol

/-
  libAB: the protocol of the translation engine, proved from its code. The handle of a mapped region is put
  into handle register 3 at exactly one address (31), it is used at no address outside the region block
  31–38, and control enters that block only by the branch at address 52, which only the branch at address 24
  reaches, taken when the table entry (or its cached copy) is not zero, and which is taken only when the
  offset is below the page size; the instruction before the block jumps back to the loop. The table is read
  only after the page was checked against the table size (addresses 44–48). So a request to an unmapped page,
  a page outside the table or an offset outside the page never reaches a region: it takes the fault path.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The four facts of the protocol as one check over the program. -/
def translationGuardCheck (ts ps : Nat) : Bool :=
  allAt (translationProgram ts ps) fun a i =>
    (!(Instr.handles i).contains 3 || (decide (31 ≤ a) && decide (a ≤ 38))) &&
    (!Instr.setsHandle 3 i || decide (a = 31)) &&
    (match Instr.target i with
      | some t => !(decide (31 ≤ t) && decide (t ≤ 38)) || decide (a = 52) || (decide (31 ≤ a) && decide (a ≤ 38))
      | none => true)

theorem translationGuardCheck_true (ts ps : Nat) : translationGuardCheck ts ps = true := rfl

/-- Region accesses of the translation engine are guarded by a nonzero table entry. -/
theorem translation_region_guarded (ts ps : Nat) :
    (∀ a i, (translationProgram ts ps)[a]? = some i → (Instr.handles i).contains 3 = true → 31 ≤ a ∧ a ≤ 38) ∧
    (∀ a i, (translationProgram ts ps)[a]? = some i → Instr.setsHandle 3 i = true → a = 31) ∧
    (∀ a i t, (translationProgram ts ps)[a]? = some i → Instr.target i = some t → 31 ≤ t → t ≤ 38 →
      a = 52 ∨ (31 ≤ a ∧ a ≤ 38)) ∧
    (translationProgram ts ps)[24]? = some (.branch 8 49) ∧ (translationProgram ts ps)[30]? = some (.jump 9) ∧
    (translationProgram ts ps)[49]? = some (.load 9 0 2 .na 0 1) ∧
    (translationProgram ts ps)[50]? = some (.const 18 ps) ∧
    (translationProgram ts ps)[51]? = some (.arith .lt 19 9 18) ∧
    (translationProgram ts ps)[52]? = some (.branch 19 31) ∧
    entersOnlyFrom (translationProgram ts ps) 49 52 [24] = true ∧
    (translationProgram ts ps)[15]? = some (.jump 44) ∧ (translationProgram ts ps)[44]? = some (.load 7 0 1 .na 0 1) ∧
    (translationProgram ts ps)[45]? = some (.const 16 ts) ∧
    (translationProgram ts ps)[46]? = some (.arith .lt 17 7 16) ∧
    (translationProgram ts ps)[47]? = some (.branch 17 16) ∧
    entersOnlyFrom (translationProgram ts ps) 44 47 [15] = true := by
  refine ⟨fun a i hi hh => ?_, fun a i hi hs => ?_, fun a i t hi ht h1 h2 => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hc := allAt_spec (translationGuardCheck_true ts ps) hi
    simp only [hh, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1
  · have hc := allAt_spec (translationGuardCheck_true ts ps) hi
    simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.2
  · have hc := allAt_spec (translationGuardCheck_true ts ps) hi
    have h1' : decide (31 ≤ t) = true := decide_eq_true h1
    have h2' : decide (t ≤ 38) = true := decide_eq_true h2
    simp only [ht, h1', h2', Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hc
    exact hc.2

end Gabbro.Core.LibAB
