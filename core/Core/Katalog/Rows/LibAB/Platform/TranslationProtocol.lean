module

public import Core.Katalog.Rows.LibAB.Platform.Translation
public import Core.Katalog.Rows.LibAB.Protocol

/-
  libAB: the protocol of the translation engine, proved from its code. The handle of a mapped region is put
  into handle register 3 at exactly one address (31), it is used at no address outside the region block
  31–38, and control enters that block only from the decoding of the entry (addresses 49–58): by the jump at
  56 for a read and by the branch at 57 for a write, taken only when the write bit of the entry is set, and
  only past the branch at 54, which sends an entry naming one of the engine's own cells (positions below 4) to
  the fault path. The decoding is entered only by the branch at address 47, taken only when the offset is below
  the page size; the offset check (44–47) is entered only by the branches at 21 and 24, taken when the cached
  copy or the table entry is not zero; the instruction before the block jumps back to the loop. Cache and table
  are read only after the page was checked against the table size (the block 18–24 is entered only by the branch
  at 16). So a request to an unmapped page, a page outside the table, an offset outside the page or a write to a
  page mapped without the write right never reaches a region: it takes the fault path.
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
      | some t => !(decide (31 ≤ t) && decide (t ≤ 38)) || decide (a = 56) || decide (a = 57) ||
          (decide (31 ≤ a) && decide (a ≤ 38))
      | none => true)

theorem translationGuardCheck_true (ts ps : Nat) : translationGuardCheck ts ps = true := rfl

/-- Region accesses of the translation engine are guarded by a nonzero table entry. -/
theorem translation_region_guarded (ts ps : Nat) :
    (∀ a i, (translationProgram ts ps)[a]? = some i → (Instr.handles i).contains 3 = true → 31 ≤ a ∧ a ≤ 38) ∧
    (∀ a i, (translationProgram ts ps)[a]? = some i → Instr.setsHandle 3 i = true → a = 31) ∧
    (∀ a i t, (translationProgram ts ps)[a]? = some i → Instr.target i = some t → 31 ≤ t → t ≤ 38 →
      a = 56 ∨ a = 57 ∨ (31 ≤ a ∧ a ≤ 38)) ∧
    (translationProgram ts ps)[13]? = some (.load 7 0 1 .rlx 0 1) ∧
    (translationProgram ts ps)[14]? = some (.const 16 ts) ∧
    (translationProgram ts ps)[15]? = some (.arith .lt 17 7 16) ∧
    (translationProgram ts ps)[16]? = some (.branch 17 18) ∧
    (translationProgram ts ps)[17]? = some (.jump 25) ∧ entersOnlyFrom (translationProgram ts ps) 18 24 [16] = true ∧
    (translationProgram ts ps)[20]? = some (.load 6 4 7 .rlx 0 1) ∧
    (translationProgram ts ps)[21]? = some (.branch 6 44) ∧
    (translationProgram ts ps)[22]? = some (.load 6 1 7 .rlx 0 1) ∧
    (translationProgram ts ps)[24]? = some (.branch 6 44) ∧
    (translationProgram ts ps)[30]? = some (.jump 9) ∧ (translationProgram ts ps)[43]? = some (.jump 9) ∧
    entersOnlyFrom (translationProgram ts ps) 44 47 [21, 24] = true ∧
    (translationProgram ts ps)[44]? = some (.load 16 0 2 .rlx 0 1) ∧
    (translationProgram ts ps)[45]? = some (.const 18 ps) ∧
    (translationProgram ts ps)[46]? = some (.arith .lt 19 16 18) ∧
    (translationProgram ts ps)[47]? = some (.branch 19 49) ∧
    entersOnlyFrom (translationProgram ts ps) 49 58 [47] = true ∧
    (translationProgram ts ps)[50]? = some (.arith .div 17 6 20) ∧
    (translationProgram ts ps)[51]? = some (.arith .mod 22 6 20) ∧
    (translationProgram ts ps)[53]? = some (.arith .lt 24 17 23) ∧
    (translationProgram ts ps)[54]? = some (.branch 24 25) ∧
    (translationProgram ts ps)[55]? = some (.branch 10 57) ∧ (translationProgram ts ps)[56]? = some (.jump 31) ∧
    (translationProgram ts ps)[57]? = some (.branch 22 31) ∧ (translationProgram ts ps)[58]? = some (.jump 25) ∧
    (translationProgram ts ps)[33]? = some (.branch 10 37) ∧
    entersOnlyFrom (translationProgram ts ps) 37 38 [33] = true := by
  refine ⟨fun a i hi hh => ?_, fun a i hi hs => ?_, fun a i t hi ht h1 h2 => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    exact or_assoc.mp hc.2

end Gabbro.Core.LibAB
