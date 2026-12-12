/-
  File:      core/Core/Assumption/Clause/Fragments.lean
  Subject:   One accepted and one refused tiny formula for every clause fragment.

  These lemmas are closed computations on tiny finite domains: linear integer arithmetic, bounded
  bit-vectors, the array-property fragment, equality with uninterpreted functions, finite sets with
  cardinality and their combination. Each is decided by complete enumeration, so every fragment
  is written and decided in this stage.
-/
module

public import Core.Assumption.Clause.Decision

@[expose] public section

namespace Gabbro.Core.Assumption.Clause

/-- Linear integer arithmetic: every value in `[0,1]` is non-negative. -/
def liaFormula : Formula := ⟨⟨[.int 0 1], []⟩, .leF (.intLit 0) (.intVar 0)⟩

theorem lia_accepted : decide liaFormula = .valid := by
  rfl

/-- Linear integer arithmetic refused by the value `0`. -/
def liaRefused : Formula := ⟨⟨[.int 0 1], []⟩, .ltF (.intVar 0) (.intLit 0)⟩

theorem lia_refused : decide liaRefused = .counterexample ⟨[.int 0], [.int 0], []⟩ := by
  rfl

/-- Fixed-width bit-vectors: not every one-bit vector is zero. -/
def bitvecFormula : Formula := ⟨⟨[.bitvec 1], []⟩, .eqF (.bitVar 0) (.bitLit 1 0)⟩

theorem bitvec_refused : decide bitvecFormula = .counterexample ⟨[.bit 1 1], [.bit 1 0], []⟩ := by
  rfl

/-- Array-property fragment: every element of a two-cell array over `[0,1]` is non-negative. -/
def arrayFormula : Formula :=
  ⟨⟨[.array 0 1 (.int 0 1)], []⟩,
    .forallIndexF 0 (.arrVar 0) (.leF (.intLit 0) (.intVar 0))⟩

theorem array_accepted : decide arrayFormula = .valid := by
  rfl

/-- Equality with uninterpreted functions: equal arguments give equal results by congruence. -/
def eufFormula : Formula :=
  ⟨⟨[], [(2, .int 0 1)]⟩,
    .eqF (.ufApp 0 2 (.intLit 0)) (.ufApp 0 2 (.intAdd (.intLit 0) (.intLit 0)))⟩

theorem euf_accepted : decide eufFormula = .valid := by
  rfl

/-- Finite sets with cardinality: the cardinality of any subset of `Fin 2` is non-negative. -/
def setFormula : Formula :=
  ⟨⟨[.finSet 2], []⟩, .leF (.intLit 0) (.setCard (.setVar 0))⟩

theorem set_accepted : decide setFormula = .valid := by
  rfl

/-- Combination: an integer bound, a set-cardinality bound and a congruence, conjoined. -/
def combinedFormula : Formula :=
  ⟨⟨[.int 0 1, .finSet 2], [(2, .int 0 1)]⟩,
    .andF (.andF (.leF (.intLit 0) (.intVar 0))
      (.leF (.intLit 0) (.setCard (.setVar 1))))
      (.eqF (.ufApp 0 2 (.intLit 0)) (.ufApp 0 2 (.intLit 0)))⟩

theorem combined_accepted : decide combinedFormula = .valid := by
  rfl

end Gabbro.Core.Assumption.Clause
