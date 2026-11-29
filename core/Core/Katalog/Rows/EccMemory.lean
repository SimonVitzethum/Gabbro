module

public import Core.Katalog.Rows.FaultEnvelope

@[expose] public section

namespace Gabbro.Core.Katalog.Rows

/-- ECC memory with a synchronous report: a fault envelope row whose detection is delivered to the
    reading context with the faulting address before the value is used. Protection of this storage
    needs no software code; registers and execution units have no such row. -/
structure EccMemoryEnvelope where
  name : String
  classes : List FaultClass
  correctingBits : Nat
  deriving DecidableEq, Repr

/-- The ECC row covers memory, never registers or execution units, lists each class once and
    declares a positive correction bound. -/
def EccMemoryEnvelopeAussage (e : EccMemoryEnvelope) : Prop :=
  e.classes.Nodup ∧
  .memory ∈ e.classes ∧
  .register ∉ e.classes ∧
  .executionUnit ∉ e.classes ∧
  0 < e.correctingBits

/-- The synchronous ECC row of the profile. -/
def eccSynchronousEnvelope : EccMemoryEnvelope :=
  ⟨"ecc_synchronous", [.memory, .cache], 1⟩

theorem eccMemory_satisfiable : EccMemoryEnvelopeAussage eccSynchronousEnvelope := by
  simp only [EccMemoryEnvelopeAussage, eccSynchronousEnvelope, List.nodup_cons, List.nodup_nil,
    List.mem_cons, List.mem_singleton, List.mem_nil_iff, reduceCtorEq, eq_self_iff_true,
    not_false_eq_true, false_or, true_or, true_and, and_true, Nat.reduceLT]

/-- The class and bound conditions are not implied by the rest: an otherwise listed row becomes
    inadmissible when it covers a register instead of memory. -/
theorem eccMemory_nonTrivial : ∃ e : EccMemoryEnvelope, ¬ EccMemoryEnvelopeAussage e := by
  refine ⟨⟨"bad_ecc", [.register], 1⟩, ?_⟩
  simp only [EccMemoryEnvelopeAussage, List.nodup_cons, List.nodup_nil, List.mem_cons,
    List.mem_singleton, List.mem_nil_iff, reduceCtorEq, eq_self_iff_true, not_false_eq_true,
    false_or, true_or, true_and, and_true, and_false, not_true_eq_false, false_and]

/-- The ECC row seen as a fault envelope row: synchronous report, the classes it names, and its
    declared correction bound as the bit-flip bound. -/
def EccMemoryEnvelope.envelope (e : EccMemoryEnvelope) : FaultEnvelope :=
  ⟨e.name, e.classes, [.bitFlip e.correctingBits], .synchronousEcc⟩

/-- A wellformed ECC row yields a wellformed general envelope, so the two row kinds agree. -/
theorem eccEnvelope_satisfiable (e : EccMemoryEnvelope) (h : EccMemoryEnvelopeAussage e) :
    FaultEnvelopeAussage e.envelope := by
  rcases h with ⟨nodup, memory, noRegister, noExecution, positive⟩
  refine ⟨nodup, ?_, ?_⟩
  · intro k hk
    simp only [EccMemoryEnvelope.envelope, List.mem_singleton] at hk
    subst k
    exact positive
  · change .register ∉ e.classes ∧ .executionUnit ∉ e.classes
    exact ⟨noRegister, noExecution⟩

end Gabbro.Core.Katalog.Rows
