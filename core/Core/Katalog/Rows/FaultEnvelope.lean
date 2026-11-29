module

@[expose] public section

namespace Gabbro.Core.Katalog.Rows

/-- The classes of state an envelope may hit. A row that omits a class constrains nothing about it. -/
inductive FaultClass where
  | memory
  | cache
  | register
  | executionUnit
  deriving DecidableEq, Repr

/-- A fault kind together with the bound the row places on it. -/
inductive FaultKind where
  /-- At most `k` bits of one word flip. -/
  | bitFlip (k : Nat)
  | stuckBit
  | busError
  deriving DecidableEq, Repr

/-- Whether the hardware reports a fault to the reading context. -/
inductive FaultReport where
  | silent
  /-- The faulting address is delivered synchronously before the value is used. -/
  | synchronousEcc
  deriving DecidableEq, Repr

/-- A fault envelope catalogue row: the hardware fault model a program selects by name. -/
structure FaultEnvelope where
  name : String
  classes : List FaultClass
  kinds : List FaultKind
  report : FaultReport
  deriving DecidableEq, Repr

/-- Row wellformedness. Classes are listed once; a declared bit-flip bound is positive. A
    synchronous ECC report can cover memory and cache only: registers and execution units have no
    hardware report of that kind, so claiming one would narrow a guarantee the row cannot give.
    A class or kind the row does not list stays unrestricted. -/
def FaultEnvelopeAussage (e : FaultEnvelope) : Prop :=
  e.classes.Nodup ∧
  (∀ k ∈ e.kinds, match k with
    | .bitFlip bound => 0 < bound
    | .stuckBit => True
    | .busError => True) ∧
  (match e.report with
   | .silent => True
   | .synchronousEcc => .register ∉ e.classes ∧ .executionUnit ∉ e.classes)

/-- The general envelope of the model example: memory and cache, bit flips up to two, stuck bits
    and bus errors, reported synchronously. -/
def serverEccEnvelope : FaultEnvelope :=
  ⟨"server_ecc", [.memory, .cache], [.bitFlip 1, .bitFlip 2, .stuckBit, .busError], .synchronousEcc⟩

theorem faultEnvelope_satisfiable : FaultEnvelopeAussage serverEccEnvelope := by
  simp only [FaultEnvelopeAussage]
  refine ⟨?_, ?_, ?_⟩
  · simp only [serverEccEnvelope, List.nodup_cons, List.nodup_nil, List.mem_cons,
      List.mem_singleton, List.mem_nil_iff, reduceCtorEq, not_false_eq_true, false_or, true_and]
  · intro k hk
    simp only [serverEccEnvelope, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
      reduceCtorEq, eq_self_iff_true, false_or, true_or] at hk
    rcases hk with rfl | rfl | rfl | rfl | impossible
    · exact Nat.zero_lt_succ 0
    · exact Nat.zero_lt_succ 1
    · exact True.intro
    · exact True.intro
    · cases impossible
  · simp only [serverEccEnvelope, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
      reduceCtorEq, not_false_eq_true, false_or, true_and]

/-- The report condition is not implied by the rest: a row otherwise wellformed becomes
    inadmissible as soon as a register class is added under a synchronous report. -/
theorem faultEnvelope_nonTrivial : ∃ e : FaultEnvelope, ¬ FaultEnvelopeAussage e := by
  refine ⟨⟨"bad", [.memory, .register], [.bitFlip 1], .synchronousEcc⟩, ?_⟩
  intro h
  simp only [FaultEnvelopeAussage] at h
  exact h.2.2.1 (by
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, reduceCtorEq,
      eq_self_iff_true, false_or, true_or])

end Gabbro.Core.Katalog.Rows
