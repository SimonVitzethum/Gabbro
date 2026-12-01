module

public import Core.Katalog.Rows.FaultEnvelope

@[expose] public section

namespace Gabbro.Core.Katalog.Rows

/-- One injected fault: the step index, the affected class, the place (address or register index)
    and the fault kind. -/
structure FaultEvent where
  step : Nat
  faultClass : FaultClass
  place : Nat
  kind : FaultKind
  deriving DecidableEq, Repr

/-- An ordered fault schedule: which fault happens when and where. -/
structure FaultSchedule where
  events : List FaultEvent
  deriving DecidableEq, Repr

/-- The schedule with no injected fault. -/
def FaultSchedule.empty : FaultSchedule := ⟨[]⟩

/-- A declared kind admits an actual kind. A declared bit-flip bound admits only flips up to it;
    stuck bits and bus errors admit themselves. Everything else is refused. -/
def FaultKindWithin (declared actual : FaultKind) : Prop :=
  match declared with
  | .bitFlip bound =>
      match actual with
      | .bitFlip n => n ≤ bound
      | .stuckBit => False
      | .busError => False
  | .stuckBit =>
      match actual with
      | .bitFlip n => False
      | .stuckBit => True
      | .busError => False
  | .busError =>
      match actual with
      | .bitFlip n => False
      | .stuckBit => False
      | .busError => True

/-- The row admits the actual fault kind if one of its declared kinds admits it. -/
def FaultKind.admitted (kinds : List FaultKind) (actual : FaultKind) : Prop :=
  ∃ declared ∈ kinds, FaultKindWithin declared actual

/-- A schedule stays within an envelope when the row is wellformed and every injected fault hits
    an admitted class with an admitted kind. A row that declares no kind admits no fault; what the
    row leaves open is never narrowed here. -/
def FaultScheduleWithinEnvelopeAussage (e : FaultEnvelope) (s : FaultSchedule) : Prop :=
  FaultEnvelopeAussage e ∧
  ∀ f ∈ s.events, f.faultClass ∈ e.classes ∧ FaultKind.admitted e.kinds f.kind

/-- The containment test named by the model. -/
abbrev FaultSchedule.withinEnvelope (e : FaultEnvelope) (s : FaultSchedule) : Prop :=
  FaultScheduleWithinEnvelopeAussage e s

/-- A concrete non-empty schedule: a one-bit flip in memory at step seven. -/
def exampleSchedule : FaultSchedule :=
  ⟨[⟨7, .memory, 4096, .bitFlip 1⟩]⟩

/-- Containment is satisfiable with no fault and with a fault. -/
theorem withinEnvelope_satisfiable :
    FaultSchedule.withinEnvelope serverEccEnvelope FaultSchedule.empty ∧
    ∃ s : FaultSchedule, s.events ≠ [] ∧ FaultSchedule.withinEnvelope serverEccEnvelope s := by
  constructor
  · refine ⟨faultEnvelope_satisfiable, ?_⟩
    intro f hf
    cases hf
  · refine ⟨exampleSchedule, ?_, ?_⟩
    · simpa only [exampleSchedule] using
        (List.cons_ne_nil ⟨7, .memory, 4096, .bitFlip 1⟩ ([] : List FaultEvent))
    · refine ⟨faultEnvelope_satisfiable, ?_⟩
      intro f hf
      simp only [exampleSchedule, List.mem_singleton] at hf
      subst f
      constructor
      · simp only [serverEccEnvelope, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
          reduceCtorEq, eq_self_iff_true, false_or, true_or, true_and]
      · refine ⟨.bitFlip 1, ?_, ?_⟩
        · simp only [serverEccEnvelope, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
            reduceCtorEq, eq_self_iff_true, false_or, true_or, true_and]
        · simpa only [FaultKindWithin] using (Nat.le_refl 1)

/-- The containment premise bundle is jointly satisfiable: the empty schedule stays within the
    server envelope. -/
theorem FaultScheduleWithinEnvelopeAussage.erfuellbar :
    ∃ e s, FaultScheduleWithinEnvelopeAussage e s :=
  ⟨serverEccEnvelope, FaultSchedule.empty, faultEnvelope_satisfiable, fun f hf => by cases hf⟩

/-- Containment is not vacuous: a fault of a class the envelope does not declare leaves it. -/
theorem FaultScheduleWithinEnvelopeAussage.nichtTrivial :
    ∃ e s, ¬ FaultScheduleWithinEnvelopeAussage e s := by
  refine ⟨serverEccEnvelope, ⟨[⟨7, .executionUnit, 4096, .stuckBit⟩]⟩, ?_⟩
  intro ⟨_, hall⟩
  have hmem : (⟨7, .executionUnit, 4096, .stuckBit⟩ : FaultEvent) ∈
      [⟨7, .executionUnit, 4096, .stuckBit⟩] := List.mem_singleton.mpr rfl
  have hclass := (hall _ hmem).1
  simp only [serverEccEnvelope, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
    reduceCtorEq, not_false_eq_true, false_or] at hclass

end Gabbro.Core.Katalog.Rows
