module

public import Core.Ast.LowLevel.Proofs.DeviceSatisfiability

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Device

open Gabbro.Core.Text Katalog Maschine

/-- Every answer of a value-producing device access resumes either at its
    destination with the value or at the else handler of its question. No such
    answer can produce `Continuation.failure`, a halt or a program end. -/
def DeviceAnswerNeverFailsAussage : Prop :=
  ∀ (k : Katalog) (scope : Scope) (d : Denotation k scope) (result : Result),
    (∃ destination binding offset handler,
      d = .read destination binding offset handler) ∨
    (∃ destination binding offset promise handler,
      d = .fallibleRead destination binding offset promise handler) ∨
    (∃ destination binding offset handler,
      d = .consume destination binding offset handler) →
    (∃ destination value, d.resume result = .bind destination value) ∨
      ∃ handler, d.resume result = .branch handler

theorem deviceAnswer_never_fails : DeviceAnswerNeverFailsAussage := by
  intro _ scope d result reading
  rcases reading with ⟨destination, binding, offset, handler, equation⟩ |
    ⟨destination, binding, offset, promise, handler, equation⟩ |
    ⟨destination, binding, offset, handler, equation⟩
  · subst d
    cases result with
    | value value => exact Or.inl ⟨destination, value, rfl⟩
    | written => exact Or.inr ⟨handler, rfl⟩
    | readOutOfRange _ => exact Or.inr ⟨handler, rfl⟩
    | refused _ => exact Or.inr ⟨handler, rfl⟩
    | unexpectedAnswer => exact Or.inr ⟨handler, rfl⟩
  · subst d
    cases result with
    | value value => exact Or.inl ⟨destination, value, rfl⟩
    | written => exact Or.inr ⟨handler, rfl⟩
    | readOutOfRange _ => exact Or.inr ⟨handler, rfl⟩
    | refused _ => exact Or.inr ⟨handler, rfl⟩
    | unexpectedAnswer => exact Or.inr ⟨handler, rfl⟩
  · subst d
    cases result with
    | value value => exact Or.inl ⟨destination, value, rfl⟩
    | written => exact Or.inr ⟨handler, rfl⟩
    | readOutOfRange _ => exact Or.inr ⟨handler, rfl⟩
    | refused _ => exact Or.inr ⟨handler, rfl⟩
    | unexpectedAnswer => exact Or.inr ⟨handler, rfl⟩

def answerElseHandler : Identifier :=
  keywordName 'h' [] (by decide) (by intro c h; cases h)

def answerDestination : Identifier :=
  keywordName 'x' [] (by decide) (by intro c h; cases h)

/-- The else case is jointly satisfiable: an answer outside the register type
    on a plain read has a branch continuation, not a failure. -/
def DeviceAnswerNeverFailsErfuellbarAussage : Prop :=
  ∃ (d : Denotation Plattform.x86_64.katalog []) (result : Result),
    d = .read answerDestination selectedDevice 0x60 answerElseHandler ∧
      d.resume result = .branch answerElseHandler

theorem deviceAnswer_never_fails_erfuellbar : DeviceAnswerNeverFailsErfuellbarAussage := by
  refine ⟨.read answerDestination selectedDevice 0x60 answerElseHandler, .unexpectedAnswer, rfl, rfl⟩

/-- A register read without an else channel has no place for an answer outside
    its type or row, so the checker refuses it regardless of the name scope. -/
def PlainReadAbgelehntAussage : Prop :=
  ∀ (k : Katalog) (scope : Scope) (names : SourceScope k) (destination : Identifier)
    (register : RegisterName),
    elaborate (scope := scope) names (Source.plainRead (scope := scope) destination register) = none

theorem plainReadAbgelehnt : PlainReadAbgelehntAussage := by
  intro k scope names destination register
  rfl

/-- The `outsideFailure_takes_else` root of the device form family. An answer
    outside the register type or the selected row of a device question takes the
    else channel of its form; the outside-question and cpuCaps families have
    their own roots. -/
def DeviceOutsideFailureTakesElseAussage : Prop :=
  DeviceAnswerNeverFailsAussage

theorem outsideFailure_takes_else : DeviceOutsideFailureTakesElseAussage :=
  deviceAnswer_never_fails

/-- The device else root is jointly satisfiable. -/
def DeviceOutsideFailureTakesElseErfuellbarAussage : Prop :=
  DeviceAnswerNeverFailsErfuellbarAussage

theorem outsideFailure_takes_else_satisfiable : DeviceOutsideFailureTakesElseErfuellbarAussage :=
  deviceAnswer_never_fails_erfuellbar

end Gabbro.Core.Ast.LowLevel.Device
