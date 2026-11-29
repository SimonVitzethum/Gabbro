module

public import Core.Ast.Aggregate.InternalState.Bounds
public import Core.Annahme.Waechter

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik

/-!
`narrow place to lo..hi else endblock` evaluates a stable snapshot of the place.
The else block uses the original scope and has no fallthrough. The continuing
scope binds the snapshot at the intersection of the original and requested
intervals. A write to the original place ends the use of the snapshot's fact.
An indexed place must already satisfy its access rule before the snapshot is read.
-/

/-- The explicit numerical test shared by a source narrow and an ingress conversion.
    Closed integer ranges use the pinned integer guard. -/
def checkNarrow (lo hi value : Int) : Bool :=
  decide (lo ≤ value ∧ value ≤ hi)

def NarrowGuardAussage : Prop :=
  ∀ lo hi value, checkNarrow lo hi value = true ↔
    Annahme.waechterBedarf .ganzzahlBereich (Maschine.ganzzahlBereichOperanden value lo hi)

theorem narrowGuard : NarrowGuardAussage := by
  intro lo hi value
  rw [Annahme.ganzzahlBereich_iff]
  exact Iff.of_eq (decide_eq_true_eq (p := lo ≤ value ∧ value ≤ hi))

/-- Evaluate the place once. The success continuation receives the same value with
    its narrower type. The caller installs the source's explicit failure continuation. -/
def narrow (lo hi value : Int) : Option (Zahl lo hi) :=
  if fits : lo ≤ value ∧ value ≤ hi then some ⟨value, fits.1, fits.2⟩ else none

def NarrowResultAussage : Prop :=
  ∀ lo hi value,
    ((∃ typed, narrow lo hi value = some typed ∧ typed.wert = value) ↔
      checkNarrow lo hi value = true) ∧
    (narrow lo hi value = none ↔ checkNarrow lo hi value = false)

theorem narrowResult : NarrowResultAussage := by
  intro lo hi value
  by_cases fits : lo ≤ value ∧ value ≤ hi
  · simp only [narrow, dif_pos fits, checkNarrow, decide_eq_true fits, reduceCtorEq,
      iff_true, iff_self, and_true]
    exact ⟨⟨value, fits.1, fits.2⟩, rfl, rfl⟩
  · simp only [narrow, dif_neg fits, checkNarrow, decide_eq_false fits, reduceCtorEq,
      false_and, exists_false, iff_self, and_self]

/-- Strictly different successors for success and for the source-written failure block. -/
def narrowFrame (slot : Nat) (lo hi : Int) (failure : Nat) (frame : Rahmen) : Rahmen :=
  match frame.zahl slot with
  | none => frame.halt .ungueltigerWert
  | some input =>
    match narrow lo hi input.zahl.wert with
    | some value => frame.schreibe slot (some ⟨.int lo hi, value⟩)
    | none => { frame with pc := failure }

/-- A well-typed operand takes exactly the corresponding edge. The failure edge installs
    no refined fact. The extra malformed-frame case in the transfer is unreachable in a
    correctly elaborated frame. -/
def NarrowFrameAussage : Prop :=
  ∀ (frame : Rahmen) slot lo hi failure (input : Ganzzahl), frame.zahl slot = some input →
    match narrow lo hi input.zahl.wert with
    | some value =>
      (narrowFrame slot lo hi failure frame).pc = frame.pc + 1 ∧
      (narrowFrame slot lo hi failure frame).temp slot = some ⟨.int lo hi, value⟩
    | none =>
      (narrowFrame slot lo hi failure frame).pc = failure ∧
      (narrowFrame slot lo hi failure frame).temp = frame.temp

theorem narrowFrameTransfer : NarrowFrameAussage := by
  intro frame slot lo hi failure input h
  cases branch : narrow lo hi input.zahl.wert with
  | none => simp only [narrowFrame, h, branch, and_self]
  | some value => simp only [narrowFrame, h, branch, Rahmen.schreibe, Function.update_self, and_self]

theorem narrow_erfuellbar :
    (∃ value : Zahl 1 2, narrow 1 2 2 = some value ∧ value.wert = 2) ∧
    narrow 1 2 3 = none :=
  ⟨(narrowResult 1 2 2).1.mpr rfl, (narrowResult 1 2 3).2.mpr rfl⟩

end Gabbro.Core.Ast.InternalState
