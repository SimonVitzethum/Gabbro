module

public import Core.Ast.Semantik.Runtime.Regeln
import Core.Ast.Semantik.Pflichten
import Core.Ast.Semantik.Runtime.ValueCoercion

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine

/-- One arm of the generated poll dispatch. Its payload type is the layout of the
    values saved at this phase, and its offset is relative to the dispatch. -/
structure AsyncPhase where
  label : Identifier
  payload : Option (Ty .value)
  offset : Nat

/-- Derive the variant and branch table from one ordered list of phases. -/
structure AsyncFrameLayout where
  name : Identifier
  phases : List AsyncPhase

def AsyncFrameLayout.cases (layout : AsyncFrameLayout) : List (Option (Ty .value)) :=
  layout.phases.map AsyncPhase.payload

def AsyncFrameLayout.type (layout : AsyncFrameLayout) : Ty .value :=
  variantValueType layout.name.val (layout.phases.map AsyncPhase.label) layout.cases

def AsyncFrameLayout.branches (layout : AsyncFrameLayout) : List (Nat × Bool) :=
  layout.phases.map fun phase => (phase.offset, phase.payload.isSome)

def AsyncFrameLayout.save (layout : AsyncFrameLayout) (slot : Nat)
    (phase : Fin layout.cases.length) : Befehl :=
  .baueVariante slot layout.name.val (layout.phases.map AsyncPhase.label) layout.cases phase

def AsyncFrameLayout.resume (layout : AsyncFrameLayout) (slot : Nat) : Befehl :=
  .waehleVariante slot layout.name.val (layout.phases.map AsyncPhase.label) layout.cases layout.branches

/-- The two existing instructions save the selected payload and resume at the
    corresponding arm. Resume changes only the program counter and, when the arm
    declares a payload, adds that same typed value to the locals. -/
def AsyncFrameResumeAussage : Prop :=
  ∀ (layout : AsyncFrameLayout) (slot : Nat) (phase : Fin layout.cases.length)
    (payload : Wert ((layout.cases.get phase).getD .productEnd)) (frame : Rahmen),
    variantActual (layout.cases.get phase) (frame.temp slot) = some payload →
      let saved := (layout.save slot phase).auswerten frame
      let packed := variantInject layout.cases phase payload
      let payloadValue := variantPayload (layout.cases.get phase) payload
      saved = frame.schreibe slot (some ⟨layout.type, packed⟩) ∧
      ∃ offset, layout.branches[phase.val]? = some (offset, (layout.cases.get phase).isSome) ∧
        ∀ (poll : Rahmen), poll.temp slot = saved.temp slot →
          (layout.resume slot).auswerten poll =
            { poll with
              pc := poll.pc + offset
              lokale := if (layout.cases.get phase).isSome then payloadValue :: poll.lokale else poll.lokale }

theorem asyncFrameResume : AsyncFrameResumeAussage := by
  intro layout slot phase payload frame actual
  dsimp only
  have saved : (layout.save slot phase).auswerten frame =
      frame.schreibe slot (some ⟨layout.type, variantInject layout.cases phase payload⟩) := by
    simp only [AsyncFrameLayout.save, Befehl.auswerten, actual, AsyncFrameLayout.type]
    rfl
  refine ⟨saved, ?_⟩
  have bound : phase.val < layout.phases.length := by
    simpa only [AsyncFrameLayout.cases, List.length_map] using phase.isLt
  let arm := layout.phases[phase.val]
  have branch : layout.branches[phase.val]? = some (arm.offset, (layout.cases.get phase).isSome) := by
    have atPhase : layout.phases[phase.val]? = some arm := List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩
    have payloadType : layout.cases.get phase = arm.payload := by
      change (layout.phases.map AsyncPhase.payload)[phase.val]'phase.isLt = _
      exact List.getElem_map AsyncPhase.payload
    simp only [AsyncFrameLayout.branches, List.getElem?_map, atPhase, Option.map_some, payloadType]
  refine ⟨arm.offset, branch, ?_⟩
  intro poll value
  have packed : (poll.temp slot).bind
      (wertAls (variantValueType layout.name.val (layout.phases.map AsyncPhase.label) layout.cases)) =
        some (variantInject layout.cases phase payload) := by
    change (poll.temp slot).bind (wertAls layout.type) = _
    rw [value, saved]
    simp only [Rahmen.schreibe, Function.update_self, Option.bind_some]
    exact wertAls_selbst (type := layout.type) _
  change ((Befehl.waehleVariante slot layout.name.val (layout.phases.map AsyncPhase.label)
    layout.cases layout.branches).auswerten poll) = _
  simp only [Befehl.auswerten, packed, Id.run, variantCase_inject, branch]
  rfl

/-- The premises cover a real payload arm as well as an arm that saves no values. -/
def AsyncFrameResumeErfuellbarAussage : Prop :=
  ∃ (layout : AsyncFrameLayout) (present empty : Fin layout.cases.length) (frame : Rahmen),
    present ≠ empty ∧
    ∃ (payload : Wert ((layout.cases.get present).getD .productEnd))
      (noPayload : Wert ((layout.cases.get empty).getD .productEnd)),
      (layout.cases.get present).isSome = true ∧ (layout.cases.get empty).isSome = false ∧
      variantActual (layout.cases.get present) (frame.temp 0) = some payload ∧
      variantActual (layout.cases.get empty) (frame.temp 0) = some noPayload

theorem asyncFrameResume_erfuellbar : AsyncFrameResumeErfuellbarAussage := by
  let layout : AsyncFrameLayout :=
    ⟨indexSomeName, [⟨indexSomeName, some .bool, 1⟩, ⟨indexNoneName, none, 2⟩]⟩
  let frame := (Rahmen.start []).schreibe 0 (some ⟨.bool, true⟩)
  refine ⟨layout, ⟨0, Nat.zero_lt_succ _⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩,
    frame, ?_, true, PUnit.unit, rfl, rfl, ?_, rfl⟩
  · intro same
    exact Nat.noConfusion (congrArg Fin.val same)
  · change ((Function.update (Rahmen.start []).temp 0 (some ⟨.bool, true⟩)) 0).bind
      (wertAls .bool) = some true
    simp only [Function.update_self, Option.bind_some]
    exact wertAls_selbst (type := .bool) true

/-- Each frame instruction uses the same local transfer in the ideal and
    implementation rules and executes with an empty protocol trace. -/
def AsyncFrameMachineAussage : Prop :=
  ∀ (layout : AsyncFrameLayout) (slot : Nat) (phase : Fin layout.cases.length)
    (env : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit) (tick : Nat) (context : Kontext) (s : Zustand),
    ∀ b ∈ [layout.save slot phase, layout.resume slot],
      let plan := b.plan (s.lokal context) 0
      let next := b.nach context s
      (∀ plans u, b.ideal context s () plans u ↔ plans = [plan] ∧ u = next) ∧
      (∀ plans u, b.impl context s () plans u ↔ plans = [plan] ∧ u = next) ∧
      FuehrtSchrittAus env tick context s next plan ⟨[], []⟩ next

theorem asyncFrameMachine : AsyncFrameMachineAussage := by
  intro layout slot phase env tick context s b member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  have localStep : b.klasse = .lokal := by
    rcases member with rfl | rfl <;> rfl
  have frameOnly : b.Privat := Or.inl localStep
  refine ⟨b.ideal_privat frameOnly context s (), b.impl_privat frameOnly context s (), ?_⟩
  have executed := b.vollzug env tick context s frameOnly
  rw [b.maschinennach_lokal_ruf (Or.inl localStep)] at executed
  exact executed

end Gabbro.Core.Ast.Semantik
