module

public import Core.Ast.Semantik.Runtime.ExpressionCode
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

/-- A generated frame has a name outside the source identifier alphabet. -/
def AsyncFrameLayout.tag (layout : AsyncFrameLayout) : List Char := ':' :: layout.name.val

theorem AsyncFrameLayout.tag_ne_identifier (layout : AsyncFrameLayout) (name : Identifier) :
    layout.tag ≠ name.val := by
  obtain ⟨head, tail, spelling, first, _⟩ := name.property
  intro same
  have headEq := (List.cons.inj (same.trans spelling)).1
  subst head
  rcases first with letter | underscore
  · rcases letter with lower | upper | extended
    · have impossible : 97 ≤ 58 := lower.1
      omega
    · have impossible : 65 ≤ 58 := upper.1
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at extended
      rcases extended with h | h | h | h | h | h | h <;> cases h
  · cases underscore

def AsyncFrameLayout.type (layout : AsyncFrameLayout) : Ty .value :=
  variantValueType layout.tag (layout.phases.map AsyncPhase.label) layout.cases

def AsyncFrameLayout.branches (layout : AsyncFrameLayout) : List (Nat × Bool) :=
  layout.phases.map fun phase => (phase.offset, phase.payload.isSome)

def AsyncFrameLayout.save (layout : AsyncFrameLayout) (slot : Nat)
    (phase : Fin layout.cases.length) : Befehl :=
  .baueVariante slot layout.tag (layout.phases.map AsyncPhase.label) layout.cases phase

def AsyncFrameLayout.resume (layout : AsyncFrameLayout) (slot : Nat) : Befehl :=
  .waehleVariante slot layout.tag (layout.phases.map AsyncPhase.label) layout.cases layout.branches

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
      (wertAls (variantValueType layout.tag (layout.phases.map AsyncPhase.label) layout.cases)) =
        some (variantInject layout.cases phase payload) := by
    change (poll.temp slot).bind (wertAls layout.type) = _
    rw [value, saved]
    simp only [Rahmen.schreibe, Function.update_self, Option.bind_some]
    exact wertAls_selbst (type := layout.type) _
  change ((Befehl.waehleVariante slot layout.tag (layout.phases.map AsyncPhase.label)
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

/-- The first instruction of each consuming poll arm overwrites the private
    dispatch temporary before the continuation can execute. The Boolean
    sentinel cannot be decoded as the generated frame variant. -/
def AsyncFrameLayout.clearDispatch (slot : Nat) : Befehl :=
  .wahrheitswert slot false

/-- Entry layout for a body with no suspension points. The payload contains
the already evaluated arguments, if any. -/
structure AsyncColdCall where
  name : Identifier
  arguments : Option (Ty .value)

def AsyncColdCall.layout (call : AsyncColdCall) : AsyncFrameLayout :=
  ⟨call.name, [⟨call.name, call.arguments, 1⟩]⟩

def AsyncColdCall.initial (call : AsyncColdCall) : Fin call.layout.cases.length :=
  ⟨0, Nat.zero_lt_succ _⟩

/-- The caller creates a cold frame with the existing private variant instruction. -/
def AsyncColdCall.create (call : AsyncColdCall) (slot : Nat) : Befehl :=
  call.layout.save slot call.initial

/-- The poll entry transfers the saved arguments to the body, then invalidates
the private dispatch temporary before entering the body. -/
def AsyncColdCall.pollCode (call : AsyncColdCall) (slot : Nat) (body : List Befehl) :
    List Befehl :=
  call.layout.resume slot :: AsyncFrameLayout.clearDispatch slot :: body

def AsyncColdCall.ofParameters (name : Identifier) (params : List (Ty .value)) : AsyncColdCall :=
  ⟨name, some (tupleType params)⟩

/-- Decode a frame already in the dispatch temporary and restore the usual
    parameter locals before starting the body. -/
def asyncPollPrologue (name : Identifier) (params : List (Ty .value)) (slot : Nat) : List Befehl :=
  (AsyncColdCall.ofParameters name params).pollCode slot
    [.lesen slot 0, .blockEnde 1, .bindeTupel slot params (params.map fun _ => true),
      AsyncFrameLayout.clearDispatch slot]

/-- An ordinary code entry receives the private frame as one local. Move it
    to the dispatch slot and consume the argument before the poll prologue. -/
def asyncPollBody (name : Identifier) (params : List (Ty .value)) (body : Fragment) : Fragment :=
  ({ Fragment.leer with code := .lesen 0 0 :: .blockEnde 1 :: asyncPollPrologue name params 0 }).anhaengen body

def asyncFunctionHeader (name : Identifier) (params : List (Ty .value))
    (result : Option (Ty .value)) (globals : Nat)
    (effects : Option (List CarrierEffect)) (poll : Fragment) : Befehl :=
  poll.functionHeader name [(AsyncColdCall.ofParameters name params).layout.type]
    result globals false effects

def asyncFunctionFragment (name : Identifier) (params : List (Ty .value))
    (result : Option (Ty .value)) (globals : Nat)
    (effects : Option (List CarrierEffect)) (body : Fragment) : Fragment :=
  let poll := asyncPollBody name params body
  (Fragment.einzel (asyncFunctionHeader name params result globals effects poll)).anhaengen poll

end Gabbro.Core.Ast.Semantik
