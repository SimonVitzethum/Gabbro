module
public import Core.Ast.Declaration.AsyncFrame
import Core.Ast.Semantik.Pflichten
public import Core.Ast.Tree.Liveness
public import Core.Ast.Semantik.Runtime.Faden.Autoritaet
import Core.Ast.Semantik.Runtime.ValueCoercion

@[expose] public section
namespace Gabbro.Core.Ast.Semantik
open Maschine Sicherheit

/-- The proposed poll prologue uses two existing private instructions. At the
    continuation entry the payload has reached the locals and the dispatch
    temporary no longer yields a frame. A lowering must put the overwrite at
    every branch offset and prove that this temporary is private to the
    prologue. Authority transfer and source-level linearity are separate
    obligations. -/
def AsyncFrameTransferAussage : Prop :=
  ∀ (layout : AsyncFrameLayout) (slot : Nat) (phase : Fin layout.cases.length)
    (payload : Wert ((layout.cases.get phase).getD .productEnd)) (frame poll : Rahmen),
    variantActual (layout.cases.get phase) (frame.temp slot) = some payload →
    poll.temp slot = ((layout.save slot phase).auswerten frame).temp slot →
    ∃ offset, layout.branches[phase.val]? = some (offset, (layout.cases.get phase).isSome) ∧
      let resumed := (layout.resume slot).auswerten poll
      let next := (AsyncFrameLayout.clearDispatch slot).auswerten resumed
      next.pc = poll.pc + offset + 1 ∧
      next.lokale = (if (layout.cases.get phase).isSome
        then variantPayload (layout.cases.get phase) payload :: poll.lokale else poll.lokale) ∧
      (next.temp slot).bind (wertAls layout.type) = none ∧
      ∀ other, other ≠ slot → next.temp other = poll.temp other

theorem asyncFrameTransfer : AsyncFrameTransferAussage := by
  intro layout slot phase payload frame poll actual same
  obtain ⟨_, offset, branch, resume⟩ := asyncFrameResume layout slot phase payload frame actual
  refine ⟨offset, branch, ?_⟩
  dsimp only
  rw [resume poll same]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [AsyncFrameLayout.clearDispatch, Befehl.auswerten, Rahmen.schreibe,
      Function.update_self, Option.bind_some]
    change (wertAls (variantValueType layout.tag (layout.phases.map AsyncPhase.label)
      layout.cases) ⟨.bool, false⟩) = none
    have distinct : Ty.bool ≠ variantValueType layout.tag
        (layout.phases.map AsyncPhase.label) layout.cases := by
      intro eq
      cases eq
    unfold variantValueType at distinct
    simp only [variantValueType, wertAls, dif_neg distinct]
  · intro other distinct
    exact Function.update_of_ne distinct _ _

/-- Both payload shapes are admitted by the same prologue. Choosing the
    post-save frame as the poll frame exhibits the two transfer premises
    jointly without requiring a compiler run. -/
def AsyncFrameTransferErfuellbarAussage : Prop :=
  ∃ (layout : AsyncFrameLayout) (present empty : Fin layout.cases.length) (frame : Rahmen),
    present ≠ empty ∧ (layout.cases.get present).isSome = true ∧
      (layout.cases.get empty).isSome = false ∧
      ∀ phase, phase = present ∨ phase = empty →
        ∃ (payload : Wert ((layout.cases.get phase).getD .productEnd)) (poll : Rahmen),
          variantActual (layout.cases.get phase) (frame.temp 0) = some payload ∧
          poll.temp 0 = ((layout.save 0 phase).auswerten frame).temp 0

theorem asyncFrameTransfer_erfuellbar : AsyncFrameTransferErfuellbarAussage := by
  obtain ⟨layout, present, empty, frame, distinct, payload, noPayload, has, lacks, take, skip⟩ :=
    asyncFrameResume_erfuellbar
  refine ⟨layout, present, empty, frame, distinct, has, lacks, ?_⟩
  intro phase h
  rcases h with h | h
  · subst phase
    exact ⟨payload, (layout.save 0 present).auswerten frame, take, rfl⟩
  · subst phase
    exact ⟨noPayload, (layout.save 0 empty).auswerten frame, skip, rfl⟩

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

/-- The frame payload contains one field for every selected position in order. -/
def saveLiveLocals : List Bool → List (Option Dynamisch) → List (Option Dynamisch)
  | [], _ => []
  | true :: rest, values => values.head?.join :: saveLiveLocals rest values.tail
  | false :: rest, values => saveLiveLocals rest values.tail

/-- Rebuild the stack in lexical order, leaving omitted positions empty. -/
def restoreLiveLocals : List Bool → List (Option Dynamisch) → List (Option Dynamisch)
  | [], _ => []
  | true :: rest, saved => saved.head?.join :: restoreLiveLocals rest saved.tail
  | false :: rest, saved => none :: restoreLiveLocals rest saved

theorem saveLiveLocals_length (mask : List Bool) (values : List (Option Dynamisch)) :
    (saveLiveLocals mask values).length = (mask.filter id).length := by
  induction mask generalizing values with
  | nil => rfl
  | cons bit mask ih =>
    cases bit with
    | false => exact ih values.tail
    | true => exact congrArg Nat.succ (ih values.tail)

theorem restore_saveLiveLocals_at (mask : List Bool) (values : List (Option Dynamisch)) (slot : Nat) :
    (restoreLiveLocals mask (saveLiveLocals mask values))[slot]?.join =
      if mask[slot]?.getD false then values[slot]?.join else none := by
  induction mask generalizing values slot with
  | nil => cases slot <;> rfl
  | cons bit mask ih =>
    cases slot with
    | zero => cases bit <;> cases values <;> rfl
    | succ slot =>
      cases bit <;> cases values <;> exact ih _ slot

def AsyncResumeLocalsAussage : Prop :=
  ∀ (result : Option (Ty .value)) (before after : Scope) (continuation : Block result before after)
    (liveAfter : Finset Nat) (frame : Rahmen),
    let mask := continuation.suspensionMask liveAfter
    let saved := saveLiveLocals mask frame.lokale
    saved.length = (mask.filter id).length ∧ ∀ slot, slot < before.length →
      (restoreLiveLocals mask saved)[slot]?.join =
        if slot ∈ continuation.liveBefore liveAfter then frame.lokale[slot]?.join else none

theorem asyncResumeLocals : AsyncResumeLocalsAussage := by
  intro result before after continuation liveAfter frame
  refine ⟨saveLiveLocals_length _ _, ?_⟩
  intro slot inScope
  rw [restore_saveLiveLocals_at]
  simp only [Block.suspensionMask, List.getElem?_map, List.getElem?_range inScope,
    Option.map_some, Option.getD_some, decide_eq_true_eq]

theorem asyncResumeLocals_erfuellbar :
    ∃ (scope : Scope) (continuation : Block (some .bool) scope scope) (frame : Rahmen)
      (liveAfter : Finset Nat),
      continuation.suspensionMask liveAfter = [false, true] ∧
      saveLiveLocals (continuation.suspensionMask liveAfter) frame.lokale = [some ⟨.bool, true⟩] ∧
      restoreLiveLocals (continuation.suspensionMask liveAfter)
        (saveLiveLocals (continuation.suspensionMask liveAfter) frame.lokale) =
          [none, some ⟨.bool, true⟩] := by
  let x : Identifier := keywordName 'x' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let y : Identifier := keywordName 'y' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let scope : Scope := [⟨x, .bool, false, false, false⟩, ⟨y, .bool, false, false, false⟩]
  let ref : Local scope .bool := .there .here
  let value : Expr scope .bool := .variable ref
    ⟨trivial, (by intro h; cases h), trivial⟩ (directName_of_singleton (name := y) rfl).1
  let continuation : Block (some .bool) scope scope := .step (.ret rfl value trivial) .done
  let frame := { Rahmen.start [] with lokale := [some ⟨.bool, false⟩, some ⟨.bool, true⟩] }
  exact ⟨scope, continuation, frame, ∅, rfl, rfl, rfl⟩

/-- Pending hands the saved continuation to its holder. Ready hands the
    result to its recipient. The source of authority is the polling context. -/
inductive AsyncPollHandoff where
  | pending (holder : Kontext) (mask : List Bool)
  | ready (recipient : Kontext) (value : Option Dynamisch)

def AsyncPollHandoff.recipient : AsyncPollHandoff → Kontext
  | .pending holder _ => holder
  | .ready recipient _ => recipient

def AsyncPollHandoff.values (handoff : AsyncPollHandoff) (frame : Rahmen) : List (Option Dynamisch) :=
  match handoff with
  | .pending _ mask => saveLiveLocals mask frame.lokale
  | .ready _ value => [value]

def AsyncPollHandoff.handles (handoff : AsyncPollHandoff) (frame : Rahmen) : List Griff :=
  (handoff.values frame).filterMap fun value =>
    ((value.bind (wertAls .ownedRegion)).map fun (object : Nat) => ⟨object, 0⟩)

def AsyncPollHandoff.authorized (handoff : AsyncPollHandoff) (s : Zustand) (worker : Kontext) : Prop :=
  worker ≠ handoff.recipient ∧
    ∀ g ∈ handoff.handles (s.lokal worker),
      s.rechte.Gueltig g ∧ s.buchung.haelt worker g .freigeben

def AsyncPollHandoff.move (handoff : AsyncPollHandoff) (s : Zustand) (worker : Kontext)
    (_authorized : handoff.authorized s worker) : Zustand :=
  let holdings := s.buchung.uebergeben worker handoff.recipient (handoff.handles (s.lokal worker))
  { s with buchung := { s.buchung with haelt := holdings } }

/-- Transferred handles stay valid, move their rights exactly once, and leave
    the rest of the ledger alone. Both outcomes preserve exclusive authority. -/
def AsyncPollAuthorityAussage : Prop :=
  ∀ (handoff : AsyncPollHandoff) (s : Zustand) (worker : Kontext)
    (allowed : handoff.authorized s worker),
    let moved := handoff.move s worker allowed
    let handles := handoff.handles (s.lokal worker)
    moved.rechte = s.rechte ∧
    (∀ g ∈ handles, ∀ right, s.buchung.haelt worker g right →
      moved.rechte.Gueltig g ∧ moved.buchung.haelt handoff.recipient g right ∧
        ¬ moved.buchung.haelt worker g right) ∧
    (∀ g ∉ handles, ∀ actor right, moved.buchung.haelt actor g right ↔ s.buchung.haelt actor g right) ∧
    (∀ actor, actor ≠ worker → actor ≠ handoff.recipient → ∀ g right,
      moved.buchung.haelt actor g right ↔ s.buchung.haelt actor g right) ∧
    (s.buchung.Eindeutig → moved.buchung.Eindeutig)

theorem asyncPollAuthority : AsyncPollAuthorityAussage := by
  intro handoff s worker allowed
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro g member right held
    exact ⟨(allowed.2 g member).1, Buchung.uebergeben_an _ _ _ _ member right held,
      Buchung.uebergeben_von _ _ allowed.1 member right⟩
  · intro g excluded actor right
    exact Buchung.uebergeben_ausser _ _ _ excluded actor right
  · intro actor notWorker notRecipient g right
    exact Buchung.uebergeben_andere _ _ notWorker notRecipient g right
  · intro unique
    exact Buchung.uebergeben_eindeutig _ _ _ _ unique

theorem asyncPollAuthority_erfuellbar (initial : Zustand) :
    ∃ (s : Zustand) (worker holder recipient : Kontext) (g : Griff) (value : Option Dynamisch),
      let pending := AsyncPollHandoff.pending holder [true]
      let ready := AsyncPollHandoff.ready recipient value
      pending.handles (s.lokal worker) = [g] ∧ ready.handles (s.lokal worker) = [g] ∧
        pending.authorized s worker ∧ ready.authorized s worker ∧ s.buchung.Eindeutig := by
  let worker := Kontext.faden 0
  let holder := Kontext.faden 1
  let recipient := Kontext.faden 2
  let handle : Griff := ⟨0, 0⟩
  let value : Option Dynamisch := some ⟨.ownedRegion, (0 : Nat)⟩
  let s : Zustand := { initial with
    lokal := Function.update initial.lokal worker { initial.lokal worker with lokale := [value] }
    rechte := ⟨fun _ => true, fun _ => 0⟩
    buchung := { initial.buchung with haelt := fun actor g right =>
      actor = worker ∧ g = handle ∧ right = .freigeben } }
  have pending : (AsyncPollHandoff.pending holder [true]).handles (s.lokal worker) = [handle] := by
    have localFrame : s.lokal worker = { initial.lokal worker with lokale := [value] } := by
      exact Function.update_self worker { initial.lokal worker with lokale := [value] } initial.lokal
    rw [localFrame]
    rfl
  have ready : (AsyncPollHandoff.ready recipient value).handles (s.lokal worker) = [handle] := rfl
  refine ⟨s, worker, holder, recipient, handle, value, pending, ready, ?_, ?_, ?_⟩
  · refine ⟨(fun equal => Nat.zero_ne_one (Kontext.faden.inj equal)), ?_⟩
    intro g member
    rw [pending] at member
    cases List.mem_singleton.mp member
    exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · refine ⟨(fun equal => Nat.noConfusion (Kontext.faden.inj equal)), ?_⟩
    intro g member
    rw [ready] at member
    cases List.mem_singleton.mp member
    exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · intro actor other g right exclusive held otherHeld
    exact held.1.trans otherHeld.1.symm

end Gabbro.Core.Ast.Semantik
