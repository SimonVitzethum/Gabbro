module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesAHelpers

/-
  Answer provenance fails for the combined rules: the ask rule emits a receive step for a
  registered question without requiring the question id to be on record in `asked`. A state with
  a live question but an empty `asked` list fires the receive and violates `Ref.askProvenanceAt`.
  The rule is left unchanged; the proposed strengthening is to add `m.qid ∈ s.shared.asked` to
  the receive branch of `askRuleAt`, matching `consumeAnswerOk`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

/-- A registered question with no recorded ask. -/
def cxAskQ : BQuestion := ⟨0, 7, 0⟩

/-- An answer to that question. -/
def cxAskM : Ref.Msg := ⟨7, 0, 42⟩

/-- One live context, one registered question, nothing asked or answered. -/
def cxAskState : BaseSystem :=
  { contexts := fun c => if c = 0 then some c0 else none
    domain := fun c => c
    status := fun _ => .running
    shared := { (Shared.empty (fun c => c)) with questions := [cxAskQ] } }

/-- The successor after the answer arrives. -/
def cxAskT : BaseSystem :=
  { cxAskState.applyStep (Ref.Step.recv 0 cxAskM) with
    shared := { (cxAskState.applyStep (Ref.Step.recv 0 cxAskM)).shared with
      questions := dropQuestion cxAskState.shared.questions cxAskQ } }

theorem cxAskCtx : hasContext cxAskState 0 := by
  refine ⟨c0, ?_⟩
  show (if (0 : Nat) = 0 then some c0 else none) = some c0
  rw [if_pos rfl]

theorem cxAskPre : askPre cxAskState 0 :=
  ⟨cxAskCtx, cxAskQ, cxAskQMem, rfl⟩

theorem cxAskQMem : cxAskQ ∈ cxAskState.shared.questions := by
  simp only [cxAskState, cxAskQ, List.mem_singleton]

theorem cxAskFresh : cxAskM ∉ cxAskState.shared.answered := by
  change cxAskM ∉ (Shared.empty (fun c => c)).answered
  simp only [Shared.empty, List.not_mem_nil]

/-- The ask rule fires a receive for the unasked question. -/
theorem cxAskFires :
    allRules.rule BName.ask cxAskState (some (.ref (Ref.Step.recv 0 cxAskM))) cxAskT := by
  show askRule cxAskState (some (.ref (Ref.Step.recv 0 cxAskM))) cxAskT
  refine ⟨0, Or.inl ⟨cxAskPre, Or.inl ⟨cxAskQ, cxAskM, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩⟩⟩
  · exact cxAskQMem
  · rfl
  · rfl
  · rfl
  · exact cxAskFresh

/-- Answer provenance is false over the combined rules: the receive above has no provenance. -/
theorem allRules_askProvenanceAt_false :
    ¬ GroupRulesGuarantee Ref.askProvenanceAt allRules := by
  intro h
  have hf := h BName.ask cxAskState cxAskT (some (.ref (Ref.Step.recv 0 cxAskM))) cxAskFires
  simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt, BaseSystem.toRef,
    cxAskState, cxAskQ, cxAskM, Shared.empty] at hf
  exact absurd hf (by decide)

end Gabbro.Core.Base.Impl
