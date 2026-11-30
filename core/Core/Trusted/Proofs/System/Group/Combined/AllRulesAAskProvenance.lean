module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesAHelpers
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesRefines
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesAAskProvenanceRules

/-
  Answer provenance over the combined rules: every field of `allRules` carries
  `Ref.askProvenanceAt`, with the run consequence and a firing witness for the
  strengthened receive branch of `askRuleAt`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

/-- Every field of the combined record carries answer provenance. -/
theorem allRules_guarantee_askProvenance :
    GroupRulesGuarantee Ref.askProvenanceAt allRules :=
  part3RulesAskProvenance (groupExtRulesAskProvenance (extRulesAskProvenance
    (concRulesAskProvenance (memRulesAskProvenance secRulesAskProvenance))))

/-- The generic run consequence for answer provenance. -/
def SystemRunAskProvenanceAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.askProvenanceAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.AskProvenance s.toRef steps

theorem systemRun_askProvenance : SystemRunAskProvenanceAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.askProvenanceAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.AskProvenance] using hs

/-- A run over the combined rules refines a provenance-correct reference run. -/
def SystemRunAskProvenanceAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.AskProvenance s.toRef steps

theorem systemRun_askProvenance_allRules : SystemRunAskProvenanceAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_askProvenance allRules allRules_refines allRules_guarantee_askProvenance huses

/-- A registered question with its id on record. -/
def fireAskQ : BQuestion := ⟨0, 7, 0⟩

/-- An answer to that question. -/
def fireAskM : Ref.Msg := ⟨7, 0, 42⟩

/-- One live context, one registered question, the question id asked, nothing answered. -/
def fireAskState : BaseSystem :=
  { contexts := fun c => if c = 0 then some c0 else none
    domain := fun c => c
    status := fun _ => .running
    shared := { (Shared.empty (fun c => c)) with
      questions := [fireAskQ]
      asked := [7] } }

/-- The successor after the answer arrives. -/
def fireAskT : BaseSystem :=
  { fireAskState.applyStep (Ref.Step.recv 0 fireAskM) with
    shared := { (fireAskState.applyStep (Ref.Step.recv 0 fireAskM)).shared with
      questions := dropQuestion fireAskState.shared.questions fireAskQ } }

theorem fireAskCtx : hasContext fireAskState 0 := by
  refine ⟨c0, ?_⟩
  show (if (0 : Nat) = 0 then some c0 else none) = some c0
  rw [if_pos rfl]

/-- The strengthened receive branch fires: a registered question with its id on record. -/
theorem askRule_receive_fires :
    ∃ (s : BaseSystem) (c : Ref.Ctx) (q : BQuestion) (m : Ref.Msg)
      (e : Option BaseEvent) (t : BaseSystem),
      q ∈ s.shared.questions ∧ q.ctx = c ∧ q.qid = m.qid ∧ q.label = m.label ∧
      m ∉ s.shared.answered ∧ m.qid ∈ s.shared.asked ∧
      askRuleAt c s e t := by
  have hmem : fireAskQ ∈ fireAskState.shared.questions := by
    simp only [fireAskState, fireAskQ, List.mem_singleton]
  have hfresh : fireAskM ∉ fireAskState.shared.answered := by
    have h : fireAskState.shared.answered = [] := rfl
    rw [h]
    intro hm
    cases hm
  have hasked : fireAskM.qid ∈ fireAskState.shared.asked := by
    show (7 : Nat) ∈ ([7] : List Nat)
    simp only [List.mem_singleton]
  refine ⟨fireAskState, 0, fireAskQ, fireAskM,
    some (.ref (Ref.Step.recv 0 fireAskM)), fireAskT,
    hmem, rfl, rfl, rfl, hfresh, hasked, ?_⟩
  exact Or.inl ⟨⟨fireAskCtx, fireAskQ, hmem, rfl⟩,
    Or.inl ⟨fireAskQ, fireAskM, hmem, rfl, rfl, rfl, hfresh, hasked, rfl, rfl⟩⟩

end Gabbro.Core.Base.Impl
