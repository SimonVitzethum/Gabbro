module

public import Core.Sicherheit.Base.Impl.System.Group.AllRules
public import Core.Sicherheit.Base.Impl.System.Refines

/-
  Generic refinement combinators and the group-level proofs that instantiate the refinement
  obligation on every field of the combined rule record.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A rule that fires at one triple is not the closed rule. -/
theorem fires_neNoRule (rule : GroupRule) (s t : BaseSystem) (e : Option BaseEvent)
    (h : rule s e t) : rule ≠ noRule := by
  intro heq
  rw [heq] at h
  exact h

/-- Refinement is preserved by an existential over rule parameters. -/
theorem existsRefines {α : Type} (f : α → GroupRule)
    (h : ∀ p, GroupRuleRefinesAussage (f p)) :
    GroupRuleRefinesAussage (fun s e t => ∃ p, f p s e t) := by
  intro s t e ⟨p, hr⟩
  exact h p s t e hr

/-- Refinement is preserved by a disjunction of rules. -/
theorem orRefines (r₁ r₂ : GroupRule)
    (h₁ : GroupRuleRefinesAussage r₁) (h₂ : GroupRuleRefinesAussage r₂) :
    GroupRuleRefinesAussage (fun s e t => r₁ s e t ∨ r₂ s e t) := by
  intro s t e hr
  exact hr.elim (h₁ s t e) (h₂ s t e)

/-- A `ruleFrom` whose success applies its reference step refines. -/
theorem ruleFromStepRefines (P : BaseSystem → Prop) (step : Ref.Step) (k : ErrorKind) :
    GroupRuleRefinesAussage (Group.ruleFrom P (some step) (fun u => Group.applyStep u step) k) := by
  intro s t e hr
  rcases hr with ⟨hP, he, ht⟩ | ⟨hnot, he, ht⟩
  · left
    refine ⟨step, ?_, ?_⟩
    · rw [he]
      rfl
    · rw [ht]
      exact Group.applyStep_toRef s step
  · right
    rw [he]
    refine ⟨rfl, ?_⟩
    rw [ht]

/-- A silent `ruleFrom` that leaves the projection unchanged refines. -/
theorem ruleFromSilentRefines (P : BaseSystem → Prop) (F : BaseSystem → BaseSystem) (k : ErrorKind)
    (hF : ∀ s, (F s).toRef = s.toRef) :
    GroupRuleRefinesAussage (Group.ruleFrom P none F k) := by
  intro s t e hr
  right
  rcases hr with ⟨_, he, ht⟩ | ⟨_, he, ht⟩
  · simp only [Option.map_none] at he
    subst e
    exact ⟨rfl, by rw [ht, hF]⟩
  · rw [he]
    exact ⟨rfl, by rw [ht]⟩

/-- An invisible rule whose successor keeps the projection refines. -/
theorem invisibleRefines (P : BaseSystem → Prop) (F : BaseSystem → BaseSystem) (k : ErrorKind)
    (hF : ∀ s, (F s).toRef = s.toRef) :
    GroupRuleRefinesAussage (Group.invisibleRule P F k) := by
  intro s t e hr
  right
  rcases hr with ⟨_, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    exact ⟨rfl, by rw [ht, hF]⟩
  · rw [he]
    exact ⟨rfl, by rw [ht]⟩

/-- A rule with a complete reference-compatibility contract refines; the silent-success case is
    discharged by the caller. -/
theorem compatRefines (rule : GroupRule)
    (hcomp : ∀ s e t, rule s e t → ToRefCompatAussage s t e)
    (hsilent : ∀ s t, rule s none t → t.toRef = s.toRef) :
    GroupRuleRefinesAussage rule := by
  intro s t e hr
  by_cases hsel : ∃ st, BaseEvent.toRefOpt e = some st
  · rcases hsel with ⟨st, hst⟩
    left
    exact ⟨st, hst, ((hcomp s e t hr).1 st hst).1⟩
  · right
    refine ⟨?_, ?_⟩
    · cases e with
      | none => rfl
      | some ev =>
          cases ev with
          | ref step => exact False.elim (hsel ⟨step, rfl⟩)
          | error k => rfl
    · cases e with
      | none => exact hsilent s t hr
      | some ev =>
          cases ev with
          | ref step => exact False.elim (hsel ⟨step, rfl⟩)
          | error k =>
              have ht := (hcomp s (some (BaseEvent.error k)) t hr).2 k rfl
              rw [ht]



/-- One guarded memory step refines. -/
theorem memStepRuleRefines (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) (step : Ref.Step) :
    GroupRuleRefinesAussage (Memory.memStepRule shape prop kind step) := by
  intro s t e hr
  rcases hr with ⟨_, he, ht⟩ | ⟨_, he, ht⟩
  · left
    refine ⟨step, ?_, ?_⟩
    · rw [he]
      rfl
    · rw [ht]
      exact Memory.applyRefStep_toRef s step
  · right
    rw [he]
    exact ⟨rfl, by rw [ht]⟩


/-- The success branch of one guarded memory step refines. -/
theorem memStepSuccessRefines (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (step : Ref.Step) :
    GroupRuleRefinesAussage (fun s e t =>
      Memory.memGuard shape prop s step ∧ e = some (BaseEvent.ref step) ∧
        t = Memory.applyRefStep s step) := by
  intro s t e hr
  left
  refine ⟨step, ?_, ?_⟩
  · rw [hr.2.1]
    rfl
  · rw [hr.2.2]
    exact Memory.applyRefStep_toRef s step

/-- The error branch of one guarded memory step refines. -/
theorem memStepErrorRefines (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) (step : Ref.Step) :
    GroupRuleRefinesAussage (fun s e t =>
      ¬ Memory.memGuard shape prop s step ∧ e = some (BaseEvent.error (kind s step)) ∧ t = s) := by
  intro s t e hr
  right
  refine ⟨?_, ?_⟩
  · rw [hr.2.1]
    rfl
  · rw [hr.2.2]


/-- A success branch that emits its reference step refines when its successor projects correctly. -/
theorem branchStepRefines (P : BaseSystem → Prop) (step : Ref.Step) (F : BaseSystem → BaseSystem)
    (hF : ∀ s, (F s).toRef = Ref.Step.apply s.toRef step) :
    GroupRuleRefinesAussage (fun s e t => P s ∧ e = some (BaseEvent.ref step) ∧ t = F s) := by
  intro s t e hr
  left
  refine ⟨step, ?_, ?_⟩
  · rw [hr.2.1]
    rfl
  · rw [hr.2.2]
    exact hF s

/-- An error branch with an unchanged successor refines. -/
theorem branchErrorRefines (P : BaseSystem → Prop) (F : BaseSystem → BaseSystem) (k : ErrorKind)
    (hF : ∀ s, (F s).toRef = s.toRef) :
    GroupRuleRefinesAussage (fun s e t => ¬ P s ∧ e = some (BaseEvent.error k) ∧ t = F s) := by
  intro s t e hr
  right
  refine ⟨?_, ?_⟩
  · rw [hr.2.1]
    rfl
  · rw [hr.2.2]
    exact hF s



end Gabbro.Core.Base.Impl
