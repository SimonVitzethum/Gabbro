module

public import Core.Sicherheit.Base.Impl.System.Rules
public import Core.Sicherheit.Base.Impl.System.ToRef

/-
  Shared shape for the BExternal part-3 rules. Every success step of an invisible construct emits no
  event and leaves the `Ref` projection unchanged; its error step emits `BaseEvent.error` and leaves
  the whole system unchanged. The two visibility modes (`Ref` step vs. stutter) are kept apart so
  that the later `impl_refines_ref` has one place to look per construct.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

/-- A rule whose success step is invisible to `Ref`: no event and a state with an unchanged
    projection. The error step emits `kind` and leaves the state untouched. -/
def invisibleRule (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) : GroupRule := fun s e t =>
  (ok s ∧ e = none ∧ t = after s) ∨ (¬ ok s ∧ e = some (.error kind) ∧ t = s)

/-- The common obligations of an invisible rule: success/error decomposition, completeness of the
    error case, unchanged projection and a caller-supplied frame predicate for the success step. -/
def InvisibleAussage (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) (frameP : BaseSystem → BaseSystem → Prop) : Prop :=
  (∀ s e t, invisibleRule ok after kind s e t →
      (ok s ∧ e = none ∧ t = after s) ∨ (¬ ok s ∧ e = some (.error kind) ∧ t = s)) ∧
  (∀ s t, invisibleRule ok after kind s (some (.error kind)) t ↔ t = s ∧ ¬ ok s) ∧
  (∀ s e t, invisibleRule ok after kind s e t → BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) ∧
  (∀ s t, invisibleRule ok after kind s none t → frameP s t)

/-- The proof of the common obligations from an unchanged-projection and a frame premise. -/
theorem invisibleAussage (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) (frameP : BaseSystem → BaseSystem → Prop)
    (hafter : ∀ s, (after s).toRef = s.toRef) (hframe : ∀ s, frameP s (after s)) :
    InvisibleAussage ok after kind frameP := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s e t h
    exact h
  · intro s t
    constructor
    · intro h
      rcases h with h | h
      · cases h.2.1
      · exact ⟨h.2.2, h.1⟩
    · intro h
      exact Or.inr ⟨h.2, rfl, h.1⟩
  · intro s e t h
    rcases h with h | h
    · rw [h.2.1]
      constructor
      · rfl
      · rw [h.2.2, hafter]
    · rw [h.2.1]
      constructor
      · rfl
      · rw [h.2.2]
  · intro s t h
    rcases h with h | h
    · rw [h.2.2]
      exact hframe s
    · cases h.2.1

/-- The error case of an invisible rule is complete: an error event occurs exactly when the success
    precondition fails. -/
theorem invisibleRule_error_iff (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) (s t : BaseSystem) :
    invisibleRule ok after kind s (some (.error kind)) t ↔ t = s ∧ ¬ ok s := by
  constructor
  · intro h
    rcases h with h | h
    · cases h.2.1
    · exact ⟨h.2.2, h.1⟩
  · intro h
    exact Or.inr ⟨h.2, rfl, h.1⟩

/-- Both outcomes of an invisible rule are invisible to `Ref` and keep the projection. -/
theorem invisibleRule_toRef (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) (hafter : ∀ s, (after s).toRef = s.toRef) (s t : BaseSystem)
    (e : Option BaseEvent) (h : invisibleRule ok after kind s e t) :
    BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef := by
  rcases h with h | h
  · rw [h.2.1]
    exact ⟨rfl, by rw [h.2.2, hafter]⟩
  · rw [h.2.1]
    exact ⟨rfl, by rw [h.2.2]⟩

/-- A successful invisible step obeys the caller's frame predicate. -/
theorem invisibleRule_frame (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) (frameP : BaseSystem → BaseSystem → Prop)
    (hframe : ∀ s, frameP s (after s)) (s t : BaseSystem)
    (h : invisibleRule ok after kind s none t) : frameP s t := by
  rcases h with h | h
  · rw [h.2.2]
    exact hframe s
  · cases h.2.1

end Gabbro.Core.Base.Impl.Group
