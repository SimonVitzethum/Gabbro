module

public import Core.Trusted.Properties2

/-
  What a context owes on A: an owed handle is held, the leak and race obligations over all held handles give
  those over the owed ones, and a grant or a share by an outside party makes no handle owed.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The state after one more step of a run. -/
theorem after_step {init : State} {steps : Run} {k : Nat} {st : Step} (hk : steps[k]? = some st) :
    init.after (steps.take (k + 1)) = st.apply (init.after (steps.take k)) := by
  rw [List.take_succ, hk]
  simp only [State.after, Option.toList, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- An owed handle is held. -/
theorem Owes.held {init : State} {steps : Run} {k : Nat} {c : Ctx} {cap : Cap} (h : Owes init steps k c cap) :
    cap ∈ (init.after (steps.take k)).held c := by
  induction h with
  | start h => simpa only [List.take_zero, State.after, List.foldl_nil] using h
  | keep _ h _ => exact h
  | @made k st cap size hk hext hw hg =>
    rw [after_step hk]
    obtain ⟨l, g, w⟩ := cap
    dsimp only at hw hg hext
    subst hw hg
    cases st <;> simp only [Step.allocExtent, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hext
    all_goals
      obtain ⟨rfl, rfl⟩ := hext
      simp only [Step.apply, Step.ctx, upd, ↓reduceIte]
      exact List.mem_cons_self
  | give hk _ =>
    rcases hk with ⟨a, shp, hk⟩ | ⟨shp, hk⟩ <;> rw [after_step hk] <;> simp only [Step.apply, upd, ↓reduceIte] <;>
      exact List.mem_cons_self
  | @protect k c via cap shp hk _ hl hg ih =>
    rw [after_step hk]
    simp only [Step.apply, upd, ↓reduceIte]
    exact List.mem_map.mpr ⟨cap, ih, if_pos ⟨hl.symm, hg.symm⟩⟩
  | force hk hne _ ih =>
    rw [after_step hk]
    simp only [Step.apply, upd, if_neg (Ne.symm hne), ↓reduceIte]
    exact List.mem_append_right _ ih

/-- The leak obligation of a step over every handle the context holds. -/
def leakFreeAtAll (s : State) : Step → Prop := leakFreeAt (fun c cap => cap ∈ s.held c) s

/-- A run that leaks no held handle leaks no owed one. -/
theorem leakFree_of_all {init : State} {steps : Run} (h : AllSteps init steps leakFreeAtAll) :
    LeakFree init steps := by
  intro k st hk
  have hl := h k st hk
  cases st with
  | endCtx c shp => exact ⟨fun cap ho => hl.1 cap ho.held, hl.2⟩
  | switchDomain c d shp => exact ⟨fun cap ho => hl.1 cap ho.held, hl.2⟩
  | _ => exact hl

/-- What an outside party (never started) grants or shares is not owed: whatever the receiver, or any other
    context, owes after it was owed before. -/
theorem owes_before_outside {init : State} {steps : Run} {k : Nat} {d c' : Ctx} {cap' : Cap}
    (hk : (∃ a shp, steps[k]? = some (.grant d c' cap' a shp)) ∨ ∃ shp, steps[k]? = some (.share d c' cap' shp))
    (hd : (init.after (steps.take k)).started d = false) {c : Ctx} {cap : Cap}
    (h : Owes init steps (k + 1) c cap) : Owes init steps k c cap := by
  cases h with
  | keep h _ => exact h
  | made hs hext _ _ =>
    rcases hk with ⟨a, shp, hk⟩ | ⟨shp, hk⟩ <;> (rw [hk] at hs; cases hs; cases hext)
  | give hs hst =>
    rcases hk with ⟨a, shp, hk⟩ | ⟨shp, hk⟩ <;> rcases hs with ⟨b, shp', hs⟩ | ⟨shp', hs⟩ <;>
      (rw [hk] at hs; cases hs) <;> (rw [hd] at hst; cases hst)
  | protect hs _ _ _ => rcases hk with ⟨a, shp, hk⟩ | ⟨shp, hk⟩ <;> (rw [hk] at hs; cases hs)
  | force hs _ _ => rcases hk with ⟨a, shp, hk⟩ | ⟨shp, hk⟩ <;> (rw [hk] at hs; cases hs)

end Gabbro.Core.Ref
