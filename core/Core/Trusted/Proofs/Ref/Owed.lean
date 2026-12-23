module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.Given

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
      exact mem_given.mpr (Or.inl rfl)
  | @protect k c via cap shp hk _ hl hg ih =>
    rw [after_step hk]
    simp only [Step.apply, upd, ↓reduceIte]
    exact List.mem_map.mpr ⟨cap, ih, if_pos ⟨hl.symm, hg.symm⟩⟩
  | force hk hne _ ih =>
    rw [after_step hk]
    simp only [Step.apply, upd, if_neg (Ne.symm hne), ↓reduceIte]
    exact List.mem_append_left _ ih
  | used _ _ _ _ h _ => exact h

/-- A context of the program that uses a returned cell owes it: whoever gave it the handle, using a cell a context of
    the program created makes every handle of it the context still holds owed. -/
theorem owes_of_use {init : State} {steps : Run} {k : Nat} {st : Step} {cap : Cap} {cell : Cell}
    (hk : steps[k]? = some st) (hu : st.capUsed = some cap)
    (hc : (init.after (steps.take k)).cells cap.loc = some cell) (hg : cap.gen = cell.gen)
    (hh : cap ∈ (init.after (steps.take (k + 1))).held st.ctx)
    (hs : (init.after (steps.take k)).started ((init.after (steps.take k)).creator cap.loc cap.gen) = true) :
    Owes init steps (k + 1) st.ctx cap :=
  .used hk (Or.inl ⟨cap, hu, rfl⟩) hc hg hh hs

/-- The run that hid a leak before `used`: a context creates a cell, grants it to an outside party (context `7`, never
    started), is granted it back, writes it and holds it still. -/
def returnedRun : Run :=
  let cap : Cap := { loc := 8, gen := 0, write := true }
  [.alloc 0 8 1 0 .data 0 0 (fun o => if o = 0 then some (0, 1) else none) false 0,
    .grant 0 7 cap none 0, .grant 7 0 cap none 0,
    .access 0 cap { ctx := 0, loc := 8, kind := .write, order := .rlx, value := 5, rf := none, label := 0, ty := 0,
                    width := 1 } none 0]

/-- After the use the context owes the returned cell, whatever comes after. -/
theorem returnedRun_owes (t : Run) :
    Owes (State.empty fun _ => 0) (returnedRun ++ t) 4 0 { loc := 8, gen := 0, write := true } := by
  refine Owes.used (k := 3) (st := .access 0 { loc := 8, gen := 0, write := true }
      { ctx := 0, loc := 8, kind := .write, order := .rlx, value := 5, rf := none, label := 0, ty := 0, width := 1 }
      none 0) (cell := ⟨1, 0, 0, 0, .data, 0, .live,
    fun o => if o = 0 then some (0, 1) else none, false⟩)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact Or.inl ⟨_, rfl, rfl⟩
  · rfl
  · rfl
  · exact List.mem_cons_self
  · rfl

/-- So a run that ends the context there leaks. -/
theorem returnedRun_leaks : ¬ LeakFree (State.empty fun _ => 0) (returnedRun ++ [.endCtx 0 0]) := fun h =>
  (h 4 (.endCtx 0 0) rfl).1 { loc := 8, gen := 0, write := true } (returnedRun_owes _) _ rfl rfl
    ⟨rfl, fun h => by change none = some _ at h; cases h⟩ rfl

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
    context of the program, owes after it was owed before. -/
theorem owes_before_outside {init : State} {steps : Run} {k : Nat} {d c' : Ctx} {cap' : Cap}
    (hk : (∃ a shp, steps[k]? = some (.grant d c' cap' a shp)) ∨ ∃ shp, steps[k]? = some (.share d c' cap' shp))
    (hd : (init.after (steps.take k)).started d = false) {c : Ctx} {cap : Cap} (hcd : c ≠ d)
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
  | used hs _ _ _ _ _ =>
    rcases hk with ⟨a, shp, hk⟩ | ⟨shp, hk⟩ <;> (rw [hk] at hs; cases hs; exact absurd rfl hcd)

end Gabbro.Core.Ref
