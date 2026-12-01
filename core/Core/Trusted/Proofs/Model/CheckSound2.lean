module

public import Core.Trusted.Proofs.Model.CheckSound

/-
  Soundness of the race and budget decisions, and of `guardB` as a whole: on a state covered by its
  records, a step that `guardB` admits keeps every per-step guarantee of `Ref`.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

theorem getElem?_append_of_some {α : Type} {l l' : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    (l ++ l')[i]? = some a := by
  have hi : i < l.length := by
    apply Nat.lt_of_not_le
    intro hc
    rw [List.getElem?_eq_none hc] at h
    cases h
  rw [List.getElem?_append_left hi]
  exact h

/-- Happens-before only grows when an event is appended. -/
theorem hb_append {es : List Event} {ev : Event} {i j : Nat} (h : HB es i j) : HB (es ++ [ev]) i j := by
  induction h with
  | po hpo =>
      obtain ⟨hlt, a, b, ha, hb, hc⟩ := hpo
      exact .po ⟨hlt, a, b, getElem?_append_of_some ha, getElem?_append_of_some hb, hc⟩
  | sw hsw =>
      obtain ⟨w, r, hw, hr, hrf, h1, h2, h3⟩ := hsw
      exact .sw ⟨w, r, getElem?_append_of_some hw, getElem?_append_of_some hr, hrf, h1, h2, h3⟩
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- The entry at an index of a list with one event appended: an old entry or the new event. -/
theorem getElem?_append_one {es : List Event} {ev a : Event} {i : Nat} (h : (es ++ [ev])[i]? = some a) :
    es[i]? = some a ∨ (i = es.length ∧ a = ev) := by
  by_cases hi : i < es.length
  · rw [List.getElem?_append_left hi] at h
    exact Or.inl h
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h
    by_cases he : i - es.length = 0
    · rw [he] at h
      have hi' : i = es.length := by omega
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact Or.inr ⟨hi', h.symm⟩
    · have hpos : i - es.length = (i - es.length - 1) + 1 := by omega
      rw [hpos, List.getElem?_cons_succ, List.getElem?_nil] at h
      cases h

/-- Appending an event that conflicts with no earlier event keeps a race-free list race-free. -/
theorem raceFree_append {es : List Event} {ev : Event} (hold : ∀ i j, ¬ Race es i j)
    (hnew : ∀ e ∈ es, ¬ (e.loc = ev.loc ∧ e.ctx ≠ ev.ctx ∧ (e.kind.writes = true ∨ ev.kind.writes = true) ∧
      (e.order.atomic = false ∨ ev.order.atomic = false))) :
    ∀ i j, ¬ Race (es ++ [ev]) i j := by
  intro i j ⟨a, b, ha, hb, ⟨hloc, hctx, hw⟩, hna, hnij, hnji⟩
  rcases getElem?_append_one ha with ha' | ⟨_, rfl⟩ <;> rcases getElem?_append_one hb with hb' | ⟨_, rfl⟩
  · exact hold i j ⟨a, b, ha', hb', ⟨hloc, hctx, hw⟩, hna, fun h => hnij (hb_append h),
      fun h => hnji (hb_append h)⟩
  · exact hnew a (List.mem_of_getElem? ha') ⟨hloc, hctx, hw, hna⟩
  · exact hnew b (List.mem_of_getElem? hb') ⟨hloc.symm, fun h => hctx h.symm, hw.symm, hna.symm⟩
  · exact hctx rfl

theorem not_of_not_decide {p : Prop} [Decidable p] (h : (!decide p) = true) : ¬ p := by
  intro hp
  have hd : decide p = true := decide_eq_true hp
  rw [hd] at h
  cases h

/-- Only an access adds an event. -/
theorem events_apply {s : State} {r : Step} (hr : ∀ c via ev a dur, r ≠ .access c via ev a dur) :
    (Step.apply s r).events = s.events := by
  cases r <;> first | rfl | exact absurd rfl (hr _ _ _ _ _)

theorem raceB_sound {budget : Domain → Option Nat} {k : Book} {s : State} {r : Step}
    (hinv : BookInv budget s k) (h : raceB s r = true) : raceStepProp s r := by
  cases r with
  | access c via ev authBy dur =>
      have he : (Step.apply s (.access c via ev authBy dur)).events = s.events ++ [ev] := rfl
      unfold raceStepProp
      rw [he]
      apply raceFree_append hinv.race
      intro e hmem hc
      simp only [raceB, List.all_eq_true] at h
      exact not_of_not_decide (h e hmem) hc
  | _ =>
      unfold raceStepProp
      rw [events_apply (fun _ _ _ _ _ h => by cases h)]
      exact hinv.race

/-- A step charges time only to the domain of its context. -/
theorem elapsed_apply_other {s : State} {r : Step} {d : Domain} (hd : d ≠ s.dom r.ctx) :
    (Step.apply s r).elapsed d = s.elapsed d := by
  cases r <;> simp only [Step.ctx] at hd <;>
    first | rfl | (simp only [Step.apply, State.charge, upd]; rw [if_neg hd])

theorem budgetB_sound {budget : Domain → Option Nat} {k : Book} {s : State} {r : Step}
    (hinv : BookInv budget s k) (h : budgetB budget s r = true) : budgetStepProp budget s r := by
  intro d b hb
  by_cases hd : d = s.dom r.ctx
  · subst hd
    exact holds_of_decide (optAllB_sound h b hb)
  · rw [elapsed_apply_other hd]
    exact hinv.budget d b hb

/-- A step that `guardB` admits on a state covered by its records keeps every per-step guarantee. -/
theorem guardB_sound {k : Book} {d : Nat} {budget : Domain → Option Nat} {s : State} {r : Step}
    (hinv : BookInv budget s k) (h : guardB k d budget s r = true) : stepGuarantees d budget s r := by
  simp only [guardB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩, h17⟩, h18⟩, h19⟩ := h
  exact ⟨memorySafeB_sound hinv h1, toctouB_sound h2, leakB_sound h3, flowB_sound h4, cryptoB_sound h5,
    erasureB_sound hinv h6, confinementB_sound h7, lockB_sound hinv h8, askB_sound h9, deviceB_sound h10,
    activeB_sound h11, crashB_sound hinv h12, ctB_sound h13, barrierB_sound h14, rightsB_sound h15,
    jumpB_sound h16, takeBackB_sound h17, raceB_sound hinv h18, budgetB_sound hinv h19⟩

end Gabbro.Core.Model
