module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.FollowB

/-
  Two adversaries of B that each play a sequence of plain events: they decide alike where their sequences look alike
  event by event (`playing_alike`, `playing_low`), and one of them decides from its view (`playing_blind`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {ev ev' : Nat → Ev} {fresh : Bool} {decl : Decl}

theorem no_some {α : Type} {o : Option α} {a : α} {P : Prop} (h : o = none) (h' : o = some a) : P :=
  nomatch h.symm.trans h'

/-- A plain event allocates nothing, glitches nothing and reads no memory. -/
theorem plain_quiet {e : Ev} (h : e.plain = true) : allocBaseB e = none ∧ allocGenB e = none ∧ glitchOfB e = none ∧
    allocOutcomeB e = none ∧ allocContentB e = none ∧ e.told = none ∧ ∀ d x, staleB d x e = [] := by
  unfold Ev.plain at h
  split at h <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ | cases h

theorem playing_left {k : Nat} (hp : ∀ i, (ev i).plain = true) :
    SameLeftB (playing dom dur ev (history dom dur ev k)) (playing dom dur ev' (history dom dur ev' k))
      (some (ev k)) (some (ev' k)) := by
  refine ⟨?_, fun p q h _ => ?_⟩
  · rw [playing, playing, history_length, history_length]
    rfl
  · exact no_some (plain_quiet (hp k)).2.2.2.2.1 h

/-- **Two sequences that look alike event by event, but for one private answer at the start.** -/
theorem playing_alike (hp : ∀ i, (ev i).plain = true) (hp' : ∀ i, (ev' i).plain = true)
    (hs : Fated fresh decl ev) (hs' : Fated fresh decl ev') {E : Execution → Prop} {shared : Nat → Bool}
    {wall : List (Ctx × Nat) → Nat} {isolated : Nat → Bool} {ℓ : Nat} {free : Option (Nat × Nat)}
    (h1 : ∀ k, progCtx decl (ev k) = progCtx decl (ev' k) ∧
      (progCtx decl (ev k) = none → shapeOf decl (ev k) = shapeOf decl (ev' k)))
    (h2 : ∀ k, privPayloadB decl (ev k) = privPayloadB decl (ev' k) ∨
      k = 0 ∧ ∃ c m, free = some (m.qid, 0) ∧ ev 0 = .recv c m) :
    (playing dom dur ev).AlikeF fresh E decl shared wall isolated ℓ dom free (playing dom dur ev') := by
  intro h h' hr hr' hv _
  have h3 := playing_reached hs hr
  have h4 := playing_reached hs' hr'
  have h5 : h'.length = h.length := by
    have := congrArg List.length hv
    rw [List.length_map, List.length_map] at this
    exact this.symm
  rw [h5] at h4
  generalize h.length = k at h3 h4
  subst h3
  subst h4
  dsimp only
  rw [history_new, history_new]
  obtain ⟨a, b, c, d, e, -, g⟩ := plain_quiet (hp k)
  obtain ⟨-, -, c', -, -, -, -⟩ := plain_quiet (hp' k)
  refine ⟨(h1 k).1, fun _ _ hx => no_some a hx, fun _ _ hx => no_some b hx, c.trans c'.symm,
    fun h _ => congrArg some ((h1 k).2 h), ?_, fun _ _ hx => no_some d hx, fun i x y hx => ?_,
    playing_left hp⟩
  · refine (h2 k).imp_right fun ⟨h6, c₁, m, h7, h8⟩ => ?_
    subst h6
    exact ⟨m.qid, 0, c₁, m, h7, rfl, congrArg some h8, rfl⟩
  · have hx : (staleB decl _ (ev k))[i]? = some x := hx
    rw [g] at hx
    cases hx

theorem playing_blind (hp : ∀ i, (ev i).plain = true) (hs : Fated fresh decl ev) {E : Execution → Prop}
    {shared : Nat → Bool} {wall : List (Ctx × Nat) → Nat} {isolated : Nat → Bool} {ℓ : Nat} :
    (playing dom dur ev).BlindF fresh E decl shared wall isolated ℓ dom :=
  playing_alike hp hp hs hs (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => .inl rfl

/-- **Two sequences whose events are the same to the level `ℓ`** are played alike below that level. -/
theorem playing_low (hp : ∀ i, (ev i).plain = true) (hp' : ∀ i, (ev' i).plain = true)
    (hs : Fated fresh decl ev) (hs' : Fated fresh decl ev') {ℓ : Nat} {Obs : Type} {obs : List Execution → Obs}
    (h1 : ∀ k x x', progCtx decl (ev k) = progCtx decl (ev' k) ∧
      (progCtx decl (ev k) = none → pickB decl ℓ x (ev k) = pickB decl ℓ x' (ev' k))) :
    (playing dom dur ev).SameLowF fresh decl dom ℓ obs (playing dom dur ev') := by
  intro h h' hr hr' _ hv
  have h3 := playing_reached hs hr
  have h4 := playing_reached hs' hr'
  rw [← hv.1] at h4
  generalize h.length = k at h3 h4
  subst h3
  subst h4
  rw [history_new, history_new]
  obtain ⟨a, b, c, d, e, f, g⟩ := plain_quiet (hp k)
  obtain ⟨-, -, c', -, -, -, -⟩ := plain_quiet (hp' k)
  refine ⟨⟨(h1 k (playing dom dur ev []) (playing dom dur ev [])).1, fun _ _ hx => no_some a hx, fun _ _ hx => no_some
      b hx,
    c.trans c'.symm, fun h _ => congrArg some ((h1 k _ _).2 h), fun _ _ hx => no_some d hx,
    fun i x y hx => ?_, playing_left hp⟩, fun _ _ hx => no_some f hx⟩
  have hx : (staleB decl _ (ev k))[i]? = some x := hx
  rw [g] at hx
  cases hx

theorem playing_blindAt (hp : ∀ i, (ev i).plain = true) (hs : Fated fresh decl ev) {ℓ : Nat} {Obs : Type}
    {obs : List Execution → Obs}
    (h1 : ∀ k x x', progCtx decl (ev k) = none → pickB decl ℓ x (ev k) = pickB decl ℓ x' (ev k)) :
    (playing dom dur ev).BlindAtF fresh decl dom ℓ obs :=
  fun h h' hr hr' ho hv => (playing_low hp hp hs hs (fun k x x' => ⟨rfl, h1 k x x'⟩) h h' hr hr' ho hv).1

end Gabbro.Core.Axiomatic
