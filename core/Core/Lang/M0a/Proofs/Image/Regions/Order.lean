module

public import Core.Lang.M0a.Proofs.Image.Legs.Bare
public import Core.Trusted.Proofs.Platform.S.Whole.Units

/-
  Happens-before in the run of an image: all its steps are those of one thread, so of two steps of the thread the one
  that comes first in the trace happens before the other, over crashes too.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.S

variable {img : S.SImage} {hw : S.SHw} {s : S.SState} {tr : S.STrace} {a b c f g i j k n : Nat}

/-- Two steps of one thread. -/
theorem same_thread (h : i < j) (hi : tr.thread i = some k) (hj : tr.thread j = some k) : SHb tr img i j := by
  by_cases hc : CrashBetween tr i j
  · obtain ⟨m, s, h1, h2, h3⟩ := hc
    exact .trans (.sync ⟨h1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, .inl h3⟩)))))))⟩)
      (.sync ⟨h2, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, .inl h3⟩))))))))⟩)
  · exact .po h hi hj hc

theorem inside_of {α : Type} {o : α} {x : Option α} (hx : x = some o) {f : S.SState × S.SEv → Option α}
    (h : x = (tr[i]?).bind f) : i < tr.length := by
  cases hq : tr[i]? with
  | none => rw [h, hq] at hx; cases hx
  | some q => exact (List.getElem?_eq_some_iff.mp hq).1

theorem place_inside {q : S.SState × S.SEv} (h : tr[i]? = some q) : i < tr.length := (List.getElem?_eq_some_iff.mp h).1

theorem thread_inside (h : tr.thread i = some k) : i < tr.length := inside_of h rfl

theorem op_inside {o : S.SOpV} (h : tr.op img i = some o) : i < tr.length := by
  cases hq : tr[i]? with
  | none => rw [S.STrace.op, hq] at h; cases h
  | some q => exact place_inside hq

theorem access_inside {x : S.SAccess} (h : tr.access img i = some x) : i < tr.length := by
  cases hq : tr[i]? with
  | none => rw [S.STrace.access, hq] at h; cases h
  | some q => exact place_inside hq

/-- The later of two ordered steps is a step of the trace, or a crash comes before it. -/
theorem shb_inside (hw' : ∀ (i : Nat) (s : S.SState), tr[i]? ≠ some (s, .crashWarm))
    (h : SHb tr img a b) : b < tr.length ∨ ∃ k s, a ≤ k ∧ k < b ∧ tr[k]? = some (s, .crash) := by
  induction h with
  | po _ _ h => exact .inl (thread_inside h)
  | @sync i j h =>
    obtain ⟨h0, h⟩ := h
    rcases h with h | h | h | h | h | h | h | h | h | h
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ <;> exact .inl (place_inside h)
    · obtain ⟨_, _, _, _, _, _, h, _⟩ := h
      exact .inl (access_inside h)
    · obtain ⟨_, _, _, _, h, _⟩ := h
      exact .inl (access_inside h)
    · obtain ⟨_, _, _, _, ⟨_, _, h⟩ | ⟨_, h, _⟩⟩ := h
      · exact .inl (place_inside h)
      · exact .inl (thread_inside h)
    · obtain ⟨_, _, _, _, _, _, _, h, _⟩ := h
      exact .inl (thread_inside h)
    · obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := h
      exact .inl (op_inside h)
    · obtain ⟨_, _, _, ⟨_, h, _⟩, _⟩ := h
      exact .inl (place_inside h)
    · obtain ⟨_, h | h⟩ := h <;> exact .inl (place_inside h)
    · obtain ⟨s, h | h⟩ := h
      · exact .inr ⟨i, s, Nat.le_refl i, h0, h⟩
      · exact absurd h (hw' i s)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := h
      exact .inl (place_inside h)
  | trans h1 _ _ ih =>
    rcases ih with ih | ⟨k, s, h2, h3⟩
    · exact .inl ih
    · exact .inr ⟨k, s, Nat.le_trans (Nat.le_of_lt (S.shb_lt h1)) h2, h3⟩

/-- The region made at `c` at the address `b` has not ended before `i`, and no crash came. -/
structure Open (tr : S.STrace) (img : S.SImage) (c b i : Nat) : Prop where
  lt : c < i
  calm : ¬ CrashBetween tr c i
  whole : ∀ f, c < f → f < i → ¬ EndsRegion tr img f b

theorem crash_wider (h : CrashBetween tr a b) (h1 : c ≤ a) (h2 : b ≤ i) : CrashBetween tr c i :=
  let ⟨k, s, h3, h4, h5⟩ := h; ⟨k, s, Nat.lt_of_le_of_lt h1 h3, Nat.lt_of_lt_of_le h4 h2, h5⟩

theorem Open.earlier (h : Open tr img c b i) (h1 : c < j) (h2 : j ≤ i) : Open tr img c b j :=
  ⟨h1, fun h3 => h.calm (crash_wider h3 (Nat.le_refl c) h2), fun f h3 h4 => h.whole f h3 (Nat.lt_of_lt_of_le h4 h2)⟩

section seen

variable (h : Seen img tr s)

include h

theorem Seen.op_thread {o : S.SOpV} (ho : tr.op img i = some o) : tr.thread i = some 0 := by
  cases hq : tr[i]? with
  | none => rw [S.STrace.op, hq] at ho; cases ho
  | some q =>
    have h1 := h.own_at hq
    rw [S.STrace.thread, hq]
    rw [S.STrace.op, hq] at ho
    obtain ⟨s₁, e⟩ := q
    cases e <;> first | exact h1.elim | exact congrArg some h1 | cases ho

theorem Seen.end_thread (hf : EndsRegion tr img f b) : tr.thread f = some 0 := by
  rcases hf with ⟨_, hf⟩ | hf | hf <;> exact h.op_thread hf

theorem Seen.made_thread {n l : Nat} (hc : Allocates tr img c b n l) : tr.thread c = some 0 := by
  obtain ⟨_, _, _, hc⟩ := hc
  exact h.op_thread hc

theorem Seen.no_warm : ∀ (i : Nat) (s : S.SState), tr[i]? ≠ some (s, .crashWarm) := fun _ _ hq => h.own_at hq

theorem Seen.access_thread {x : S.SAccess} (hx : tr.access img i = some x) : tr.thread i = some 0 := by
  cases hq : tr[i]? with
  | none => rw [S.STrace.access, hq] at hx; cases hx
  | some q =>
    have h1 := h.own_at hq
    rw [S.STrace.thread, hq]
    rw [S.STrace.access, hq] at hx
    obtain ⟨s₁, e⟩ := q
    cases e <;> first | exact h1.elim | exact congrArg some h1 | cases hx

theorem Seen.call_thread {s₁ : S.SState} {n r : Nat} {args : List Nat} {ps : List S.Pending}
    (hq : tr[i]? = some (s₁, .call k n args r ps)) : tr.thread i = some 0 := by
  have h1 : k = 0 := h.own_at hq
  subst h1
  rw [S.STrace.thread, hq]
  rfl

/-- What is not live has an end of the region that gives it back, where nothing else is made there before. -/
theorem Seen.freed {n l : Nat} (hc : Allocates tr img c b n l) (h1 : c < i) (h2 : ¬ CrashBetween tr c i)
    (h3 : ∀ m n l, m < i → Allocates tr img m b n l → ¬ Open tr img c b m) (h4 : ¬ Open tr img c b i) :
    ∃ f, FreesFrom tr img c f b ∧ f < i := by
  have key : ∀ f, c < f → f < i → EndsRegion tr img f b → ∃ f, FreesFrom tr img c f b ∧ f < i := by
    intro f
    induction f using Nat.strongRecOn with
    | ind f ih =>
      intro h5 h6 h7
      by_cases h8 : ∃ g, c < g ∧ g < f ∧ EndsRegion tr img g b
      · obtain ⟨g, h9, h10, h11⟩ := h8
        exact ih g h10 h9 (Nat.lt_trans h10 h6) h11
      · refine ⟨f, ⟨h5, ?_, fun m n l h9 h10 h11 => ?_⟩, h6⟩
        · rcases h7 with ⟨r, h7⟩ | h7 | h7
          · have h9 : r = true := h.op h7
            exact .inl (h9 ▸ h7)
          · exact absurd h7 (h.not_op rfl)
          · exact .inr h7
        · refine h3 m n l (Nat.lt_trans h10 h6) h11 ⟨h9, fun h12 => ?_, fun g h12 h13 h14 => ?_⟩
          · exact h2 (crash_wider h12 (Nat.le_refl c) (Nat.le_of_lt (Nat.lt_trans h10 h6)))
          · exact h8 ⟨g, h12, Nat.lt_trans h13 h10, h14⟩
  by_contra h5
  exact h4 ⟨h1, h2, fun f h6 h7 h8 => h5 (key f h6 h7 h8)⟩

/-- A region that is live at a step is open there. -/
theorem Seen.open_of (hl : LiveAt tr img c i) {n l : Nat} (hc : Allocates tr img c b n l)
    (h3 : ∀ m n l, m < i → Allocates tr img m b n l → ¬ Open tr img c b m) : Open tr img c b i := by
  by_contra h4
  obtain ⟨b', n', l', h5, h6, h7, h8⟩ := hl
  obtain ⟨rfl, _, _⟩ := hc.same h5
  obtain ⟨f, h9, h10⟩ := h.freed hc (S.shb_lt h6) h7 h3 h4
  have h11 : EndsRegion tr img f b := h9.2.1.elim (fun h => .inl ⟨_, h⟩) fun h => .inr (.inr h)
  rcases h8 f h9.1 h11 h9.2.2 with rfl | h12
  · exact Nat.lt_irrefl _ h10
  · exact Nat.lt_asymm h10 (S.shb_lt h12)

/-- An open region is live at a step of the thread. -/
theorem Seen.live (ho : Open tr img c b i) {n l : Nat} (hc : Allocates tr img c b n l) (hi : tr.thread i = some 0) :
    LiveAt tr img c i := by
  refine ⟨b, n, l, hc, same_thread ho.lt (h.made_thread hc) hi, ho.calm, fun f h1 h2 _ => ?_⟩
  rcases Nat.lt_trichotomy f i with h3 | h3 | h3
  · exact absurd h2 (ho.whole f h1 h3)
  · exact .inl h3
  · exact .inr (same_thread h3 hi (h.end_thread h2))

/-- And the thread holds it. -/
theorem Seen.holds (ho : Open tr img c b i) {n l : Nat} (hc : Allocates tr img c b n l) (hi : tr.thread i = some 0)
    {w : Bool} (h1 : ∀ j, c < j → j < i → ¬ tr.ends j 0) : HoldsWith tr img 0 b i w := by
  refine .given (same_thread ho.lt (h.made_thread hc) hi) ho.calm (.inl ⟨n, l, hc, h.made_thread hc, rfl⟩) (fun _ => rfl)
    fun j h2 h3 h4 => ?_
  have h2 := S.shb_lt h2
  have h3 := S.shb_lt h3
  rcases h4 with ⟨_, _, _, h4⟩ | h4 | ⟨_, _, _, h4, _⟩ | h4 | h4 | h4 | ⟨_, _, h4⟩
  · exact h.not_op rfl h4
  · exact ho.whole j h2 h3 h4
  · exact h.not_op rfl h4
  · exact h.not_op rfl h4
  · exact h1 j h2 h3 h4
  · obtain ⟨s₁, k, n, args, r, ps, t, h5, _, _, h6, h7, _⟩ := h4
    have h8 : k = 0 := h.own_at h5
    exact h6 h8
  · exact h.not_op rfl h4

/-- What the thread holds it has made, and it is open. -/
theorem Seen.held {w : Bool} (hh : HoldsWith tr img k b i w) (hi : tr.thread i = some 0) :
    ∃ c n l, Allocates tr img c b n l ∧ Open tr img c b i := by
  cases hh with
  | @given _ _ _ g _ w' h1 h2 h3 _ h4 =>
    rcases h3 with ⟨n, l, h5, _⟩ | ⟨_, _, h5, _⟩ | ⟨_, _, h5, _⟩
    · refine ⟨g, n, l, h5, S.shb_lt h1, h2, fun f h6 h7 h8 => ?_⟩
      exact h4 f (same_thread h6 (h.made_thread h5) (h.end_thread h8)) (same_thread h7 (h.end_thread h8) hi)
        (.inr (.inl h8))
    · exact absurd h5 (h.not_op rfl)
    · exact absurd h5 (h.not_op rfl)
  | stopped _ _ h3 h4 =>
    obtain ⟨s₁, k', n, args, r, ps, t, h5, _, _, h6, h7, _⟩ := h3
    have h8 : k' = 0 := h.own_at h5
    obtain ⟨t₁, h9, _⟩ := h.alone _ (List.mem_of_getElem? h5)
    exact absurd (h8.trans ((Alone.unique (h.alone _ (List.mem_of_getElem? h5)) h7).1).symm) h6

end seen

end Gabbro.Core.Lang.M0a.OnS
