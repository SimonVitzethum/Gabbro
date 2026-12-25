module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Trade

/-
  Which thread has which regions, step by step (`Cast.Estate`): each thread runs a context of its own, the rooms lie
  behind the memory of the contexts, and so no region of a running thread has a word of another one
  (`Cast.Estate.off`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Few howOf norm)

/-- The threads of the state `s` with the tales `γ`: their contexts are different members, those that are started are
    among what context `0` started, and their rooms lie behind the memory the loader mapped for the contexts. -/
structure Cast.Estate (Z : Cast) (γ : Nat → Tale) (s : S.SState) : Prop where
  housed : Housed γ s
  high : ∀ {k t}, s.threads k = some t → t.done = false → ∀ r ∈ (γ k).rooms, Z.top ≤ r.1
  land : ∃ n, 8 * Z.top ≤ 8 * ownWord + n ∧ (8 * ownWord, n) ∈ s.mapped
  due : ∀ {k t}, s.threads k = some t → t.done = false → ∀ b n, (γ k).due = .room b n →
    ∃ L, (γ k).line.rooms = (b, n) :: L
  mem : ∀ {k t}, s.threads k = some t → Z.mem (γ k).ctx
  one : ∀ {j k t u}, s.threads j = some u → s.threads k = some t → (γ j).ctx = (γ k).ctx → j = k
  kids : ∀ {j k t u}, s.threads j = some u → s.threads k = some t → (γ k).ctx = 0 → (γ j).ctx ≠ 0 →
    (γ j).ctx ∈ (γ k).kids

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {j k c : Nat} {o : How} {μ ν : Sight} {t t' u : S.Thread} {r q : Nat × Nat}
  {ls : List (Nat × Nat × Nat)}

/-- A region of a running thread has a word. -/
theorem Cast.Estate.pos (E : Z.Estate γ s) (h : s.threads k = some t) (hd : t.done = false) (hr : Z.Owns (γ k) r) :
    0 < r.2 := hr.elim Cast.Fixed.pos fun h1 => (E.housed.room h hd r h1).1

/-- A room lies apart from the regions at fixed places. -/
theorem Cast.Estate.room_off (L : Z.Latched Q) (P : Z.Plots ls) (E : Z.Estate γ s) (h : s.threads k = some t)
    (hd : t.done = false) (hr : r ∈ (γ k).rooms) (hf : Z.Fixed c q) (hc : Z.mem c) : Off r q :=
  .inr (Nat.le_trans (hf.below L P hc) (E.high h hd r hr))

/-- **Two regions of running threads are one of one thread, or have no common word.** -/
theorem Cast.Estate.off (L : Z.Latched Q) (P : Z.Plots ls) (E : Z.Estate γ s) (h : s.threads j = some u)
    (hu : u.done = false) (h' : s.threads k = some t) (ht : t.done = false) (hr : Z.Owns (γ j) r)
    (hq : Z.Owns (γ k) q) : (j = k ∧ r = q) ∨ Off r q := by
  rcases hr with hr | hr <;> rcases hq with hq | hq
  · exact (hr.off L P hq (E.mem h) (E.mem h')).imp_left fun ⟨h1, h2⟩ => ⟨E.one h h' h1, h2⟩
  · exact .inr (E.room_off L P h' ht hq hr (E.mem h)).symm
  · exact .inr (E.room_off L P h hu hr hq (E.mem h'))
  · by_cases hj : j = k
    · subst hj
      by_cases he : r = q
      · exact .inl ⟨rfl, he⟩
      · exact .inr (off_of (E.housed.off h hu) hr hq he)
    · exact .inr (E.housed.across h hu h' ht hj r hr q hq)

/-- A thread after a step is the one that stepped, another one as it was, or a new one of a context of the program. -/
theorem Cast.Turn.who (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (h : s'.threads j = some u) :
    (j = k ∧ u = t') ∨ (j ≠ k ∧ s.threads j = some u ∧ γ' j = γ j) ∨
      (j ≠ k ∧ s.threads j = none ∧ ∃ c, Z.mem c ∧ c ≠ 0 ∧ γ' j = Z.start c) := by
  by_cases hj : j = k
  · subst hj
    exact .inl ⟨rfl, Option.some.inj (h.symm.trans T.stepped.behind)⟩
  · cases h1 : s.threads j with
    | some u' =>
      obtain ⟨h2, h3⟩ := T.others j hj u' h1
      cases h.symm.trans h2
      exact .inr (.inl ⟨hj, rfl, h3⟩)
    | none =>
      obtain ⟨_, c, h2, h3, _, _, h4⟩ := T.born j u h1 h
      exact .inr (.inr ⟨hj, rfl, c, h2, h3, h4⟩)

/-- Each thread runs a context of its own, step by step. -/
theorem Cast.Turn.sole (O : Z.Ok img os hw Q) (hf : Few s) (E : Z.Estate γ s)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') :
    (∀ {j i t u}, s'.threads j = some u → s'.threads i = some t → (γ' j).ctx = (γ' i).ctx → j = i) ∧
      ∀ {j i t u}, s'.threads j = some u → s'.threads i = some t → (γ' i).ctx = 0 → (γ' j).ctx ≠ 0 →
        (γ' j).ctx ∈ (γ' i).kids := by
  -- a thread that was there keeps its context
  have old : ∀ {j u}, s'.threads j = some u → s.threads j ≠ none →
      (∃ u', s.threads j = some u') ∧ (γ' j).ctx = (γ j).ctx ∧ (j ≠ k → γ' j = γ j) := fun {j u} h h1 => by
    obtain ⟨u', h2⟩ := Option.ne_none_iff_exists'.mp h1
    refine ⟨⟨u', h2⟩, ?_, fun hj => (T.others j hj u' h2).2⟩
    by_cases hj : j = k
    · subst hj
      exact T.ctx
    · rw [(T.others j hj u' h2).2]
  rcases T.kids O hf with ⟨h1, h2⟩ | ⟨c, i₀, u₀, h1, h2, h3, h4, _, h6, h7, _, _, h10, h11⟩
  · have old : ∀ {j u}, s'.threads j = some u → (∃ u', s.threads j = some u') ∧ (γ' j).ctx = (γ j).ctx ∧
        (γ' j).kids = (γ j).kids := fun {j u} h => by
      obtain ⟨h3, h4, h5⟩ := old h fun h3 => by cases h.symm.trans (h2 j h3)
      refine ⟨h3, h4, ?_⟩
      by_cases hj : j = k
      · subst hj
        exact h1
      · rw [h5 hj]
    refine ⟨fun h h' he => ?_, fun h h' h0 hn => ?_⟩
    · obtain ⟨⟨_, a1⟩, a2, _⟩ := old h
      obtain ⟨⟨_, b1⟩, b2, _⟩ := old h'
      exact E.one a1 b1 (a2.symm.trans (he.trans b2))
    · obtain ⟨⟨_, a1⟩, a2, _⟩ := old h
      obtain ⟨⟨_, b1⟩, b2, b3⟩ := old h'
      rw [a2] at hn ⊢
      rw [b2] at h0
      rw [b3]
      exact E.kids a1 b1 h0 hn
  · have hk := T.stepped.before
    have what : ∀ {j u}, s'.threads j = some u → (j = i₀ ∧ (γ' j).ctx = c) ∨ ((∃ u', s.threads j = some u') ∧
        (γ' j).ctx = (γ j).ctx) := fun {j u} h => by
      by_cases hj : j = i₀
      · subst hj
        exact .inl ⟨rfl, by rw [h10]; rfl⟩
      · obtain ⟨h3, h4, _⟩ := old h fun h3 => by cases h.symm.trans (h11 j hj h3)
        exact .inr ⟨h3, h4⟩
    have new : ∀ {j u}, s.threads j = some u → (γ j).ctx ≠ c := fun h he =>
      h4 (he ▸ E.kids h hk h2 (by rw [he]; exact h3))
    refine ⟨fun h h' he => ?_, fun {j i t u} h h' h0 hn => ?_⟩
    · rcases what h with ⟨rfl, a1⟩ | ⟨⟨_, a1⟩, a2⟩ <;> rcases what h' with ⟨rfl, b1⟩ | ⟨⟨_, b1⟩, b2⟩
      · rfl
      · exact absurd (b2.symm.trans (he.symm.trans a1)) (new b1)
      · exact absurd (a2.symm.trans (he.trans b1)) (new a1)
      · exact E.one a1 b1 (a2.symm.trans (he.trans b2))
    · rcases what h' with ⟨rfl, b1⟩ | ⟨⟨_, b1⟩, b2⟩
      · exact absurd (b1.symm.trans h0) h3
      · have hi : i = k := E.one b1 hk (b2.symm.trans (h0.trans h2.symm))
        subst hi
        rw [h1]
        rcases what h with ⟨_, a1⟩ | ⟨⟨_, a1⟩, a2⟩
        · rw [a1]
          exact List.mem_append_right _ (.head _)
        · rw [a2] at hn ⊢
          exact List.mem_append_left _ (E.kids a1 b1 h2 hn)

/-- **The threads and their regions, step by step.** -/
theorem Cast.Estate.turn (O : Z.Ok img os hw Q) (hf : Few s) (hap : S.Ledger.Apart os) (E : Z.Estate γ s)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') : Z.Estate γ' s' := by
  obtain ⟨h1, h2⟩ := T.sole O hf E
  have hk := T.stepped.before
  obtain ⟨m, a1, a2⟩ := E.land
  have trade := T.traded O hap
  have fresh : ∀ {c}, (Z.start c).rooms = [] ∧ ∀ b n, (Z.start c).due ≠ .room b n := fun {c} =>
    ⟨Z.start_rooms c, fun b n h => by
      change Due.first (Z.img c).marked = _ at h
      unfold Due.first at h
      split at h <;> cases h⟩
  refine ⟨E.housed.turn O hf hap T, fun {j u} h hd r hr => ?_, ?_, fun {j u} h hd b n hb => ?_, fun {j u} h => ?_, h1,
    h2⟩
  · rcases T.who h with ⟨rfl, _⟩ | ⟨_, h3, h4⟩ | ⟨_, _, c, _, _, h4⟩
    · cases trade with
      | kept h3 => exact E.high hk T.runs r ((h3 r).mp hr)
      | @map b n _ _ h3 h4 _ h5 _ _ h6 =>
        rw [h5] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine Nat.le_of_mul_le_mul_left (Nat.le_trans a1 ?_) (Nat.succ_pos 7)
          rcases h6 _ a2 with h7 | h7
          · refine absurd (Nat.le_trans h7 (Nat.mul_le_mul_left 8 h4)) (Nat.not_le_of_lt ?_)
            exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 7) h3)
          · exact h7
        · exact E.high hk T.runs r hr
      | unmap _ _ h3 => exact E.high hk T.runs r (by rw [h3]; exact .tail _ hr)
    · rw [h4] at hr
      exact E.high h3 hd r hr
    · rw [h4, fresh.1] at hr
      cases hr
  · refine ⟨m, a1, ?_⟩
    cases trade with
    | kept _ h3 => exact h3 _ a2
    | map _ _ _ _ _ h3 => rw [h3]; exact .tail _ a2
    | @unmap b n _ _ _ _ h3 _ _ _ h4 =>
      refine h4 _ a2 fun h5 => ?_
      have h6 := E.high hk T.runs (b, n) (by rw [h3]; exact .head _)
      have h7 : ownWord = b := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst h5)
      exact Nat.not_lt_of_le h6 (h7 ▸ O.some_)
  · rcases T.who h with ⟨rfl, _⟩ | ⟨_, h3, h4⟩ | ⟨_, _, c, _, _, h4⟩
    · cases trade with
      | kept _ _ _ h3 =>
        obtain ⟨h4, h5⟩ := h3 b n hb
        rw [h5]
        exact E.due hk T.runs b n h4
      | map _ _ h3 _ h4 =>
        cases h3.symm.trans hb
        exact ⟨_, h4⟩
      | unmap _ h3 => cases h3.symm.trans hb
    · rw [h4] at hb ⊢
      exact E.due h3 hd b n hb
    · rw [h4] at hb
      exact absurd hb (fresh.2 b n)
  · rcases T.who h with ⟨rfl, _⟩ | ⟨_, h3, h4⟩ | ⟨_, _, c, h3, _, h4⟩
    · rw [T.ctx]
      exact E.mem hk
    · rw [h4]
      exact E.mem h3
    · rw [h4]
      exact h3

/-- The threads and their regions after an event of no thread. -/
theorem Cast.Estate.idle (E : Z.Estate γ s) (h0 : s'.mapped = s.mapped) (h1 : ∀ {j u'}, s'.threads j = some u' →
    ∃ u, s.threads j = some u ∧ norm u' = norm u) : Z.Estate γ s' := by
  have back : ∀ {j u'}, s'.threads j = some u' → u'.done = false → ∃ u, s.threads j = some u ∧ u.done = false :=
    fun h2 h3 => let ⟨u, h4, h5⟩ := h1 h2; ⟨u, h4, (congrArg S.Thread.done h5).symm.trans h3⟩
  exact ⟨E.housed.idle h0 h1, fun h hd => let ⟨_, h2, h3⟩ := back h hd; E.high h2 h3, h0 ▸ E.land,
    fun h hd => let ⟨_, h2, h3⟩ := back h hd; E.due h2 h3, fun h => let ⟨_, h2, _⟩ := h1 h; E.mem h2,
    fun h h' => let ⟨_, h2, _⟩ := h1 h; let ⟨_, h3, _⟩ := h1 h'; E.one h2 h3,
    fun h h' => let ⟨_, h2, _⟩ := h1 h; let ⟨_, h3, _⟩ := h1 h'; E.kids h2 h3⟩

/-- At a start context `0` is alone, and has no room. -/
theorem Cast.Estate.start (O : Z.Ok img os hw Q) (h : ∀ k u, s.threads k = some u → k = 0)
    (hm : s.mapped = os.loaded) : Z.Estate (fun _ => Z.start 0) s := by
  have h0 : ∀ {b n}, (Z.start 0).due ≠ .room b n := fun {b n} h => by
    change Due.first (Z.img 0).marked = _ at h
    unfold Due.first at h
    split at h <;> cases h
  exact ⟨.start fun _ => Z.start_rooms 0, fun _ _ r hr => (by rw [Z.start_rooms] at hr; cases hr), hm ▸ O.loaded,
    fun _ _ b n hb => absurd hb h0, fun _ => O.main, fun h1 h2 _ => (h _ _ h1).trans (h _ _ h2).symm,
    fun _ _ _ h1 => absurd rfl h1⟩

end Gabbro.Core.Lang.M0a.OnS
