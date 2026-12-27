module

public import Core.Trusted.Proofs.Ideal.Own.SoleB

/-
  Who holds a cell on machine B. A cell a context created is held by nobody else before an event passes it on: a grant
  or a share by its creator, or the creator forced out (`CellsKept.passed`). A context that holds a handle of a cell
  nobody ever passed on created the cell (`CellsKept.sole`). So between a hidden step of a context and an event of
  somebody else at one word lies an event of the context that shows, or its end (`CellsKept.between`): the word passes
  to the other through a grant or a share, or the cell is freed and its memory reused, or a crash ends every cell.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution}

/-- What the guarantees of B say of an execution about cells and handles, and that a forced exit hands over what the
    context held, as every execution of a code does. -/
structure CellsKept (x : Execution) : Prop where
  wf : x.WellFormed
  temporal : Temporal x
  disjoint : Disjoint x
  confined : Confined x
  shares : SharesConfined x
  taken : ∀ i d c hs shp, x.event i = some (.preempt d c hs shp) → hs = x.heldList c i

/-- Event `k` is a crash. -/
def Execution.Crash (x : Execution) (k : Nat) : Prop := x.event k = some .crash ∨ x.event k = some .crashWarm

theorem Execution.Crash.loud {k : Nat} (h : x.Crash k) (c : Ctx) : x.Loud c k := by
  rcases h with h | h <;> exact ⟨_, h, rfl⟩

theorem Execution.Makes.loud {c a b s g : Nat} (h : x.Makes c a b s g) : x.Loud c a := by
  rcases h with ⟨o, l, k, p, d, y, sh, h⟩ | ⟨o, l, k, p, d, y, sh, n, h⟩ <;>
    exact ⟨_, h, beq_self_eq_true c⟩

/-- One event creates one cell for one context. -/
theorem Execution.Makes.same {c d a b s g b' s' g' : Nat} (h : x.Makes c a b s g) (h' : x.Makes d a b' s' g') :
    c = d ∧ b = b' ∧ g = g' := by
  rcases h with ⟨o, l, k, p, du, y, sh, h⟩ | ⟨o, l, k, p, du, y, sh, n, h⟩ <;>
    rcases h' with ⟨o', l', k', p', du', y', sh', h'⟩ | ⟨o', l', k', p', du', y', sh', n', h'⟩ <;>
    (cases h.symm.trans h' <;> exact ⟨rfl, rfl, rfl⟩)

theorem Execution.Created.makes {a b s g o l p : Nat} {k : CellKind} (h : x.Created a b s g o l k p) :
    ∃ c, x.Makes c a b s g := by
  rcases h with ⟨c, d, y, sh, h⟩ | ⟨c, d, y, sh, n, h⟩
  · exact ⟨c, Or.inl ⟨o, l, k, p, d, y, sh, h⟩⟩
  · exact ⟨c, Or.inr ⟨o, l, k, p, d, y, sh, n, h⟩⟩

namespace CellsKept

theorem uses (K : CellsKept x) {i : Nat} {e : Ev} {c : Ctx} {h : Handle} (he : x.event i = some e) (hu : e.Uses c h)
    (hf : ∀ d h' du sh, e ≠ .free d h' du sh := by exact nofun)
    (hr : ∀ d h', e ≠ .erase d h' := by exact nofun) :
    x.Holds c h i ∧ x.LiveAt i h.base h.gen := by
  refine (K.temporal.1 i e c h he hu).resolve_right fun h1 => ?_
  rcases h1 with ⟨-, ⟨d, h', du, sh, h2, -⟩, -⟩ | ⟨h1, -⟩
  · exact hf d h' du sh (Option.some.inj (he.symm.trans h2))
  · exact hr c h h1

theorem once (K : CellsKept x) {c d a a' b s s' g : Nat} (h : x.Makes c a b s g) (h' : x.Makes d a' b s' g) :
    a = a' := by
  obtain ⟨_, _, _, _, h1⟩ := h.created
  obtain ⟨_, _, _, _, h2⟩ := h'.created
  exact K.temporal.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2

/-- A cell `c` created is held by nobody else before an event of `c`, or the end of `c`, passes it on. -/
theorem passed (K : CellsKept x) {c a base size gen : Nat} (hA : x.Makes c a base size gen) :
    ∀ n d h, d ≠ c → h.base = base → h.gen = gen → (x.Holds d h n ∨ h ∈ x.heldList d n) →
      ∃ p, p < n ∧ ∃ e, x.event p = some e ∧ e.loud c = true ∧ e.passesOn base = true := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro d h hd hb hg hh
    have got : ∀ m e h', m < n → x.event m = some e → e.givesTo d h' → h'.base = base → h'.gen = gen →
        ∃ p, p < n ∧ ∃ e, x.event p = some e ∧ e.loud c = true ∧ e.passesOn base = true := by
      intro m e h' hm he hgv hb' hg'
      have made : ∀ {b s g : Nat}, x.Makes d m b s g → b = h'.base → g = h'.gen → False := by
        intro b s g h1 h2 h3
        rw [h2.trans hb', h3.trans hg'] at h1
        have h4 := K.once hA h1
        rw [← h4] at h1
        exact hd (hA.same h1).1.symm
      cases e with
      | alloc c' b s g o l k p du y sh =>
          obtain ⟨rfl, h1, h2⟩ := hgv
          exact (made (Or.inl ⟨o, l, k, p, du, y, sh, he⟩) h1 h2).elim
      | allocFresh c' b s g o l k p du y sh n' =>
          obtain ⟨rfl, h1, h2⟩ := hgv
          exact (made (Or.inr ⟨o, l, k, p, du, y, sh, n', he⟩) h1 h2).elim
      | grant c' d' h1 au sh =>
          obtain ⟨rfl, h2, h3⟩ := hgv
          by_cases hc : c' = c
          · exact ⟨m, hm, _, he, beq_iff_eq.mpr hc, beq_iff_eq.mpr (h2.trans hb')⟩
          · obtain ⟨p, h4, h5⟩ := ih m hm c' h1 hc (h2.trans hb') (h3.trans hg')
              (Or.inl (K.confined m c' _ h1 au sh he).1)
            exact ⟨p, Nat.lt_trans h4 hm, h5⟩
      | share c' d' h1 sh =>
          obtain ⟨rfl, h2, h3⟩ := hgv
          by_cases hc : c' = c
          · exact ⟨m, hm, _, he, beq_iff_eq.mpr hc, beq_iff_eq.mpr (h2.trans hb')⟩
          · obtain ⟨p, h4, h5⟩ := ih m hm c' h1 hc (h2.trans hb') (h3.trans hg') (Or.inl (K.shares m c' _ h1 sh he).1)
            exact ⟨p, Nat.lt_trans h4 hm, h5⟩
      | preempt c' d' hs sh =>
          obtain ⟨rfl, h1, h2, h3, h4⟩ := hgv
          by_cases hc : d' = c
          · exact ⟨m, hm, _, he, beq_iff_eq.mpr hc, List.any_eq_true.mpr ⟨h1, h2, beq_iff_eq.mpr (h3.trans hb')⟩⟩
          · rw [K.taken m _ _ _ _ he] at h2
            obtain ⟨p, h5, h6⟩ := ih m hm d' h1 hc (h3.trans hb') (h4.trans hg') (Or.inr h2)
            exact ⟨p, Nat.lt_trans h5 hm, h6⟩
      | _ => exact hgv.elim
    rcases hh with ⟨s, h1, h2, -⟩ | hh
    · have hs := K.wf.hbForward _ _ h1
      obtain ⟨e, he, h3 | ⟨h0, sh, rfl, h3, h4⟩⟩ := h2.givesTo
      · exact got s e h hs he h3 hb hg
      · obtain ⟨p, h5, h6⟩ := ih s hs d h0 hd (h3.trans hb) (h4.trans hg)
          (Or.inl (K.uses (c := d) (h := h0) he ⟨rfl, rfl⟩).1)
        exact ⟨p, Nat.lt_trans h5 hs, h6⟩
    · obtain ⟨m, e, h', h1, h2, h3, h4, h5⟩ := heldList_from hh
      exact got m e h' h1 h2 h3 (h4.trans hb) (h5.trans hg)

/-- Who holds a handle of a cell nobody passed on created the cell. -/
theorem sole (K : CellsKept x) : ∀ i c h, x.Holds c h i →
    (∀ p e, p < i → x.event p = some e → e.passesOn h.base = false) →
    ∃ a size, a < i ∧ x.Makes c a h.base size h.gen := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro c h ⟨s, h1, h2, _⟩ hn
    have hs := K.wf.hbForward _ _ h1
    have no : ∀ {e}, x.event s = some e → e.passesOn h.base = true → False := fun he h3 =>
      Bool.false_ne_true ((hn s _ hs he).symm.trans h3)
    obtain ⟨e, he, h3 | ⟨h0, sh, rfl, h3, h4⟩⟩ := h2.givesTo
    · cases e with
      | alloc c' b sz g o l k p du y sh =>
          obtain ⟨rfl, rfl, rfl⟩ := h3
          exact ⟨s, sz, hs, Or.inl ⟨o, l, k, p, du, y, sh, he⟩⟩
      | allocFresh c' b sz g o l k p du y sh n =>
          obtain ⟨rfl, rfl, rfl⟩ := h3
          exact ⟨s, sz, hs, Or.inr ⟨o, l, k, p, du, y, sh, n, he⟩⟩
      | grant c' d' h1 au sh => exact (no he (beq_iff_eq.mpr h3.2.1)).elim
      | share c' d' h1 sh => exact (no he (beq_iff_eq.mpr h3.2.1)).elim
      | preempt c' d' hs sh =>
          obtain ⟨-, h', h4, h5, -⟩ := h3
          exact (no he (List.any_eq_true.mpr ⟨h', h4, beq_iff_eq.mpr h5⟩)).elim
      | _ => exact h3.elim
    · obtain ⟨a, sz, h5, h6⟩ := ih s hs c h0
        (K.uses (c := c) (h := h0) he ⟨rfl, rfl⟩).1
        (fun p e hp h7 => by rw [h3]; exact hn p e (Nat.lt_trans hp hs) h7)
      rw [h3, h4] at h6
      exact ⟨a, sz, Nat.lt_trans h5 hs, h6⟩

end CellsKept

/-- At event `i` context `c` alone holds the cell `(base, gen)`: it created it at `a`, no event up to
    `i` passed it on, and neither its end nor a crash came before `i`. -/
structure Sole (x : Execution) (c i a base size gen : Nat) : Prop where
  makes : x.Makes c a base size gen
  before : a < i
  kept : ∀ p e, p ≤ i → x.event p = some e → e.passesOn base = false
  live : ∀ f, x.Ends f base gen → i < f
  calm : ∀ k, a < k → k ≤ i → ¬ x.Crash k

/-- Event `j` creates, or stands in the life of, a cell that covers the word `t`, for somebody else than `c`. -/
inductive User (x : Execution) (c j t : Nat) : Prop where
  | makes {d b s g : Nat} : d ≠ c → x.Makes d j b s g → b ≤ t → t < b + s → User x c j t
  | holds {d w b s : Nat} {h : Handle} : d ≠ c → w ≤ j → (∃ e, x.event w = some e) → x.Holds d h w →
      x.LiveAt w h.base h.gen → (∃ d', x.Makes d' b h.base s h.gen) → h.base ≤ t → t < h.base + s →
      (∀ f, x.Ends f h.base h.gen → j ≤ f) → (∀ k, w ≤ k → k ≤ j → ¬ x.Crash k) → User x c j t
  | reclaims {b s : Nat} {h : Handle} : x.Reclaims j h ∨ (∃ d, x.event j = some (.erase d h)) ∧ x.Revoked j h →
      (∃ d', x.Makes d' b h.base s h.gen) → h.base ≤ t → t < h.base + s → User x c j t

namespace CellsKept

/-- A cell alive at `w` was created before `w`, with no crash between. -/
theorem born (K : CellsKept x) {w b s d : Nat} {h : Handle} (hl : x.LiveAt w h.base h.gen)
    (hb : x.Makes d b h.base s h.gen)
    (hw : ∃ e, x.event w = some e) : b < w ∧ ∀ k, x.Crash k → b < k → ¬ k < w := by
  obtain ⟨b', s', o, l, k, p, h1, h2, h3, -⟩ := hl
  obtain ⟨d', h4⟩ := h1.makes
  cases K.once hb h4
  exact ⟨K.wf.hbForward _ _ h2, fun k hk h5 h6 => h3 ⟨k, hk, K.wf.crashIn k _ hk h5, K.wf.crashOut k _ hk hw h6⟩⟩

theorem ends_of_frees {f base gen : Nat} (h : x.Frees f base gen) : ∃ r, r ≤ f ∧ x.Ends r base gen := by
  by_cases h1 : x.RevokedBefore base gen f
  · obtain ⟨r, c, h', sh, h2, h3, h4, h5⟩ := h1
    exact ⟨r, Nat.le_of_lt h2, Or.inr (Or.inr ⟨c, h', sh, h3, h4, h5⟩)⟩
  · obtain ⟨c, h', d, sh, h2, h3, h4⟩ := h
    exact ⟨f, Nat.le_refl f, Or.inl ⟨c, h', d, sh, h2, h3, h4, h1⟩⟩

/-- Who else holds the cell after `i` got it past an event of `c` that shows. -/
theorem holder (K : CellsKept x) {c i a base size gen : Nat} (S : Sole x c i a base size gen) {k d : Nat} {h : Handle}
    (hh : x.Holds d h k) (hb : h.base = base) (hg : h.gen = gen) (hd : d ≠ c) : ∃ p, i < p ∧ p < k ∧ x.Loud c p := by
  obtain ⟨p, h1, e, h2, h3, h4⟩ := K.passed S.makes k d h hd hb hg (Or.inl hh)
  refine ⟨p, Nat.lt_of_not_le fun h5 => ?_, h1, e, h2, h3⟩
  exact Bool.false_ne_true ((S.kept p e h5 h2).symm.trans h4)

/-- An event that ends the cell, or gives back its memory, stands at or after an event of `c` that shows. -/
theorem ended (K : CellsKept x) {c i a base size gen : Nat} (S : Sole x c i a base size gen) {f : Nat}
    (hf : x.Ends f base gen ∨ x.Frees f base gen) : ∃ p, i < p ∧ p ≤ f ∧ x.Loud c p := by
  have soft : ∀ {k d : Nat} {e : Ev} {h : Handle}, x.event k = some e → e.Uses d h →
      (∀ d h' du sh, e ≠ .free d h' du sh) → (∀ d h', e ≠ .erase d h') →
      h.base = base → h.gen = gen → i < k → (d = c → e.loud c = true) → ∃ p, i < p ∧ p ≤ k ∧ x.Loud c p := by
    intro k d e h he hu hn hn' hb hg hk hc
    by_cases hd : d = c
    · exact ⟨k, hk, Nat.le_refl k, e, he, hc hd⟩
    · obtain ⟨p, h1, h2, h3⟩ := K.holder S (K.uses he hu hn hn').1 hb hg hd
      exact ⟨p, h1, Nat.le_of_lt h2, h3⟩
  have rev : ∀ {r d : Nat} {h : Handle} {sh : Nat}, x.event r = some (.revoke d h sh) → h.base = base → h.gen = gen →
      ∃ p, i < p ∧ p ≤ r ∧ x.Loud c p := fun {r d h sh} he hb hg =>
    soft (d := d) (h := h) he ⟨rfl, rfl⟩ nofun nofun hb hg
      (S.live r (Or.inr (Or.inr ⟨d, h, sh, he, hb, hg⟩))) fun h => beq_iff_eq.mpr h
  have free : x.Frees f base gen → ∃ p, i < p ∧ p ≤ f ∧ x.Loud c p := by
    intro h
    by_cases h1 : x.RevokedBefore base gen f
    · obtain ⟨r, d, h', sh, h2, h3, h4, h5⟩ := h1
      obtain ⟨p, h6, h7, h8⟩ := rev h3 h4 h5
      exact ⟨p, h6, Nat.le_trans h7 (Nat.le_of_lt h2), h8⟩
    · obtain ⟨d, h', du, sh, h2, h3, h4⟩ := h
      have h5 := S.live f (Or.inl ⟨d, h', du, sh, h2, h3, h4, h1⟩)
      by_cases hd : d = c
      · exact ⟨f, h5, Nat.le_refl f, _, h2, beq_iff_eq.mpr hd⟩
      · rcases K.temporal.1 f _ d h' h2 ⟨rfl, rfl⟩ with h6 | ⟨-, -, -, r, d', h'', sh', h7, h8, h9, h10, -⟩ | ⟨h6, -⟩
        · obtain ⟨p, h7, h8, h9⟩ := K.holder S h6.1 h3 h4 hd
          exact ⟨p, h7, Nat.le_of_lt h8, h9⟩
        · obtain ⟨p, h11, h12, h13⟩ := rev h7 (h8.trans h3) (h9.trans h4)
          exact ⟨p, h11, Nat.le_trans h12 (Nat.le_of_lt (K.wf.hbForward _ _ h10)), h13⟩
        · cases h6
  rcases hf with (h | ⟨d, h, sh, h1, h2, h3⟩ | ⟨d, h, sh, h1, h2, h3⟩) | h
  · obtain ⟨d, h', du, sh, h1, h2, h3, -⟩ := h
    exact free ⟨d, h', du, sh, h1, h2, h3⟩
  · exact soft (d := d) (h := h) h1 ⟨rfl, rfl⟩ nofun nofun h2 h3
      (S.live f (Or.inr (Or.inl ⟨d, h, sh, h1, h2, h3⟩))) fun h => beq_iff_eq.mpr h
  · exact rev h1 h2 h3
  · exact free h

/-- Two cells over one word: the memory passed from the first to the second or back. -/
theorem apart (K : CellsKept x) {c i a base size gen : Nat} (S : Sole x c i a base size gen) {t : Nat} (h1 : base ≤ t)
    (h2 : t < base + size) {d b b2 s2 g2 : Nat} (hE : x.Makes d b b2 s2 g2) (h3 : b2 ≤ t) (h4 : t < b2 + s2)
    (hne : a ≠ b) : (∃ p, i < p ∧ p < b ∧ x.Loud c p) ∨ (∃ f, x.Frees f b2 g2 ∧ f < a) ∨
      ∃ k, b < k ∧ k < a ∧ x.Crash k := by
  obtain ⟨_, _, _, _, h5⟩ := S.makes.created
  obtain ⟨_, _, _, _, h6⟩ := hE.created
  obtain ⟨-, -, h7⟩ := K.disjoint.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h5 h6 hne (Nat.lt_of_le_of_lt h1 h4)
    (Nat.lt_of_le_of_lt h3 h2)
  rcases h7 with ⟨f, h8, h9⟩ | ⟨f, h8, h9⟩ | ⟨k, h8, h9, h10⟩ | ⟨k, h8, h9, h10⟩
  · obtain ⟨p, h10, h11, h12⟩ := K.ended S (Or.inr h8)
    exact Or.inl ⟨p, h10, Nat.lt_of_le_of_lt h11 (K.wf.hbForward _ _ h9), h12⟩
  · exact Or.inr (Or.inl ⟨f, h8, K.wf.hbForward _ _ h9⟩)
  · exact Or.inl ⟨k, Nat.lt_of_not_le fun h => S.calm k (K.wf.hbForward _ _ h9) h h8, K.wf.hbForward _ _ h10,
      Execution.Crash.loud h8 c⟩
  · exact Or.inr (Or.inr ⟨k, K.wf.hbForward _ _ h9, K.wf.hbForward _ _ h10, h8⟩)

/-- **Between a hidden step and somebody else's at one word lies an event of the context that shows, or its end.** -/
theorem between (K : CellsKept x) {c i a base size gen : Nat} (S : Sole x c i a base size gen) {t : Nat} (h1 : base ≤ t)
    (h2 : t < base + size) {j : Nat} (U : User x c j t) :
    ∃ p, (i < p ∧ p < j ∨ j < p ∧ p < i) ∧ x.Loud c p := by
  have start : j < a → ∃ p, (i < p ∧ p < j ∨ j < p ∧ p < i) ∧ x.Loud c p := fun h =>
    ⟨a, Or.inr ⟨h, S.before⟩, S.makes.loud⟩
  have crash : ∀ {k}, j < k → k < a → x.Crash k → ∃ p, (i < p ∧ p < j ∨ j < p ∧ p < i) ∧ x.Loud c p :=
    fun h h' h'' => ⟨_, Or.inr ⟨h, Nat.lt_trans h' S.before⟩, h''.loud c⟩
  cases U with
  | @makes d b s g hd hm h3 h4 =>
      have hne : a ≠ j := fun h => by
        rw [← h] at hm
        exact hd (S.makes.same hm).1.symm
      rcases K.apart S h1 h2 hm h3 h4 hne with ⟨p, h5, h6, h7⟩ | ⟨f, h5, h6⟩ | ⟨k, h5, h6, h7⟩
      · exact ⟨p, Or.inl ⟨h5, h6⟩, h7⟩
      · refine start (Nat.lt_trans ?_ h6)
        obtain ⟨d', h', du, sh, h7, rfl, rfl⟩ := h5
        rcases K.temporal.1 f _ d' h' h7 ⟨rfl, rfl⟩ with h8 |
          ⟨-, -, -, r, d'', h'', sh', h9, h10, h11, h12, -⟩ | ⟨h8, -⟩
        · exact (K.born h8.2 hm ⟨_, h7⟩).1
        · rw [← h10, ← h11] at hm
          have h13 := K.uses (c := d'') (h := h'') h9 ⟨rfl, rfl⟩
          exact Nat.lt_trans (K.born h13.2 hm ⟨_, h9⟩).1 (K.wf.hbForward _ _ h12)
        · cases h8
      · exact crash h5 h6 h7
  | @holds d w b s h hd hw hev hh hl hm h3 h4 hend hcalm =>
      obtain ⟨d', hm⟩ := hm
      by_cases hsame : h.base = base ∧ h.gen = gen
      · obtain ⟨p, h5, h6, h7⟩ := K.holder S hh hsame.1 hsame.2 hd
        exact ⟨p, Or.inl ⟨h5, Nat.lt_of_lt_of_le h6 hw⟩, h7⟩
      · have hne : a ≠ b := fun h5 => by
          rw [← h5] at hm
          obtain ⟨-, h6, h7⟩ := S.makes.same hm
          exact hsame ⟨h6.symm, h7.symm⟩
        obtain ⟨hbw, hcr⟩ := K.born hl hm hev
        rcases K.apart S h1 h2 hm h3 h4 hne with ⟨p, h5, h6, h7⟩ | ⟨f, h5, h6⟩ | ⟨k, h5, h6, h7⟩
        · exact ⟨p, Or.inl ⟨h5, Nat.lt_of_lt_of_le (Nat.lt_trans h6 hbw) hw⟩, h7⟩
        · obtain ⟨r, h7, h8⟩ := ends_of_frees h5
          exact start (Nat.lt_of_le_of_lt (Nat.le_trans (hend r h8) h7) h6)
        · exact crash (Nat.lt_of_not_le fun h8 => hcalm k (Nat.le_of_not_lt (hcr k h7 h5)) h8 h7) h6 h7
  | @reclaims b s h hr hm h3 h4 =>
      obtain ⟨d', hm⟩ := hm
      obtain ⟨⟨ev, hj, hquiet⟩, hone, r, d'', h'', sh', h7, h8, h9, h10, h11⟩ :
          (∃ e, x.event j = some e ∧ e ≠ .crash ∧ e ≠ .crashWarm) ∧ (∀ f, x.Frees f h.base h.gen → j ≤ f) ∧
            ∃ r c h' shp, x.event r = some (.revoke c h' shp) ∧ h'.base = h.base ∧ h'.gen = h.gen ∧ Hb x r j ∧
              ¬ x.CrashBetween r j := by
        rcases hr with ⟨-, ⟨e, h', du, sh, hj, -⟩, hone, hr⟩ | ⟨⟨d, hj⟩, -, hone, hr⟩
        · exact ⟨⟨_, hj, nofun, nofun⟩, fun f hf => Nat.le_of_eq (hone f hf).symm, hr⟩
        · exact ⟨⟨_, hj, nofun, nofun⟩, fun f hf => Nat.le_of_lt (hone f hf), hr⟩
      have hrj := K.wf.hbForward _ _ h10
      by_cases hsame : h.base = base ∧ h.gen = gen
      · obtain ⟨p, h12, h13, h14⟩ := K.ended S (f := r)
          (Or.inl (Or.inr (Or.inr ⟨d'', h'', sh', h7, h8.trans hsame.1, h9.trans hsame.2⟩)))
        exact ⟨p, Or.inl ⟨h12, Nat.lt_of_le_of_lt h13 hrj⟩, h14⟩
      · have hne : a ≠ b := fun h5 => by
          rw [← h5] at hm
          obtain ⟨-, h6, h7⟩ := S.makes.same hm
          exact hsame ⟨h6.symm, h7.symm⟩
        have hl := (K.uses (c := d'') (h := h'') h7 ⟨rfl, rfl⟩).2
        have hm' := hm
        rw [← h8, ← h9] at hm'
        obtain ⟨hbr, hcr⟩ := K.born hl hm' ⟨_, h7⟩
        rcases K.apart S h1 h2 hm h3 h4 hne with ⟨p, h12, h13, h14⟩ | ⟨f, h12, h13⟩ | ⟨k, h12, h13, h14⟩
        · exact ⟨p, Or.inl ⟨h12, Nat.lt_trans (Nat.lt_trans h13 hbr) hrj⟩, h14⟩
        · exact start (Nat.lt_of_le_of_lt (hone f h12) h13)
        · refine crash ?_ h13 h14
          have h15 : r < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt (hcr k h14 h12)) fun h => by
            rcases h14 with h14 | h14 <;> (rw [← h, h7] at h14; cases h14)
          refine Nat.lt_of_le_of_ne (Nat.le_of_not_lt fun h16 => ?_) fun h => by
            rcases h14 with h14 | h14 <;> rw [← h, hj] at h14
            · exact hquiet.1 (Option.some.inj h14)
            · exact hquiet.2 (Option.some.inj h14)
          exact h11 ⟨k, h14, K.wf.crashIn k _ h14 h15, K.wf.crashOut k _ h14 ⟨_, hj⟩ h16⟩

end CellsKept

end Gabbro.Core.Axiomatic
