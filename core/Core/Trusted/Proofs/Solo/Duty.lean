module

public import Core.Trusted.Proofs.Solo.Change

/-
  What the program context of a solo execution owes at each event (`Duty`), and what follows for one event: an access
  or a free goes through a held handle of a live cell (`Dutiful.reached`, `Dutiful.freed`), and accesses of the program
  and of outside parties to one word are ordered (`Dutiful.cross`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The start that event `n` belongs to begins at `z`. -/
structure Since (x : Execution) (z n : Nat) : Prop where
  le : z ≤ n
  first : z = 0 ∨ x.Down (z - 1)
  up : ∀ k, z ≤ k → k < n → ¬ x.Down k

/-- The event shows nothing but public data. -/
def Shown : Ev → Prop
  | .access _ e _ _ => e.label = 0
  | .send _ m _ _ _ => m.label = 0
  | .alloc _ _ _ _ _ _ _ _ _ _ sh | .free _ _ _ sh | .endCtx _ sh => sh = 0
  | _ => True

/-- What the program context owes at the event `n` of the start at `z`,
with `B` words of memory: it reaches cells of its
    own in use, asks for no more memory than `B`, asks no question twice, keeps its clauses and ends without a cell. -/
def Duty (x : Execution) (B z n : Nat) : Ev → Prop
  | .access h e _ _ => ∃ a m, z ≤ a ∧ x.Mine a h.base m h.gen ∧ x.Alive a h.base h.gen n ∧ h.write = true ∧
      h.base ≤ e.loc ∧ e.loc < h.base + m
  | .free _ h _ _ => ∃ a m, z ≤ a ∧ x.Mine a h.base m h.gen ∧ x.Alive a h.base h.gen n ∧ h.write = true
  | .alloc _ _ s .. => ∀ cs : List Nat, cs.Nodup → (∀ a ∈ cs, z ≤ a ∧ ∃ b m g, x.Mine a b m g ∧ x.Alive a b g n) →
      (cs.map x.allocSize).sum + s ≤ B
  | .ask _ q => ∀ j, z ≤ j → j < n → x.event j ≠ some (.ask 0 q)
  | .clause _ b => b = true
  | .endCtx .. => ∀ a b m g, x.Mine a b m g → z ≤ a → a < n → ∃ f, f < n ∧ x.Frees f b g
  | _ => True

/-- A solo execution in which the program context does its duty at every event. -/
structure Dutiful (x : Execution) (hw : Hw) (B : Nat) : Prop where
  solo : Solo x hw
  tidy : ∀ n, x.Tidy n
  own : ∀ i e, x.event i = some e → e.ctx = 0 → e.ofHw = false → Shown e ∧ ∃ z, Since x z i ∧ Duty x B z i e

variable {x : Execution} {hw : Hw} {B : Nat}

theorem Since.within {z n a : Nat} (h : Since x z n) (ha : a < n) (hd : ¬ x.Down a)
    (hu : ∀ k, a < k → k < n → ¬ x.Down k) : z ≤ a := by
  refine Nat.le_of_not_lt fun hlt => ?_
  rcases h.first with rfl | h1
  · exact Nat.not_lt_zero _ hlt
  · rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hlt) with h2 | h2
    · exact hu _ h2 (Nat.lt_of_lt_of_le (Nat.sub_one_lt_of_lt hlt) h.le) h1
    · exact hd (h2 ▸ h1)

theorem Execution.Mine.up {a b m g : Nat} (h : x.Mine a b m g) : ¬ x.Down a := by
  obtain ⟨_, _, _, h⟩ := h
  rintro (h' | h') <;> cases h.symm.trans h'

theorem Execution.Theirs.up {a b m g : Nat} (h : x.Theirs hw a b m g) : ¬ x.Down a := by
  obtain ⟨_, _, _, -, -, h, -⟩ := h
  rintro (h' | h') <;> cases h.symm.trans h'

theorem Execution.Mine.freed_after {a b m g : Nat} (h : x.Mine a b m g) : ∀ {f}, x.event f = x.event a →
    ¬ x.Frees f b g := fun he ⟨_, _, _, _, h', _⟩ => by
  obtain ⟨_, _, _, h⟩ := h
  cases (h.symm.trans he.symm).trans h'

section solo

variable (S : Solo x hw)
include S

/-- The data every cell shares. -/
theorem Solo.plain {a b n g o l pu : Nat} {k : CellKind} (h : x.Created a b n g o l k pu) :
    l = 0 ∧ (k = .data ∨ k = .device) := by
  rcases h with ⟨c, d, ly, sh, h⟩ | ⟨c, d, ly, sh, w, h⟩
  · rcases S.ev _ _ h with h' | h' | h' <;> cases h' <;> first | exact ⟨rfl, .inl rfl⟩ | exact ⟨rfl, ‹_ ∨ _›⟩
  · rcases S.ev _ _ h with h' | h' | h' <;> cases h'

/-- Every access is one of a whole word. -/
theorem Solo.whole {i d : Nat} {h : Handle} {e : Event} {a : Option Nat} (he : x.event i = some (.access h e a d)) :
    e.part = {} ∧ e.base = none ∧ e.exch = none := by
  rcases S.ev _ _ he with h' | h' | h' <;> cases h' <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨‹_›, ‹_›, ‹_›⟩

theorem Solo.ends {f b g : Nat} : x.Ends f b g ↔ x.Frees f b g := by
  constructor
  · rintro (⟨c, h, d, sh, h1, h2, h3, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩)
    · exact ⟨c, h, d, sh, h1, h2, h3⟩
    · rcases S.ev _ _ h with h' | h' | h' <;> cases h'
    · rcases S.ev _ _ h with h' | h' | h' <;> cases h'
  · rintro ⟨c, h, d, sh, h1, h2, h3⟩
    refine .inl ⟨c, h, d, sh, h1, h2, h3, ?_⟩
    rintro ⟨_, _, _, _, -, h, -⟩
    rcases S.ev _ _ h with h' | h' | h' <;> cases h'

/-- Both kinds of cells as creations. -/
theorem Solo.cell {a b m g : Nat} (h : x.Mine a b m g ∨ x.Theirs hw a b m g) : ∃ o l k pu,
    x.Created a b m g o l k pu := by
  rcases h with h | ⟨_, _, _, -, -, h, -⟩
  · obtain ⟨o, h⟩ := h.created S
    exact ⟨_, _, _, _, h⟩
  · exact ⟨_, _, _, _, .inl ⟨_, _, _, _, h⟩⟩

theorem Solo.no_crash {i j : Nat} (h : ∀ k, i < k → k < j → ¬ x.Down k) : ¬ x.CrashBetween i j :=
  fun ⟨k, hk, h1, h2⟩ => h k (S.wf.hbForward _ _ h1) (S.wf.hbForward _ _ h2) hk

end solo

variable (D : Dutiful x hw B)
include D

/-- A live cell of the program context at one of its events: in use, and held by the context. -/
theorem Dutiful.here {a n m : Nat} {h : Handle} {e : Ev} (hm : x.Mine a h.base m h.gen) (ha : x.Alive a h.base h.gen n)
    (hw' : h.write = true) (he : x.event n = some e) (hc : e.ctx = 0) (hh : e.ofHw = false) :
    Hb x a n ∧ x.LiveAt n h.base h.gen ∧ x.Holds 0 h n := by
  have S := D.solo
  have hwf := S.wf
  obtain ⟨o, d, sh, hae⟩ := id hm
  have hb : Hb x a n := hwf.hbSame hae he hc.symm rfl hh ha.lt
  obtain ⟨_, hcr⟩ := hm.created S
  refine ⟨hb, ⟨a, _, _, _, _, _, hcr, hb, S.no_crash ha.up, fun f hf => ?_⟩, a, hb, .inl ⟨_, _, _, _, _, _, _, _,
    hae, hw'⟩,
    fun l h1 h2 hl => ?_⟩
  · have hf := S.ends.mp hf
    obtain ⟨_, _, _, hfe, -⟩ := S.frees hf
    rcases Nat.lt_trichotomy f n with h1 | h1 | h1
    · exact (ha.kept f h1 hf).elim
    · exact .inl h1
    · exact .inr (hwf.hbSame he hfe hc hh rfl h1)
  · have h1 := hwf.hbForward _ _ h1
    have h2 := hwf.hbForward _ _ h2
    rcases hl with ⟨_, _, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩ | ⟨_, hl⟩ | ⟨_, _, hl, -⟩ | ⟨_, hl⟩ | hl | hl | hl | ⟨_, _,
      _, hl⟩ |
      ⟨_, _, hl⟩
    · rcases S.ev _ _ hl with h' | h' | h' <;> cases h'
      exact absurd rfl ‹(0 : Ctx) ≠ 0›
    · exact ha.kept l h2 ⟨_, _, _, _, hl, rfl, rfl⟩
    · rcases S.ev _ _ hl with h' | h' | h' <;> cases h'
    · rcases S.ev _ _ hl with h' | h' | h' <;> cases h'
    · rcases S.ev _ _ hl with h' | h' | h' <;> cases h'
    · obtain ⟨-, z, hz, h3⟩ := D.own _ _ hl rfl rfl
      obtain ⟨f, h4, h5⟩ := h3 a _ _ _ hm (hz.within h1 hm.up fun k h4 h5 => ha.up k h4 (Nat.lt_trans h5 h2)) h1
      exact ha.kept f (Nat.lt_trans h4 h2) h5
    · exact ha.up l h1 h2 (.inl hl)
    · exact ha.up l h1 h2 (.inr hl)
    · rcases S.ev _ _ hl with h' | h' | h' <;> cases h'
    · rcases S.ev _ _ hl with h' | h' | h' <;> cases h'
    · rcases S.ev _ _ hl with h' | h' | h' <;> cases h'

/-- A cell an outside party created is in use as long as no crash comes. -/
theorem Dutiful.there {a n b m g : Nat} (h : x.Theirs hw a b m g) (hb : Hb x a n)
    (hu : ∀ k, a < k → k < n → ¬ x.Down k) : x.LiveAt n b g := by
  obtain ⟨_, _, _, _, hc⟩ := D.solo.cell (.inr h)
  exact ⟨a, _, _, _, _, _, hc, hb, D.solo.no_crash hu, fun f hf =>
    (D.solo.theirs_kept (D.tidy (f + 1)) (Nat.lt_succ_self f) h (D.solo.ends.mp hf)).elim⟩

/-- An access: it cites no answer, carries public data, and goes through a held handle of a live cell to a word of it.
-/
theorem Dutiful.reached {i d : Nat} {h : Handle} {e : Event} {a : Option Nat} (he : x.event i = some (.access h e a
    d)) :
    a = none ∧ e.label = 0 ∧ (e.kind.writes = true → h.write = true) ∧ ∃ n m,
      (e.ctx = 0 ∧ x.Mine n h.base m h.gen ∨ e.ctx ≠ 0 ∧ x.Theirs hw n h.base m h.gen) ∧ Hb x n i ∧
      (∀ k, n < k → k < i → ¬ x.Down k) ∧ x.Holds e.ctx h i ∧ x.LiveAt i h.base h.gen ∧ h.base ≤ e.loc ∧
      e.loc < h.base + m := by
  have S := D.solo
  have mine : e.ctx = 0 → e.label = 0 ∧ (e.kind.writes = true → h.write = true) ∧ ∃ n m,
      (e.ctx = 0 ∧ x.Mine n h.base m h.gen ∨ e.ctx ≠ 0 ∧ x.Theirs hw n h.base m h.gen) ∧ Hb x n i ∧
      (∀ k, n < k → k < i → ¬ x.Down k) ∧ x.Holds e.ctx h i ∧ x.LiveAt i h.base h.gen ∧ h.base ≤ e.loc ∧
      e.loc < h.base + m := fun hc => by
    obtain ⟨h1, z, -, n, m, -, h2, h3, h4, h5, h6⟩ := D.own _ _ he hc rfl
    obtain ⟨h7, h8, h9⟩ := D.here h2 h3 h4 he hc rfl
    exact ⟨h1, fun _ => h4, n, m, .inl ⟨hc, h2⟩, h7, h3.up, by rw [hc]; exact h9, h8, h5, h6⟩
  rcases S.ev _ _ he with h' | h' | h'
  · cases h' <;> exact ⟨rfl, mine rfl⟩
  · cases h' with
    | access _ _ hc hk _ hl _ hr _ _ _ =>
      obtain ⟨n, m, h1, h2, h3, h4, h5, h6⟩ := S.reach (D.tidy i) (Nat.le_refl i) he hc
      refine ⟨rfl, hl, fun hk' => ?_, n, m, .inr ⟨hc, h1⟩, h2, h3, h4, D.there h1 h2 h3, h5, h6⟩
      rcases hk with hk | hk
      · exact hr hk
      · rw [hk] at hk'; cases hk'
  · cases h'

/-- A free: the program context frees a cell of its own through a held handle. -/
theorem Dutiful.freed {i d sh : Nat} {c : Ctx} {h : Handle} (he : x.event i = some (.free c h d sh)) :
    c = 0 ∧ h.write = true ∧ sh = 0 ∧ ∃ n m, x.Mine n h.base m h.gen ∧ x.Alive n h.base h.gen i ∧ Hb x n i ∧
      x.LiveAt i h.base h.gen ∧ x.Holds c h i := by
  have hc : c = 0 := by rcases D.solo.ev _ _ he with h' | h' | h' <;> cases h'; rfl
  subst hc
  obtain ⟨h1, z, -, n, m, -, h2, h3, h4⟩ := D.own _ _ he rfl rfl
  obtain ⟨h5, h6, h7⟩ := D.here h2 h3 h4 he rfl rfl
  exact ⟨rfl, h4, h1, n, m, h2, h3, h5, h6, h7⟩

/-- Of two cells that overlap, one of the program context live at `i` and one of an outside party live at `j`, the event
    `i` comes before the creation of the other cell, or `j` before the creation of the first. -/
theorem Dutiful.cross {i j a b m g a' b' m' g' : Nat} {e e' : Ev} (hi : x.event i = some e) (hj : x.event j = some e')
    (hu : ¬ x.Down i) (hu' : ¬ x.Down j) (hf : ¬ x.Frees i b g) (h1 : x.Mine a b m g) (h2 : x.LiveAt i b g)
    (h3 : Hb x a i) (h4 : ∀ k, a < k → k < i → ¬ x.Down k) (h5 : x.Theirs hw a' b' m' g') (h6 : Hb x a' j)
    (h7 : ∀ k, a' < k → k < j → ¬ x.Down k) (h8 : b < b' + m') (h9 : b' < b + m) : Hb x i j ∨ Hb x j i := by
  have S := D.solo
  have ord := S.wf.hbForward
  obtain ⟨_, hc⟩ := id (h1.created S)
  obtain ⟨_, _, _, _, hc'⟩ := S.cell (.inr h5)
  have late : ∀ {k u v : Nat} {e : Ev}, x.event v = some e → ¬ x.Down v → (∀ k, u < k → k < v → ¬ x.Down k) → x.Down k →
      Hb x u k → Hb x v k := fun {k u v e} he hv h hk h' => by
    refine S.wf.hbDown hk ?_
    rcases Nat.lt_trichotomy k v with h2 | rfl | h2
    · exact (h k (ord _ _ h') h2 hk).elim
    · exact (hv hk).elim
    · exact h2
  obtain ⟨-, -, h⟩ := S.rt.disjoint.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hc'
    (fun he => h1.not_theirs (he ▸ h5)) h8 h9
  rcases h with ⟨f, h, h'⟩ | ⟨f, h, -⟩ | ⟨k, hk, h, h'⟩ | ⟨k, hk, h, h'⟩
  · obtain ⟨_, _, _, _, _, _, _, -, -, hl⟩ := h2
    rcases hl f (S.ends.mpr h) with rfl | hl
    · exact (hf h).elim
    · exact .inl (.trans (.trans hl h') h6)
  · exact (S.theirs_kept (D.tidy (f + 1)) (Nat.lt_succ_self f) h5 h).elim
  · exact .inl (.trans (.trans (late hi hu h4 hk h) h') h6)
  · exact .inr (.trans (.trans (late hj hu' h7 hk h) h') h3)

end Gabbro.Core.Axiomatic
