module

public import Core.Trusted.Proofs.Asked
public import Core.Lang.M0a.Proofs.Port.Told
public import Core.Trusted.Proofs.Ideal.MoveB.Folds

/-
  What the events of an execution leave behind - cells, handles, words and what survives a crash - is the same in an
  execution at another time (`Ported`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

namespace Ported

variable {x y : Execution} {f g : Nat → Nat} (P : Ported x y f g)
include P

/-! ### Records -/

omit P in
/-- A record no event of a stretch changes is the same after it. -/
theorem skip {α : Type} {X : Nat → α} {s : Option Ev → α → α} (hx : ∀ n, X (n + 1) = s (x.event n) (X n))
    (hg : ∀ e a, gone e = true → s (some e) a = a) {n : Nat} : ∀ m, n ≤ m →
    (∀ j, n ≤ j → j < m → ∃ e, x.event j = some e ∧ gone e = true) → X m = X n := by
  intro m
  induction m with
  | zero => intro h _; rw [Nat.le_zero.mp h]
  | succ m ih =>
    intro h h1
    rcases Nat.lt_or_eq_of_le h with h | h
    · obtain ⟨e, h2, h3⟩ := h1 m (Nat.le_of_lt_succ h) (Nat.lt_succ_self m)
      rw [hx, h2, hg e _ h3]
      exact ih (Nat.le_of_lt_succ h) fun j h4 h5 => h1 j h4 (Nat.lt_succ_of_lt h5)
    · rw [h]

/-- What lies in no place of the second execution is left out. -/
theorem out {m : Nat} (h : g (f m) ≠ m) : ∃ e, x.event m = some e ∧ gone e = true := by
  by_contra hn
  refine h (P.gf m fun e he => ?_)
  cases hg : gone e with
  | false => rfl
  | true => exact (hn ⟨e, he, hg⟩).elim

/-- A record kept event by event stands the same before an event in both executions. -/
theorem fold {α : Type} {X Y : Nat → α} {s : Option Ev → α → α} (h0 : Y 0 = X 0)
    (hx : ∀ n, X (n + 1) = s (x.event n) (X n)) (hy : ∀ n, Y (n + 1) = s (y.event n) (Y n))
    (hg : ∀ e a, gone e = true → s (some e) a = a) (ht : ∀ e e' a, Told f e e' → s (some e') a = s (some e) a) :
    ∀ k, Y k = X (g k) := by
  intro k
  induction k with
  | zero =>
    rw [h0]
    refine (skip hx hg (g 0) (Nat.zero_le _) fun j _ h => P.out fun h1 => ?_).symm
    rw [← h1] at h
    exact Nat.not_lt_zero _ ((P.mono _ _).mp h)
  | succ k ih =>
    have h1 : X (g (k + 1)) = X (g k + 1) := by
      refine skip hx hg _ ((P.mono _ _).mpr (Nat.lt_succ_self k)) fun j h2 h3 => P.out fun h4 => ?_
      rw [← h4] at h2 h3
      have h5 := (P.mono _ _).mp (Nat.lt_of_succ_le h2)
      have h6 := (P.mono _ _).mp h3
      omega
    rw [h1, hx, hy, ih]
    rcases P.ev k with ⟨h2, h3⟩ | ⟨e, e', h2, h3, h4⟩
    · rw [h2, h3]
    · rw [h2, h3]; exact ht _ _ _ h4

theorem cells (k : Nat) : y.cellsAt k = x.cellsAt (g k) :=
  P.fold (s := fun e a b => Execution.cellsStep e a b) (X := x.cellsAt) (Y := y.cellsAt) rfl (fun _ => rfl)
    (fun _ => rfl) (fun e a h => by cases e <;> first | rfl | cases h) (fun e e' a h => by cases h <;> rfl) k

theorem shape (k : Nat) : y.shapeAt k = x.shapeAt (g k) :=
  P.fold (s := Swapped.shapeStep) (X := x.shapeAt) (Y := y.shapeAt) rfl (Swapped.shape_succ x) (Swapped.shape_succ y)
    (fun e a h => by cases e <;> first | rfl | cases h) (fun e e' a h => by cases h <;> rfl) k

/-- The label of the youngest creation at `base` after one more event. -/
def youngStep (base : Nat) (e : Option Ev) (a : Nat) : Nat :=
  match e with
  | some (.alloc _ b _ _ _ label ..) => if b = base then label else a
  | some (.allocFresh _ b _ _ _ label ..) => if b = base then label else a
  | _ => a

omit P in
theorem young_succ (z : Execution) (base n : Nat) :
    z.youngestAllocLabel base (n + 1) = youngStep base (z.event n) (z.youngestAllocLabel base n) := by
  rw [Execution.youngestAllocLabel]
  cases z.event n with
  | none => rfl
  | some e => cases e <;> rfl

theorem createdLabel (h : Handle) (k : Nat) : y.createdLabelAt h k = x.createdLabelAt h (g k) := by
  have h1 := P.fold (s := youngStep h.base) (X := x.youngestAllocLabel h.base) (Y := y.youngestAllocLabel h.base) rfl
    (young_succ x h.base) (young_succ y h.base) (fun e a h => by cases e <;> first | rfl | cases h)
    (fun e e' a h => by cases h <;> rfl) k
  rw [Execution.createdLabelAt, Execution.createdLabelAt, P.cells, h1]

/-- The contexts of the program and the handles of context `c` after one more event. -/
def heldNext (c : Ctx) (e : Option Ev) (p : List Ctx × List Handle) : List Ctx × List Handle :=
  e.elim p fun e => (ownStep p.1 e, heldStep c p.1 p.2 e)

omit P in
theorem held_succ (z : Execution) (c : Ctx) (n : Nat) :
    ((List.range (n + 1)).filterMap z.event).foldl (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e)) ([0], []) =
      heldNext c (z.event n)
        (((List.range n).filterMap z.event).foldl (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e)) ([0], [])) := by
  rw [List.range_succ, List.filterMap_append, List.foldl_append, List.filterMap_cons, List.filterMap_nil]
  cases z.event n <;> rfl

/-- A context holds the same handles in the same order. -/
theorem heldList (c : Ctx) (k : Nat) : y.heldList c k = x.heldList c (g k) :=
  congrArg Prod.snd (P.fold (s := heldNext c)
    (X := fun n => ((List.range n).filterMap x.event).foldl (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e))
        ([0], []))
    (Y := fun n => ((List.range n).filterMap y.event).foldl (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e))
        ([0], []))
    rfl (held_succ x c) (held_succ y c) (fun e a h => by cases e <;> first | rfl | cases h)
    (fun e e' a h => by cases h <;> rfl) k)

/-! ### Crashes and cells -/

theorem crashBetween {a b : Nat} : y.CrashBetween a b ↔ x.CrashBetween (g a) (g b) := by
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    exact ⟨g k, P.crash_of h1, P.hb_of h2, P.hb_of h3⟩
  · rintro ⟨k, h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := P.crash_to h1
    exact ⟨f k, h4, P.hb_iff.mpr (by rw [h5]; exact h2), P.hb_iff.mpr (by rw [h5]; exact h3)⟩

theorem cutBefore {a b : Nat} : y.CutBefore a b ↔ x.CutBefore (g a) (g b) := by
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    exact ⟨g k, (P.mono _ _).mpr h1, P.crash_of h2, P.hb_of h3⟩
  · rintro ⟨k, h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := P.crash_to h2
    exact ⟨f k, (P.lt_left h5).mpr h1, h4, P.hb_iff.mpr (by rw [h5]; exact h3)⟩

/-- The events of one start that a test picks are as many in both, if the test picks none that is gone. -/
theorem picked {T : Option Ev → Bool} (h0 : T none = false) (hg : ∀ e, gone e = true → T (some e) = false)
    (ht : ∀ e e', Told f e e' → T (some e') = T (some e)) (n : Nat) : y.picked T n = x.picked T (g n) := by
  have stay : ∀ {k}, T (x.event k) = true → g (f k) = k := fun {k} h => P.gf k fun e he => by
    cases hx : gone e with
    | false => rfl
    | true => rw [he, hg e hx] at h; cases h
  refine Nat.le_antisymm (picked_le g (fun a b _ _ _ _ h => by rw [← P.fg a, h, P.fg]) fun k h1 h2 h3 => ?_)
    (picked_le f (fun a b _ _ ha hb h => by rw [← stay ha, h, stay hb]) fun k h1 h2 h3 => ?_)
  · refine ⟨(P.mono _ _).mpr h1, ?_, fun h => h3 (P.cutBefore.mpr h)⟩
    rcases P.ev k with ⟨h4, h5⟩ | ⟨e, e', h4, h5, h6⟩
    · rw [h5, h0] at h2
      cases h2
    · rw [h4, ← ht e e' h6, ← h5]
      exact h2
  · have h4 := stay h2
    refine ⟨(P.lt_left h4).mpr h1, ?_, fun h => h3 (by have := P.cutBefore.mp h; rwa [h4] at this)⟩
    rcases P.ev (f k) with ⟨h5, _⟩ | ⟨e, e', h5, h6, h7⟩
    · rw [h4] at h5
      rw [h5, h0] at h2
      cases h2
    · rw [h4] at h5
      rw [h6, ht e e' h7, ← h5]
      exact h2

/-- The same questions are open. -/
theorem openAsk {n c q : Nat} : y.OpenAsk n c q ↔ x.OpenAsk (g n) c q := by
  rw [Execution.OpenAsk, Execution.OpenAsk, askCount_eq, askCount_eq, recvCount_eq, recvCount_eq,
    P.picked (T := evAsks c q) rfl (fun e h => by cases e <;> first | rfl | cases h) (fun e e' h => by cases h <;> rfl),
    P.picked (T := evAnswers c q) rfl (fun e h => by cases e <;> first | rfl | cases h)
      fun e e' h => by cases h <;> rfl]

theorem created_to {a b s gn o l : Nat} {k : CellKind} {p : Nat} (h : x.Created a b s gn o l k p) :
    y.Created (f a) b s gn o l k p ∧ g (f a) = a := by
  rcases h with ⟨c, d, ly, shp, h⟩ | ⟨_, _, _, _, _, h⟩
  · obtain ⟨d', h1⟩ := P.alloc_to h
    exact ⟨.inl ⟨c, d', ly, shp, h1⟩, P.back h rfl⟩
  · exact (P.simple _ _ h).elim

theorem created_of {a b s gn o l : Nat} {k : CellKind} {p : Nat} (h : y.Created a b s gn o l k p) :
    x.Created (g a) b s gn o l k p := by
  rcases h with ⟨c, d, ly, shp, h⟩ | ⟨_, _, _, _, _, h⟩
  · obtain ⟨d', h1⟩ := P.alloc_of h
    exact .inl ⟨c, d', ly, shp, h1⟩
  · exact (P.simple' _ _ h).elim

theorem ends_to {a b gn : Nat} (h : x.Ends a b gn) : y.Ends (f a) b gn ∧ g (f a) = a := by
  rcases h with ⟨c, h, d, shp, h1, h2, h3, -⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
  · obtain ⟨d', h4⟩ := P.free_to h1
    exact ⟨.inl ⟨c, h, d', shp, h4, h2, h3, fun ⟨_, _, _, _, _, h5, _⟩ => (P.simple' _ _ h5).elim⟩, P.back h1 rfl⟩
  · exact (P.simple _ _ h).elim
  · exact (P.simple _ _ h).elim

theorem ends_of {a b gn : Nat} (h : y.Ends a b gn) : x.Ends (g a) b gn := by
  rcases h with ⟨c, h, d, shp, h1, h2, h3, -⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
  · obtain ⟨d', h4⟩ := P.free_of h1
    exact .inl ⟨c, h, d', shp, h4, h2, h3, fun ⟨_, _, _, _, _, h5, _⟩ => (P.simple _ _ h5).elim⟩
  · exact (P.simple' _ _ h).elim
  · exact (P.simple' _ _ h).elim

theorem endedBefore_of {b gn i : Nat} (h : y.EndedBefore b gn i) : x.EndedBefore b gn (g i) := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨g r, (P.mono _ _).mpr h1, P.ends_of h2⟩

theorem liveAt {i b gn : Nat} (h : x.LiveAt (g i) b gn) : y.LiveAt i b gn := by
  obtain ⟨a, s, o, l, k, p, h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6⟩ := P.created_to h1
  refine ⟨f a, s, o, l, k, p, h5, P.hb_iff.mpr (by rw [h6]; exact h2),
    fun h => h3 (by have := P.crashBetween.mp h; rwa [h6] at this), fun u hu => ?_⟩
  exact (h4 _ (P.ends_of hu)).imp (fun h => by rw [← P.fg u, h, P.fg]) P.hb_iff.mpr

theorem frees_to {a b gn : Nat} (h : x.Frees a b gn) : y.Frees (f a) b gn ∧ g (f a) = a := by
  obtain ⟨c, h, d, shp, h1, h2⟩ := h
  obtain ⟨d', h3⟩ := P.free_to h1
  exact ⟨⟨c, h, d', shp, h3, h2⟩, P.back h1 rfl⟩

/-! ### Handles -/

theorem gives {c : Ctx} {h : Handle} {s : Nat} (H : x.Gives c h s) : y.Gives c h (f s) ∧ g (f s) = s := by
  rcases H with ⟨sz, o, l, k, p, d, ly, shp, h1, h2⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨d, a, shp, h1⟩ |
    ⟨d, shp, h1⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩
  · obtain ⟨d', h3⟩ := P.alloc_to h1
    exact ⟨.inl ⟨sz, o, l, k, p, d', ly, shp, h3, h2⟩, P.back h1 rfl⟩
  · exact (P.simple _ _ h1).elim
  · obtain ⟨_, h2, h3⟩ := P.into h1 rfl
    cases h3
    exact ⟨.inr (.inr (.inl ⟨d, _, shp, h2⟩)), P.back h1 rfl⟩
  · obtain ⟨_, h2, h3⟩ := P.into h1 rfl
    cases h3
    exact ⟨.inr (.inr (.inr (.inl ⟨d, shp, h2⟩))), P.back h1 rfl⟩
  · exact (P.simple _ _ h1).elim
  · exact (P.simple _ _ h1).elim

theorem loses {c : Ctx} {h : Handle} {s : Nat} (H : y.Loses c h s) : x.Loses c h (g s) := by
  rcases H with ⟨d, a, shp, h1⟩ | ⟨d, shp, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1, _⟩ | ⟨shp, h1⟩ | h1 | h1 | h1 |
    ⟨_, _, _, h1⟩ | ⟨_, _, h1⟩
  · obtain ⟨_, h2, h3⟩ := P.of h1
    cases h3
    exact .inl ⟨d, _, shp, h2⟩
  · obtain ⟨d', h2⟩ := P.free_of h1
    exact .inr (.inl ⟨d', shp, h2⟩)
  · exact (P.simple' _ _ h1).elim
  · exact (P.simple' _ _ h1).elim
  · exact (P.simple' _ _ h1).elim
  · obtain ⟨_, h2, h3⟩ := P.of h1
    cases h3
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨shp, h2⟩)))))
  · exact (P.crash_of (.inl h1)).elim (fun h => .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
      fun h => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact (P.simple' _ _ h1).elim
  · exact (P.simple' _ _ h1).elim
  · exact (P.simple' _ _ h1).elim
  · exact (P.simple' _ _ h1).elim

theorem holds {c : Ctx} {h : Handle} {i : Nat} (H : x.Holds c h (g i)) : y.Holds c h i := by
  obtain ⟨s, h1, h2, h3⟩ := H
  obtain ⟨h4, h5⟩ := P.gives h2
  exact ⟨f s, P.hb_iff.mpr (by rw [h5]; exact h1), h4, fun l h6 h7 h8 =>
    h3 (g l) (by have := P.hb_of h6; rwa [h5] at this) (P.hb_of h7) (P.loses h8)⟩

/-- A stale translation of an outside party stays one. -/
theorem staleBefore {hw hw' : Hw} (hf : hw.iommuFlushOnRevoke = true) {c : Ctx} {h : Handle} {i : Nat}
    (H : x.StaleBefore hw c h (g i)) : y.StaleBefore hw' c h i := by
  obtain ⟨r, h1, -, h3, h4, h5⟩ := H
  obtain ⟨h6, h7, h', h8, h9, h10⟩ := h5.resolve_left fun h => nomatch h.symm.trans hf
  obtain ⟨k1, k2⟩ := P.ends_to h6
  refine ⟨f r, by rw [← P.mono, k2]; exact h1, .inl k1, fun u hu1 hu2 hu => ?_, fun u hu1 hu2 hu => ?_,
    .inr ⟨k1, fun _ _ _ _ _ h => (P.simple' _ _ h).elim, h', h8, h9, P.holds h10⟩⟩
  · obtain ⟨_, h11, h12⟩ := P.of hu
    cases h12
    exact h3 (g u) (by rw [← P.mono, k2] at hu1; exact hu1) ((P.mono _ _).mpr hu2) h11
  · obtain ⟨_, h11, h12⟩ := P.of hu
    cases h12
    exact h4 (g u) (by rw [← P.mono, k2] at hu1; exact hu1) ((P.mono _ _).mpr hu2) h11

/-! ### Words -/

theorem zeroes_to {u l : Nat} (h : x.Zeroes u l) : y.Zeroes (f u) l ∧ g (f u) = u := by
  rcases h with ⟨c, b, s, gn, o, lb, k, p, d, ly, shp, h1, h2, h3, -⟩ | ⟨_, _, h, _⟩
  · obtain ⟨d', h4⟩ := P.alloc_to h1
    refine ⟨.inl ⟨c, b, s, gn, o, lb, k, p, d', ly, shp, h4, h2, h3, ?_⟩, P.back h1 rfl⟩
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
    exact nomatch h.symm.trans P.dury
  · exact (P.simple _ _ h).elim

theorem zeroes_of {u l : Nat} (h : y.Zeroes u l) : x.Zeroes (g u) l := by
  rcases h with ⟨c, b, s, gn, o, lb, k, p, d, ly, shp, h1, h2, h3, -⟩ | ⟨_, _, h, _⟩
  · obtain ⟨d', h4⟩ := P.alloc_of h1
    refine .inl ⟨c, b, s, gn, o, lb, k, p, d', ly, shp, h4, h2, h3, ?_⟩
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
    exact nomatch h.symm.trans P.durx
  · exact (P.simple' _ _ h).elim

theorem writesAt_to {u l : Nat} (h : x.WritesAt u l) : y.WritesAt (f u) l ∧ g (f u) = u := by
  rcases h with ⟨h, e, a, d, h1, h2, h3⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩
  · obtain ⟨_, h4, h5⟩ := P.into h1 rfl
    cases h5
    exact ⟨.inl ⟨h, _, _, _, h4, h2, h3⟩, P.back h1 rfl⟩
  all_goals exact (P.simple _ _ h).elim

theorem writesAt_of {u l : Nat} (h : y.WritesAt u l) : x.WritesAt (g u) l := by
  rcases h with ⟨h, e, a, d, h1, h2, h3⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩
  · obtain ⟨_, h4, h5⟩ := P.of h1
    cases h5
    exact .inl ⟨h, _, _, _, h4, h2, h3⟩
  all_goals exact (P.simple' _ _ h).elim

omit P in
/-- A word of the stage is updated by a write or an allocation. -/
theorem updates_simple {z : Execution} (hs : ∀ k e, z.event k = some e → Simple e) {u l : Nat} (h : z.Updates u l) :
    z.WritesAt u l ∨ z.Zeroes u l := by
  rcases h with h | h | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩
  · exact .inl h
  · exact .inr h
  all_goals exact (hs _ _ h).elim

theorem updates_to {u l : Nat} (h : x.Updates u l) : y.Updates (f u) l ∧ g (f u) = u := by
  rcases updates_simple P.simple h with h | h
  · exact ⟨.inl (P.writesAt_to h).1, (P.writesAt_to h).2⟩
  · exact ⟨.inr (.inl (P.zeroes_to h).1), (P.zeroes_to h).2⟩

theorem updates_of {u l : Nat} (h : y.Updates u l) : x.Updates (g u) l :=
  (updates_simple P.simple' h).elim (fun h => .inl (P.writesAt_of h)) fun h => .inr (.inl (P.zeroes_of h))

theorem updateValue {u l v : Nat} (h : x.UpdateValue u l v) : y.UpdateValue (f u) l v ∧ g (f u) = u := by
  rcases h with ⟨h, e, a, d, h1, h2⟩ | ⟨⟨c, b, s, gn, o, lb, k, p, d, ly, shp, h1⟩ | ⟨_, _, h⟩, h2⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩, _⟩ | ⟨_, h⟩ |
    ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩
  · obtain ⟨_, h4, h5⟩ := P.into h1 rfl
    cases h5
    exact ⟨.inl ⟨h, _, _, _, h4, h2⟩, P.back h1 rfl⟩
  · obtain ⟨d', h4⟩ := P.alloc_to h1
    exact ⟨.inr (.inl ⟨.inl ⟨c, b, s, gn, o, lb, k, p, d', ly, shp, h4⟩, h2⟩), P.back h1 rfl⟩
  all_goals exact (P.simple _ _ h).elim

theorem seedVal (l : Nat) : y.seedVal l = x.seedVal l := by
  unfold Execution.seedVal
  rw [P.durx, P.dury]

theorem readValue {l v : Nat} {rf : Option Nat} (h : ReadValue x l rf v) : ReadValue y l (rf.map f) v := by
  cases rf with
  | none => exact h.trans (P.seedVal l).symm
  | some w => exact (P.updateValue h).1

/-- What a crash may leave it may leave. -/
theorem mayPersist {u l k : Nat} (hu : g (f u) = u) (h : x.MayPersist u l (g k)) : y.MayPersist (f u) l k := by
  have calm : ∀ {a b}, g (f a) = a → x.NoCrashBetween a (g b) → y.NoCrashBetween (f a) b := by
    intro a b ha H m h4 h5 h6
    have h5 := P.hb_of h5
    rw [ha] at h5
    exact H _ (P.crash_of h4) h5 (P.hb_of h6)
  have made : ∀ {p}, x.Persists p l → y.Persists (f p) l ∧ g (f p) = p := by
    rintro p (⟨_, _, h, _⟩ | h)
    · exact (P.simple _ _ h).elim
    · obtain ⟨_, h4, h5⟩ := P.into h rfl
      cases h5
      exact ⟨.inr h4, P.back h rfl⟩
  rcases h with h | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩ | ⟨p, h4, h5, h6, h7, h8⟩ | ⟨h4, h5⟩ | ⟨p, h4, h5, h6, h7⟩ |
    ⟨_, _, h, _⟩
  · exact .inl (P.zeroes_to h).1
  · exact (P.simple _ _ h).elim
  · exact (P.simple _ _ h).elim
  · exact (P.simple _ _ h).elim
  · obtain ⟨h9, h10⟩ := made h4
    refine .inr (.inr (.inr (.inr (.inl ⟨f p, h9, fun h => h5 ((P.hb h10 hu).mp h), P.hb_iff.mpr (by rwa [h10]),
      calm hu (by rwa [h10]), (P.lt hu h10).mpr h8⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨(P.writesAt_to h4).1, calm hu h5⟩)))))
  · obtain ⟨h9, h10⟩ := made h4
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨f p, h9, (P.hb hu h10).mpr h5, P.hb_iff.mpr (by rwa [h10]),
      calm hu (by rwa [h10])⟩))))))
  · exact (P.simple _ _ h).elim

/-- What may survive a crash may survive it. -/
theorem survives {u l j : Nat} (hu : g (f u) = u) (h : x.Survives u l (g j)) : y.Survives (f u) l j :=
  fun k h1 h2 h3 => P.mayPersist hu (h (g k) (P.crash_of h1) (by have h2 := P.hb_of h2; rwa [hu] at h2) (P.hb_of h3))

/-- What surely survives did so before. -/
theorem surely_of {u l j : Nat} (h : y.SurelySurvives u l j) : x.SurelySurvives (g u) l (g j) := by
  intro k h1 h2 h3
  obtain ⟨h4, h5⟩ := P.crash_to h1
  obtain ⟨_, _, _, h6, _⟩ := h (f k) h4 (P.hb_iff.mpr (by rwa [h5])) (P.hb_iff.mpr (by rwa [h5]))
  exact (P.simple' _ _ h6).elim

end Ported

end Gabbro.Core.Lang.M0a.Port
