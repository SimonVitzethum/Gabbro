module

public import Core.Trusted.Proofs.Ideal.MoveB.Swapped
public import Core.Trusted.Proofs.Axiomatic.Flow

/-
  The records an execution keeps event by event are the same before an event and before it at its new place: cells,
  shape, labels, handles, locks, tickets and the queue of device writes (`Swapped.fold`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

/-- Two records that take the same steps, but for a step at `o` that does nothing and stands after its neighbour in the
    other. -/
theorem fold_raw {α : Type} {X Y : Nat → α} {sx sy : Nat → α → α} {o : Nat} (h0 : Y 0 = X 0)
    (hx : ∀ n, X (n + 1) = sx n (X n)) (hy : ∀ n, Y (n + 1) = sy n (Y n)) (h1 : ∀ a, sy o a = a)
    (h2 : ∀ a, sy (o + 1) a = sx o a) (h3 : ∀ a, sx (o + 1) a = a)
    (h4 : ∀ k, k ≠ o → k ≠ o + 1 → ∀ a, sy k a = sx k a) :
    (∀ n, n ≠ o + 1 → Y n = X n) ∧ Y (o + 1) = X o := by
  have low : ∀ n, n ≤ o → Y n = X n := by
    intro n
    induction n with
    | zero => exact fun _ => h0
    | succ n ih =>
        intro hn
        rw [hx, hy, ih (Nat.le_of_succ_le hn)]
        exact h4 n (Nat.ne_of_lt hn) (Nat.ne_of_lt (Nat.lt_succ_of_lt hn)) _
  have mid : Y (o + 1) = X o := by rw [hy, h1, low o (Nat.le_refl o)]
  have high : ∀ d, Y (o + 2 + d) = X (o + 2 + d) := by
    intro d
    induction d with
    | zero => rw [Nat.add_zero, hy, mid, h2, hx (o + 1), h3, hx]
    | succ d ih =>
        rw [← Nat.add_assoc, hx, hy, ih]
        exact h4 _ (by omega) (by omega) _
  refine ⟨fun n hn => ?_, mid⟩
  rcases Nat.lt_or_ge o n with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show o + 2 ≤ n by omega)
    exact high d
  · exact low n h

namespace Swapped

/-- A record of the events in their order, which the quiet event does not change: it stands the same before every other
    event, and after it. -/
theorem fold (S : Swapped x y f m o c) {α : Type} {X Y : Nat → α} {sx sy : Nat → α → α} (h0 : Y 0 = X 0)
    (hx : ∀ n, X (n + 1) = sx n (X n)) (hy : ∀ n, Y (n + 1) = sy n (Y n)) (h1 : ∀ a, sx m a = a)
    (h2 : ∀ a, sy (f m) a = a) (h3 : ∀ k, k ≠ m → ∀ a, sy (f k) a = sx k a) {k : Nat} (hk : k ≠ m) :
    Y (f k) = X k ∧ Y (f k + 1) = X (k + 1) := by
  have hn := S.near
  rw [S.at_m] at h2
  have ho : ∀ a, sy m a = sx o a := by
    have h4 := h3 o (by rcases hn with h | h <;> omega)
    rw [S.at_o] at h4
    exact h4
  have h4 : ∀ k, k ≠ m → k ≠ o → ∀ a, sy k a = sx k a := fun k h h' => by
    have h5 := h3 k h
    rw [S.else_ k h h'] at h5
    exact h5
  rcases hn with rfl | rfl
  · obtain ⟨h5, h6⟩ := fold_raw h0 hx hy h2 ho h1 fun k h h' => h4 k h' h
    by_cases h7 : k = o
    · rw [h7, S.at_o, h6]
      refine ⟨rfl, ?_⟩
      rw [h5 _ (by omega), hx (o + 1), h1]
    · rw [S.else_ k hk h7]
      exact ⟨h5 k hk, h5 _ (by omega)⟩
  · obtain ⟨h5, h6⟩ := fold_raw h0.symm hy hx h1 (fun a => (ho a).symm) h2 fun k h h' a => (h4 k h h' a).symm
    by_cases h7 : k = m + 1
    · rw [h7, S.at_o]
      exact ⟨h6.symm, ((h5 (m + 1 + 1) (by omega)).trans ((hy (m + 1)).trans (h2 _))).symm⟩
    · rw [S.else_ k hk h7]
      exact ⟨(h5 k h7).symm, (h5 _ (by omega)).symm⟩

/-- A record that reads the events only up to the positions they name. -/
theorem fold_ev (S : Swapped x y f m o c) {α : Type} {X Y : Nat → α} {s : Option Ev → α → α} (h0 : Y 0 = X 0)
    (hx : ∀ n, X (n + 1) = s (x.event n) (X n)) (hy : ∀ n, Y (n + 1) = s (y.event n) (Y n))
    (h1 : ∀ e a, e.still = true → s (some e) a = a) (h2 : ∀ g e a, s (some (Ev.recite g e)) a = s (some e) a)
    {k : Nat} (hk : k ≠ m) : Y (f k) = X k ∧ Y (f k + 1) = X (k + 1) := by
  obtain ⟨e, h3, h4, -⟩ := S.quiet
  refine S.fold h0 hx hy (fun a => by rw [h3]; exact h1 _ _ h4) (fun a => ?_) (fun j _ a => ?_) hk
  · rw [S.some_ h3, h2]; exact h1 _ _ h4
  · cases h5 : x.event j with
    | none => rw [S.ev, h5]; rfl
    | some e => rw [S.some_ h5, h2]

theorem cells (S : Swapped x y f m o c) {k : Nat} (hk : k ≠ m) : y.cellsAt (f k) = x.cellsAt k :=
  (S.fold_ev (s := fun e a b => Execution.cellsStep e a b) (X := x.cellsAt) (Y := y.cellsAt) rfl (fun _ => rfl)
    (fun _ => rfl) (fun e a h => by cases e <;> first | rfl | cases h) (fun g e a => by cases e <;> rfl) hk).1

/-- What an event adds to the label of the memory shape. -/
def shapeStep : Option Ev → Nat → Nat
  | some (.alloc _ _ _ _ _ _ _ _ _ _ sh), a | some (.allocFresh _ _ _ _ _ _ _ _ _ _ sh _), a
    | some (.free _ _ _ sh), a | some (.grant _ _ _ _ sh), a | some (.share _ _ _ sh), a
    | some (.quarantine _ _ sh), a | some (.revoke _ _ sh), a | some (.protect _ _ sh), a | some (.endCtx _ sh), a
    | some (.switchDomain _ _ sh), a | some (.preempt _ _ _ sh), a => joinLabel a sh
  | _, a => a

theorem shape_succ (x : Execution) (n : Nat) : x.shapeAt (n + 1) = shapeStep (x.event n) (x.shapeAt n) := by
  cases h : x.event n with
  | none => simp only [Execution.shapeAt, h, shapeStep]
  | some e => cases e <;> simp only [Execution.shapeAt, h, shapeStep]

theorem shape (S : Swapped x y f m o c) {k : Nat} (hk : k ≠ m) : y.shapeAt (f k) = x.shapeAt k :=
  (S.fold_ev (s := shapeStep) (X := x.shapeAt) (Y := y.shapeAt) rfl (shape_succ x)
    (shape_succ y) (fun e a h => by cases e <;> first | rfl | cases h) (fun g e a => by cases e <;> rfl) hk).1

theorem sizes (S : Swapped x y f m o c) {k : Nat} (hk : k ≠ m) : y.sizesAt (f k) = x.sizesAt k := by
  funext b
  rw [Execution.sizesAt, Execution.sizesAt, S.cells hk]

/-- What an event adds to the label of the pool. -/
def poolStep : Option Ev → Nat → Nat
  | some (.alloc _ _ _ _ _ _ _ _ d _ sh), a | some (.allocFresh _ _ _ _ _ _ _ _ d _ sh _), a =>
    if d = 0 then a else joinLabel a sh
  | some (.free _ _ _ sh), a => joinLabel a sh
  | _, a => a

theorem pool_succ (x : Execution) (n : Nat) : x.poolAt (n + 1) = poolStep (x.event n) (x.poolAt n) := by
  cases h : x.event n with
  | none => simp only [Execution.poolAt, h, poolStep]
  | some e => cases e <;> simp only [Execution.poolAt, h, poolStep]

theorem room (S : Swapped x y f m o c) (hw : Hw) {k : Nat} (hk : k ≠ m) : y.roomAt hw (f k) = x.roomAt hw k := by
  rw [Execution.roomAt, Execution.roomAt, S.shape hk, (S.fold_ev (s := poolStep) (X := x.poolAt) (Y := y.poolAt) rfl
    (pool_succ x) (pool_succ y) (fun e a h => by cases e <;> first | rfl | cases h)
    (fun g e a => by cases e <;> rfl) hk).1]

/-- The label of the youngest creation at `b` after one more event. -/
def youngestStep (b : Nat) : Option Ev → Nat → Nat
  | some (.alloc _ b' _ _ _ label _ _ _ _ _), a | some (.allocFresh _ b' _ _ _ label _ _ _ _ _ _), a =>
    if b' = b then label else a
  | _, a => a

theorem youngest_succ (x : Execution) (b n : Nat) :
    x.youngestAllocLabel b (n + 1) = youngestStep b (x.event n) (x.youngestAllocLabel b n) := by
  cases h : x.event n with
  | none => simp only [Execution.youngestAllocLabel, h, youngestStep]
  | some e => cases e <;> simp only [Execution.youngestAllocLabel, h, youngestStep]

theorem youngest (S : Swapped x y f m o c) (b : Nat) {k : Nat} (hk : k ≠ m) :
    y.youngestAllocLabel b (f k) = x.youngestAllocLabel b k :=
  (S.fold_ev (s := youngestStep b) (X := x.youngestAllocLabel b) (Y := y.youngestAllocLabel b) rfl
    (youngest_succ x b) (youngest_succ y b) (fun e a h => by cases e <;> first | rfl | cases h)
    (fun g e a => by cases e <;> rfl) hk).1

theorem created_label (S : Swapped x y f m o c) (h : Handle) {k : Nat} (hk : k ≠ m) :
    y.createdLabelAt h (f k) = x.createdLabelAt h k := by
  unfold Execution.createdLabelAt
  rw [S.cells hk]
  simp only [S.youngest h.base hk]

/-- One more event of a list of the events that are there. -/
theorem run_succ {α : Type} (e : Nat → Option Ev) (s : α → Ev → α) (a : α) (n : Nat) :
    ((List.range (n + 1)).filterMap e).foldl s a = (e n).elim (((List.range n).filterMap e).foldl s a)
      (s (((List.range n).filterMap e).foldl s a)) := by
  rw [List.range_succ, List.filterMap_append, List.foldl_append]
  cases h : e n with
  | none => rw [List.filterMap_cons_none h]; rfl
  | some e => rw [List.filterMap_cons_some h]; rfl

/-- A record folded over the events. -/
theorem run (S : Swapped x y f m o c) {α : Type} (s : α → Ev → α) (a : α) (h1 : ∀ e a, e.still = true → s a e = a)
    (h2 : ∀ g e a, s a (Ev.recite g e) = s a e) {k : Nat} (hk : k ≠ m) :
    ((List.range (f k)).filterMap y.event).foldl s a = ((List.range k).filterMap x.event).foldl s a :=
  (S.fold_ev (s := fun e a => e.elim a (s a)) (X := fun n => ((List.range n).filterMap x.event).foldl s a)
    (Y := fun n => ((List.range n).filterMap y.event).foldl s a) rfl (run_succ x.event s a) (run_succ y.event s a)
    (fun e a h => h1 e a h) (fun g e a => h2 g e a) hk).1

theorem held (S : Swapped x y f m o c) (d : Ctx) {k : Nat} (hk : k ≠ m) : y.heldList d (f k) = x.heldList d k :=
  congrArg Prod.snd (S.run _ _ (fun e a h => by cases e <;> first | rfl | cases h) (fun g e a => by cases e <;> rfl) hk)

theorem locks (S : Swapped x y f m o c) {k : Nat} (hk : k ≠ m) : y.locksAt (f k) = x.locksAt k :=
  S.run _ _ (fun e a h => by cases e <;> first | rfl | cases h) (fun g e a => by cases e <;> rfl) hk

theorem tickets (S : Swapped x y f m o c) {k : Nat} (hk : k ≠ m) : y.ticketsAt (f k) = x.ticketsAt k :=
  S.run _ _ (fun e a h => by cases e <;> first | rfl | cases h) (fun g e a => by cases e <;> rfl) hk

/-- The queue of the posting at `w` stands the same before every event but the quiet one, and after it. -/
theorem queued (S : Swapped x y f m o c) (l : Nat) (h : Handle) (e : Event) {w : Nat} (hw : w ≠ m) {k : Nat}
    (hk : k ≠ m) : identAlive y.event l h e (f w) (f k) = identAlive x.event l h e w k ∧
      identAlive y.event l h e (f w) (f k + 1) = identAlive x.event l h e w (k + 1) := by
  have succ : ∀ (E : Nat → Option Ev) (w n : Nat), identState E l h e w (n + 1) =
      identStep E l h e w (identState E l h e w n) n := fun E w n => by
    unfold identState
    rw [List.range_succ, List.foldl_append]; rfl
  obtain ⟨e0, h3, h4, -⟩ := S.quiet
  have h5 := S.fold (X := identState x.event l h e w) (Y := identState y.event l h e (f w))
    (sx := fun n a => identStep x.event l h e w a n) (sy := fun n a => identStep y.event l h e (f w) a n) rfl
    (succ _ _) (succ _ _) (fun a => ?_) (fun a => ?_) (fun j hj a => ?_) hk
  · exact ⟨congrArg Prod.snd h5.1, congrArg Prod.snd h5.2⟩
  · unfold identStep
    rw [h3]
    cases e0 <;> first | rfl | cases h4
  · unfold identStep
    rw [S.some_ h3]
    cases e0 <;> first | rfl | cases h4
  · unfold identStep
    rw [S.ev]
    cases h6 : x.event j with
    | none => rfl
    | some e1 =>
        have h7 : decide (f j = f w) = decide (j = w) := decide_eq_decide.mpr ⟨S.inj, congrArg f⟩
        have h8 : (if f j < f w then 1 else 0) = if j < w then 1 else 0 := if_congr (S.lt_iff hj hw) rfl rfl
        cases e1 <;> first | rfl | (simp only [Option.map_some, Ev.recite, h7, h8])

end Swapped

end Gabbro.Core.Axiomatic
