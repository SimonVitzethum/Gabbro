module

public import Core.Trusted.Proofs.Platform.Drive

/-!
  An adversary that lets one thread of S run along a script with one random answer: the script may depend on the draw
  from the step after it on. Every history it reaches is the script's for a draw, it is valid and asks once, and an
  expectation over its histories is the weighted sum over the draws.
-/

@[expose] public section

namespace Gabbro.Core.S

open Gabbro.Core.Ref (expOfG ReachedG Drawable)

/-- A script: what happens at each step, for each draw, and the step the draw happens at. -/
structure Play where
  R : Nat
  ws : List Nat
  first : Lone
  act : Nat → Nat → LoneAct

namespace Play

variable (P : Play) (img : SImage) (os : Os) (hw : SHw)

/-- The run before step `n` for the draw `d`. -/
def path (d : Nat) : Nat → Lone
  | 0 => P.first
  | n + 1 => (path d n).next os hw (P.act d n)

/-- The step `n` for the draw `d`. -/
def mv (d n : Nat) : SChoice :=
  ((P.path os hw d n).event (P.act d n), (P.path os hw d (n + 1)).state os)

/-- The history of `n` steps for the draw `d`. -/
def hist (d n : Nat) : List SChoice := (List.range n).map (P.mv os hw d)

/-- The draw a history shows. -/
def drawn (h : List SChoice) : Nat :=
  match h[P.R]? with
  | some (some (.call _ _ _ r _), _) => r
  | _ => 0

/-- The adversary. -/
def adv : SAdversary := fun h => P.mv os hw (P.drawn h) h.length

/-- What makes the script one: it starts where S does, before the draw it does not know it, at the step of the draw the
    drawn answer comes, no other step draws, and every step is one of S. -/
structure Fits : Prop where
  fresh : os.freshRandom = true
  start : P.first.state os = SState.start os
  before : ∀ d n, n < P.R → P.act d n = P.act 0 n
  draw : ∀ d, P.act d P.R = .answer d
  asked : drawS img (P.mv os hw 0 P.R) = some P.ws
  other : ∀ d n, d < P.ws.length → n ≠ P.R → drawS img (P.mv os hw d n) = none
  zero : Drawable (some P.ws) 0
  can : ∀ d n, d < P.ws.length → (P.path os hw d n).Can img.code os hw (P.act d n)

variable {P img os hw}

theorem hist_succ (d n : Nat) : P.hist os hw d (n + 1) = P.hist os hw d n ++ [P.mv os hw d n] := by
  simp only [hist, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem hist_length (d n : Nat) : (P.hist os hw d n).length = n := by
  simp only [hist, List.length_map, List.length_range]

theorem hist_get {d n i : Nat} (h : i < n) : (P.hist os hw d n)[i]? = some (P.mv os hw d i) := by
  simp only [hist, List.getElem?_map, List.getElem?_range h, Option.map_some]

theorem hist_take {d n j : Nat} (h : j ≤ n) : (P.hist os hw d n).take j = P.hist os hw d j := by
  simp only [hist, ← List.map_take, List.take_range, Nat.min_eq_left h]

namespace Fits

variable (F : P.Fits img os hw)
include F

theorem last (d n : Nat) : lastS os (P.hist os hw d n) = (P.path os hw d n).state os := by
  cases n with
  | zero => exact F.start.symm
  | succ n => rw [hist_succ, lastS, List.getLast?_concat]; rfl

theorem path_before (d : Nat) : ∀ n, n ≤ P.R → P.path os hw d n = P.path os hw 0 n
  | 0, _ => rfl
  | n + 1, h => by
    rw [path, path, path_before d n (Nat.le_of_succ_le h), F.before d n h]

theorem mv_before (d : Nat) {n : Nat} (h : n < P.R) : P.mv os hw d n = P.mv os hw 0 n := by
  rw [mv, mv, F.path_before d n h.le, F.path_before d (n + 1) h, F.before d n h]

theorem hist_before (d : Nat) {n : Nat} (h : n ≤ P.R) : P.hist os hw d n = P.hist os hw 0 n :=
  List.map_congr_left fun _ hi => F.mv_before d (Nat.lt_of_lt_of_le (List.mem_range.1 hi) h)

theorem drawn_after {d n : Nat} (h : P.R < n) : P.drawn (P.hist os hw d n) = d := by
  rw [drawn, hist_get h, mv, F.draw]
  rfl

theorem drawn_before {d n : Nat} (h : n ≤ P.R) : P.drawn (P.hist os hw d n) = 0 := by
  rw [drawn, List.getElem?_eq_none (by rw [hist_length]; exact h)]

theorem adv_before {d n : Nat} (h : n ≤ P.R) : P.adv os hw (P.hist os hw d n) = P.mv os hw 0 n := by
  rw [adv, F.drawn_before h, hist_length]

theorem adv_other {d n : Nat} (h : n ≠ P.R) : P.adv os hw (P.hist os hw d n) = P.mv os hw d n := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · rw [F.adv_before h.le, F.mv_before d h]
  · rw [adv, F.drawn_after h, hist_length]

theorem free_other {d n : Nat} (hd : d < P.ws.length) (h : n ≠ P.R) :
    drawSF img os (P.adv os hw (P.hist os hw d n)) = none := by
  rw [drawSF, F.fresh, F.adv_other h]
  exact F.other d n hd h

theorem drawn_here (d : Nat) : drawSF img os (P.adv os hw (P.hist os hw d P.R)) = some P.ws := by
  rw [drawSF, F.fresh, F.adv_before (Nat.le_refl _)]
  exact F.asked

theorem filled (d e : Nat) (he : e < P.ws.length) :
    fillSF os hw (P.hist os hw d P.R) (P.adv os hw (P.hist os hw d P.R)) e = P.mv os hw e P.R := by
  have hc := F.can e P.R he
  rw [F.draw] at hc
  obtain ⟨-, -, -, -, -, hs, hp, -, hm, hu, -⟩ := hc
  have h0 : (lastS os (P.hist os hw 0 P.R)).threads 0 = some (P.path os hw 0 P.R).t := by rw [F.last]; rfl
  rw [fillSF, F.fresh, F.adv_before (Nat.le_refl _), F.hist_before d (Nat.le_refl _), fillS, mv, F.draw 0]
  simp only [Lone.event, h0]
  rw [F.last, mv, F.draw e, path, F.draw e, F.path_before e _ (Nat.le_refl _)]
  rw [F.path_before e _ (Nat.le_refl _)] at hs hp hm hu
  rw [Lone.called hs hp hm hu]
  rfl

theorem pick (d e n : Nat) (hd : d < P.ws.length)
    (he : Drawable (drawSF img os (P.adv os hw (P.hist os hw d n))) e) :
    ∃ d', d' < P.ws.length ∧ (n ≠ P.R → d' = d) ∧ P.hist os hw d n = P.hist os hw d' n ∧
      pickSF img os hw (P.adv os hw) (P.hist os hw d n) e = P.mv os hw d' n := by
  by_cases h : n = P.R
  · subst h
    rw [F.drawn_here] at he
    have he' := (he _ rfl).1
    refine ⟨e, he', fun h => absurd rfl h, ?_, ?_⟩
    · rw [F.hist_before d (Nat.le_refl _), F.hist_before e (Nat.le_refl _)]
    · rw [pickSF, F.drawn_here]
      exact F.filled d e he'
  · refine ⟨d, hd, fun _ => rfl, rfl, ?_⟩
    rw [pickSF, F.free_other hd h]
    exact F.adv_other h

/-- Every history the adversary reaches is the script's for a draw. -/
theorem reached {h : List SChoice} (hr : ReachedSF img os hw (P.adv os hw) h) :
    ∃ d, d < P.ws.length ∧ h = P.hist os hw d h.length := by
  induction hr with
  | nil => exact ⟨0, (F.zero _ rfl).1, rfl⟩
  | @step h e he _ ih =>
    obtain ⟨d, hd, hh⟩ := ih
    generalize h.length = n at hh
    subst hh
    obtain ⟨d', hd', -, h1, h2⟩ := F.pick d e n hd he
    refine ⟨d', hd', ?_⟩
    rw [List.length_append, hist_length, List.length_singleton, hist_succ, ← h1, ← h2]
    rfl

/-- Every history of a draw with a positive weight is reached. -/
theorem reaches {d : Nat} (hd : Drawable (some P.ws) d) :
    ∀ n, ReachedSF img os hw (P.adv os hw) (P.hist os hw d n)
  | 0 => .nil
  | n + 1 => by
    have ih := reaches hd n
    by_cases h : n = P.R
    · subst h
      have := ReachedG.step (rnd := fun _ ch => drawSF img os ch) d (by rw [F.drawn_here]; exact hd) ih
      rw [F.drawn_here] at this
      rw [hist_succ]
      exact (F.filled d d (hd _ rfl).1) ▸ this
    · have hf := F.free_other (hd _ rfl).1 h
      have := ReachedG.step (rnd := fun _ ch => drawSF img os ch) 0 (by rw [hf]; exact nofun) ih
      rw [hf] at this
      rw [hist_succ]
      exact (F.adv_other h) ▸ this

/-- It is valid where the script lets the outside write only through windows. -/
theorem valid (ho : ∀ d n, d < P.ws.length → OutsideKeeps (traceOf os (P.hist os hw d n)) img hw hw.confined) :
    ValidSF img os hw (P.adv os hw) := by
  refine ⟨fun h hr => ?_, fun h e hr he => ?_⟩ <;> obtain ⟨d, hd, hh⟩ := F.reached hr <;>
    generalize h.length = n at hh <;> subst hh
  · exact ho d n hd
  · obtain ⟨d', hd', -, h1, h2⟩ := F.pick d e n hd he
    rw [h2, h1, F.last]
    cases hev : (P.path os hw d' n).event (P.act d' n) with
    | none =>
      refine .inl ⟨hev, ?_⟩
      show ((P.path os hw d' n).next os hw (P.act d' n)).state os = _
      cases ha : P.act d' n <;> rw [ha] at hev <;> first | rfl | cases hev
    | some ev => exact .inr ⟨ev, hev, Lone.step (F.can d' n hd') hev⟩

/-- Every call it makes is the call the thread stands at. -/
theorem once : OnceS img os hw (P.adv os hw) := by
  intro h e hr he k n args r ps hc
  obtain ⟨d, hd, hh⟩ := F.reached hr
  generalize h.length = i at hh
  subst hh
  obtain ⟨d', hd', -, h1, h2⟩ := F.pick d e i hd he
  rw [h2] at hc
  rw [h1, F.last]
  have hcan := F.can d' i hd'
  have hc' : (P.path os hw d' i).event (P.act d' i) = some (.call k n args r ps) := hc
  cases ha : P.act d' i <;> rw [ha] at hc' hcan <;> cases hc'
  exact ⟨_, rfl, hcan.2.1, rfl, rfl⟩

omit F in
theorem exp_step {f : List SChoice → ℚ} {A : SAdversary} {n : Nat} {h : List SChoice}
    (hn : drawSF img os (A h) = none) : expOfG (fun _ ch => drawSF img os ch) (fillSF os hw) A f (n + 1) h =
      expOfG (fun _ ch => drawSF img os ch) (fillSF os hw) A f n (h ++ [A h]) := by
  rw [expOfG, hn]

/-- After the draw the history is the script's. -/
theorem exp_after (f : List SChoice → ℚ) {d : Nat} (hd : d < P.ws.length) : ∀ m n, P.R < n →
    expOfG (fun _ ch => drawSF img os ch) (fillSF os hw) (P.adv os hw) f m (P.hist os hw d n) =
      f (P.hist os hw d (n + m))
  | 0, _, _ => rfl
  | m + 1, n, h => by
    rw [exp_step (F.free_other hd (Nat.ne_of_gt h)), F.adv_other (Nat.ne_of_gt h), ← hist_succ,
      exp_after f hd m (n + 1) (Nat.lt_succ_of_lt h), Nat.add_right_comm, Nat.add_assoc]

/-- Before the draw there is one history. -/
theorem exp_before (f : List SChoice → ℚ) (m : Nat) : ∀ i n, n + i = P.R →
    expOfG (fun _ ch => drawSF img os ch) (fillSF os hw) (P.adv os hw) f (i + m) (P.hist os hw 0 n) =
      expOfG (fun _ ch => drawSF img os ch) (fillSF os hw) (P.adv os hw) f m (P.hist os hw 0 P.R)
  | 0, n, h => by rw [Nat.zero_add, show n = P.R from h]
  | i + 1, n, h => by
    have hn : n ≠ P.R := by omega
    rw [Nat.add_right_comm, exp_step (F.free_other (F.zero _ rfl).1 hn), F.adv_other hn, ← hist_succ]
    exact exp_before f m i (n + 1) (by omega)

/-- An expectation is the weighted sum over the draws. -/
theorem expected (f : List SChoice → ℚ) (m : Nat) :
    expSF img os hw (P.adv os hw) f (P.R + 1 + m) =
      ((List.range P.ws.length).map fun d =>
        ((P.ws.getD d 0 : ℚ) / (P.ws.sum : ℚ)) * f (P.hist os hw d (P.R + 1 + m))).sum := by
  have h0 := F.exp_before f (m + 1) P.R 0 (Nat.zero_add _)
  rw [expSF, show P.R + 1 + m = P.R + (m + 1) by omega]
  refine h0.trans ?_
  rw [expOfG, F.drawn_here]
  refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
  have hd' := List.mem_range.1 hd
  have := F.exp_after f hd' m (P.R + 1) (Nat.lt_succ_self _)
  rw [F.filled 0 d hd', F.hist_before 0 (Nat.le_refl _), ← F.hist_before d (Nat.le_refl _), ← hist_succ, this,
    show P.R + 1 + m = P.R + (m + 1) by omega]

end Fits

end Play

end Gabbro.Core.S
