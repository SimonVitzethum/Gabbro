module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Meet

/-
  What a step shows and tells of a context is a matter of the run up to the step (`record_same`, `input_same`), if the
  step loads no word: two runs with the same start show the same there.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

/-- The two runs are the same up to step `i` inclusive. -/
def SameTo (tr tr' : S.STrace) (i : Nat) : Prop := ∀ j, j ≤ i → tr[j]? = tr'[j]?

/-- Step `i` loads no word. -/
def Loadless (img : S.SImage) (e : S.SEv) : Prop :=
  ∀ k r, e = .exec k r → (∀ d o, img.code r ≠ some (.load d o)) ∧ ∀ l o q, img.code r ≠ some (.locked l o q)

section same

variable {img : S.SImage} {tr tr' ref : S.STrace} {c n i : Nat}

theorem SameTo.start (h : SameTo tr tr' i) : tr.startOf i = tr'.startOf i := by
  unfold S.STrace.startOf
  congr 1
  exact List.filter_congr fun j hj => by rw [h j (Nat.le_of_lt (List.mem_range.mp hj))]

theorem SameTo.op (h : SameTo tr tr' i) : tr.op img i = tr'.op img i := by
  unfold S.STrace.op
  rw [h i (Nat.le_refl i)]

theorem SameTo.ctx (h : SameTo tr tr' i) (k : Nat) : tr.ctx img i k = tr'.ctx img i k := by
  unfold S.STrace.ctx S.STrace.threadAt
  rw [h i (Nat.le_refl i)]

theorem SameTo.ranges (h : SameTo tr tr' i) {m : Nat} (hm : m ≤ i + 1) :
    S.mappedRanges img tr n m = S.mappedRanges img tr' n m := by
  unfold S.mappedRanges
  refine List.filterMap_congr fun j hj => ?_
  have hj : j ≤ i := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hm)
  rw [h j hj, SameTo.start fun x hx => h x (Nat.le_trans hx hj)]

theorem SameTo.placed (h : SameTo tr tr' i) {m : Nat} (hm : m ≤ i + 1) :
    S.placed img tr ref n m = S.placed img tr' ref n m := by
  funext a
  unfold S.placed
  rw [h.ranges hm]

theorem SameTo.opIn (h : SameTo tr tr' i) : S.opIn img tr ref n i = S.opIn img tr' ref n i := by
  unfold S.opIn
  rw [h.op, h.placed (Nat.le_succ i)]

theorem SameTo.argsIn (h : SameTo tr tr' i) (m : Nat) (args : List Nat) :
    S.argsIn img tr ref n i m args = S.argsIn img tr' ref n i m args := by
  unfold S.argsIn
  rw [h.placed (Nat.le_succ i)]
  simp only [h.ctx]

theorem record_same (h : SameTo tr tr' i) (hl : ∀ q, tr'[i]? = some q → Loadless img q.2) :
    S.recordIn img tr ref c n i = S.recordIn img tr' ref c n i := by
  unfold S.recordIn
  have ht : tr.thread i = tr'.thread i := by
    unfold S.STrace.thread
    rw [h i (Nat.le_refl i)]
  rw [h.start, ht]
  simp only [h.ctx, h.opIn, h.argsIn, h.placed (Nat.le_refl _), h i (Nat.le_refl i)]
  cases h3 : tr'[i]? with
  | none => rfl
  | some q =>
    obtain ⟨s, e⟩ := q
    cases e with
    | exec k r =>
      have h4 := hl _ h3 k r rfl
      dsimp only
      cases s.threads k with
      | none => rfl
      | some t =>
        cases h5 : img.code r with
        | none => rfl
        | some x =>
          cases x with
          | load d o => exact absurd h5 (h4.1 d o)
          | locked l o q => exact absurd h5 (h4.2 l o q)
          | _ => rfl
    | _ => rfl

theorem input_same (h : SameTo tr tr' i) (hl : ∀ q, tr'[i]? = some q → Loadless img q.2) :
    S.inputIn img tr ref c n i = S.inputIn img tr' ref c n i := by
  unfold S.inputIn
  rw [h.start]
  simp only [h.placed (Nat.le_succ i), h i (Nat.le_refl i)]
  cases h3 : tr'[i]? with
  | none => rfl
  | some q =>
    obtain ⟨s, e⟩ := q
    cases e with
    | exec k r =>
      have h4 := hl _ h3 k r rfl
      dsimp only
      cases s.threads k with
      | none => rfl
      | some t =>
        cases h5 : img.code r with
        | none => rfl
        | some x =>
          cases x with
          | load d o => exact absurd h5 (h4.1 d o)
          | locked l o q => exact absurd h5 (h4.2 l o q)
          | _ => rfl
    | _ => rfl

/-- A step of a thread of another context, or of a buffer, shows and tells nothing. -/
theorem other_shows {s : S.SState} {e : S.SEv} (hi : tr[i]? = some (s, e))
    (h : (∃ k p, e = .drain k p) ∨ ∃ k t, ((∃ r, e = .exec k r) ∨ ∃ m a r ps, e = .call k m a r ps) ∧
      s.threads k = some t ∧ img.decl.ctxOf t.entry ≠ some c) :
    S.recordIn img tr ref c n i = none ∧ S.inputIn img tr ref c n i = none := by
  rcases h with ⟨k, p, rfl⟩ | ⟨k, t, h1, h2, h3⟩
  · constructor
    · unfold S.recordIn
      rw [show tr.thread i = none by unfold S.STrace.thread; rw [hi]; rfl]
      split <;> rfl
    · unfold S.inputIn
      rw [hi]
      split <;> rfl
  · have h4 : tr.ctx img i k ≠ some c := by
      unfold S.STrace.ctx S.STrace.threadAt
      rw [hi]
      show (s.threads k).bind _ ≠ _
      rw [h2]
      exact h3
    have h5 : tr.thread i = some k := by
      unfold S.STrace.thread
      rw [hi]
      rcases h1 with ⟨r, rfl⟩ | ⟨m, a, r, ps, rfl⟩ <;> rfl
    constructor
    · unfold S.recordIn
      rw [h5]
      dsimp only
      rw [if_neg h4, ite_self]
    · unfold S.inputIn
      rw [hi]
      split
      · rcases h1 with ⟨r, rfl⟩ | ⟨m, a, r, ps, rfl⟩
        · dsimp only
          rw [h2]
          cases img.code r with
          | none => rfl
          | some x => cases x <;> first | rfl | exact if_neg fun h => h3 h.1
        · dsimp only
          rw [h2]
          exact if_neg h3
      · rfl

/-- A list over a range whose middle part is silent. -/
theorem silent_middle {α : Type} {f : Nat → Option α} {m : Nat} : ∀ {k : Nat}, (∀ i, m ≤ i → i < m + k → f i = none) →
    (List.range (m + k + 1)).filterMap f = (List.range m).filterMap f ++ (f (m + k)).toList
  | 0, _ => by
    rw [Nat.add_zero, List.range_succ, List.filterMap_append]
    cases h : f m <;> simp only [List.filterMap_cons, List.filterMap_nil, h, Option.toList]
  | k + 1, h => by
    rw [List.range_succ, List.filterMap_append, ← Nat.add_assoc, silent_middle fun i h1 h2 => h i h1 (by omega),
      h (m + k) (Nat.le_add_right _ _) (by omega)]
    cases h : f (m + k + 1) <;>
      simp only [List.filterMap_cons, List.filterMap_nil, h, Option.toList, List.append_nil]

end same

end Gabbro.Core.Lang.M0a
