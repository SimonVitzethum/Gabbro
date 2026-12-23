module

public import Core.Trusted.Proofs.Shown
public import Core.Trusted.Runs.Flow
import Mathlib.Data.List.Induction

/-
  The newest answer to a question by its place among the answers received: the message a take hands out is the one whose
  receipt the answer legs name, and later answers do not change what was the last before a point.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The last place before `b` among the answers whose entry satisfies `q`. -/
def lastIdx (rs : List (Ctx × Msg)) (b : Nat) (q : Ctx × Msg → Bool) : Option Nat :=
  (List.range rs.length).reverse.find? fun i => i < b && match rs[i]? with
    | some e => q e
    | none => false

theorem lastReceived_eq (s : State) (b : Nat) (q : Ctx × Msg → Bool) :
    lastReceivedIdx s b q = (lastIdx s.received b q).bind fun i => (s.received[i]?).map fun e => (i, e.2) := rfl

theorem find_congr_ {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.find? f = l.find? g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.find?_cons, List.find?_cons, h x List.mem_cons_self,
      find_congr_ fun y hy => h y (List.mem_cons_of_mem _ hy)]

variable {rs : List (Ctx × Msg)} {e : Ctx × Msg} {b : Nat} {q : Ctx × Msg → Bool}

theorem last_below : (List.range rs.length).reverse.find? (fun i => i < b && match (rs ++ [e])[i]? with
    | some e => q e
    | none => false) = lastIdx rs b q :=
  find_congr_ fun i hi => by
    rw [List.getElem?_append_left (List.mem_range.mp (List.mem_reverse.mp hi))]

theorem range_push : (List.range (rs ++ [e]).length).reverse = rs.length :: (List.range rs.length).reverse := by
  rw [List.length_append, List.length_singleton, List.range_succ, List.reverse_append]
  rfl

/-- A later answer does not change what was the last before `b`. -/
theorem last_push (h : b ≤ rs.length) : lastIdx (rs ++ [e]) b q = lastIdx rs b q := by
  rw [lastIdx, range_push, List.find?_cons, decide_eq_false (Nat.not_lt.mpr h), Bool.false_and]
  exact last_below

theorem last_top : lastIdx
    (rs ++ [e]) (rs ++ [e]).length q = if q e = true then some rs.length else lastIdx rs rs.length q := by
  have hl : (rs ++ [e]).length = rs.length + 1 := by rw [List.length_append, List.length_singleton]
  rw [lastIdx, range_push, List.find?_cons, hl, decide_eq_true (Nat.lt_succ_self _), List.getElem?_concat_length,
    Bool.true_and]
  cases hq : q e with
  | true =>
    dsimp only
    rw [hq, if_pos rfl]
  | false =>
    dsimp only
    rw [hq, if_neg Bool.false_ne_true]
    refine (find_congr_ fun i hi => ?_).trans (last_below (e := e) (b := rs.length))
    have hi := List.mem_range.mp (List.mem_reverse.mp hi)
    rw [decide_eq_true hi, decide_eq_true (Nat.lt_succ_of_lt hi)]

/-- The last answer that satisfies `q`, by its place and as the filter gives it; it is also the last for every property
    it has that says more than `q`. -/
theorem last_spec (rs : List (Ctx × Msg)) (q : Ctx × Msg → Bool) :
    (lastIdx rs rs.length q = none ∧ rs.filter q = []) ∨ ∃ i e, lastIdx rs rs.length q = some i ∧ rs[i]? = some e ∧
      q e = true ∧ (rs.filter q).getLast? = some e ∧
        ∀ q' : Ctx × Msg → Bool, q' e = true → (∀ x, q' x = true → q x = true) → lastIdx rs rs.length q' = some i := by
  induction rs using List.reverseRecOn with
  | nil => exact .inl ⟨rfl, rfl⟩
  | append_singleton rs e ih =>
    rw [last_top, List.filter_append]
    cases hq : q e with
    | true =>
      refine .inr ⟨rs.length, e, if_pos rfl, List.getElem?_concat_length, hq, ?_, fun q' h _ => ?_⟩
      · rw [List.filter_cons, if_pos hq, List.filter_nil, List.getLast?_concat]
      · rw [last_top, if_pos h]
    | false =>
      have hn : [e].filter q = [] := by rw [List.filter_cons, hq]; rfl
      rw [hn, List.append_nil, if_neg Bool.false_ne_true]
      rcases ih with h | ⟨i, x, h1, h2, h3, h4, h5⟩
      · exact .inl h
      · refine .inr ⟨i, x, h1, ?_, h3, h4, fun q' h h' => ?_⟩
        · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]
          exact h2
        · rw [last_top, if_neg fun he => ?_]
          · exact h5 q' h h'
          · have := h' e he
            rw [hq] at this
            cases this

/-- The newest answer to question `z`, by its receipt and as a take hands it out. -/
theorem newest_spec (s : State) (ep : Nat) (c : Ctx) (z : Nat) :
    (newestTagged s ep c z = none ∧ newestReceived s c z = none) ∨ ∃ i x,
      newestTagged s ep c z = some (.receipt c ep i x) ∧
      newestReceived s c z = some x ∧ x.qid = z ∧
        lastReceivedIdx s s.received.length (fun e => decide (e.1 = c ∧ e.2 = x)) = some (i, x) := by
  rw [newestTagged, newestReceived, lastReceived_eq]
  rcases last_spec s.received fun e => decide (e.1 = c ∧ e.2.qid = z) with ⟨h1, h2⟩ | ⟨i, e, h1, h2, h3, h4, h5⟩
  · rw [h1, h2]
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨h6, h7⟩ := decide_eq_true_eq.mp h3
    refine .inr ⟨i, e.2, ?_, by rw [h4]; rfl, h7, ?_⟩
    · rw [h1, Option.bind_some, h2]
      rfl
    · rw [lastReceived_eq, h5 _ (decide_eq_true ⟨h6, rfl⟩) fun x hx => ?_, Option.bind_some, h2]
      · rfl
      · obtain ⟨h8, h9⟩ := decide_eq_true_eq.mp hx
        exact decide_eq_true ⟨h8, by rw [h9]; exact h7⟩

/-- What a take shows, by its receipt and as it hands it out: nothing at an open question. -/
theorem shown_spec (s : State) (ep : Nat) (c : Ctx) (z : Nat) :
    (shownTagged s ep c z = none ∧ shownAnswer s c z = none) ∨ ∃ i x,
      shownTagged s ep c z = some (.receipt c ep i x) ∧
      shownAnswer s c z = some x ∧ x.qid = z ∧
        lastReceivedIdx s s.received.length (fun e => decide (e.1 = c ∧ e.2 = x)) = some (i, x) := by
  by_cases ho : openAsk s c z
  · exact .inl ⟨if_pos ho, if_pos ho⟩
  · rw [show shownTagged s ep c z = newestTagged s ep c z from if_neg ho,
      show shownAnswer s c z = newestReceived s c z from if_neg ho]
    exact newest_spec s ep c z

end Gabbro.Core.Lang.M0a
