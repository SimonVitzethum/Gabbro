module

public import Core.Lang.M0a.Proofs.Place.Scan

/-
  The line that opened the block a `}` closes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- Line `i` opens the block that line `k` closes. -/
def opens (fs : List LineForm) (k i : Nat) : Bool := match fs[i]? with
    | some (.ifL _) => closeOf fs i == some k ||
        ((closeOf fs i).bind fun j => if isElseAt fs j then closeOf fs j else none) == some k
    | some (.whileL _) => closeOf fs i == some k
    | some .empty => false
    | some .bad => false
    | some (.atom _) => false
    | some (.assign _ _) => false
    | some .elseL => false
    | some .endL => false
    | none => false

theorem openerOf_eq (fs : List LineForm) (k : Nat) : openerOf fs k = (List.range k).reverse.find? (opens fs k) := rfl

theorem opens_closedBefore {fs : List LineForm} {k i : Nat} (h : ClosedBefore fs k i) : opens fs k i = false := by
  rw [← Bool.not_eq_true]
  intro ho
  unfold opens at ho
  split at ho
  · rename_i r hf
    obtain ⟨j, h1, h2, h3⟩ := h _ hf ⟨r, .inl rfl⟩
    rw [h1, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, Option.some.injEq, Option.bind_some] at ho
    rcases ho with ho | ho
    · omega
    · split at ho
      · rename_i he
        obtain ⟨k', h4, h5⟩ := h3 he
        rw [h4, Option.some.injEq] at ho
        omega
      · cases ho
  · rename_i r hf
    obtain ⟨j, h1, h2, _⟩ := h _ hf ⟨r, .inr rfl⟩
    rw [h1, beq_iff_eq, Option.some.injEq] at ho
    omega
  all_goals exact Bool.noConfusion ho

/-- The nearest line that opens the block. -/
theorem openerOf_of {fs : List LineForm} {k o : Nat} (hok : o < k) (ho : opens fs k o = true)
    (h : ∀ i, o < i → i < k → opens fs k i = false) : openerOf fs k = some o := by
  rw [openerOf_eq]
  have hr : ∀ n, o + n < k → (List.range (o + 1 + n)).reverse.find? (opens fs k) = some o := by
    intro n
    induction n with
    | zero => intro _; rw [Nat.add_zero, List.range_succ, List.reverse_append]; exact List.find?_cons_of_pos ho
    | succ n ih =>
      intro hn
      rw [show o + 1 + (n + 1) = (o + 1 + n) + 1 by omega, List.range_succ, List.reverse_append]
      refine (List.find?_cons_of_neg ?_).trans (ih (by omega))
      rw [h (o + 1 + n) (by omega) (by omega)]
      exact Bool.false_ne_true
  have := hr (k - (o + 1)) (by omega)
  rwa [show o + 1 + (k - (o + 1)) = k by omega] at this

/-- The `}` after a block without `else` belongs to the line before the block. -/
theorem openerOf_block {pre : List LineForm} {o : LineForm} {t : KCode} {post : List LineForm}
    (hoo : ∃ r, o = .ifL r ∨ o = .whileL r) :
    openerOf (pre ++ o :: (t.forms ++ .endL :: post)) (pre.length + 1 + t.len) = some pre.length := by
  have hc := closeOf_forms (pre := pre) (o := o) (t := t) (post := post) (.inl rfl)
  refine openerOf_of (by omega) ?_ fun i h1 h2 => opens_closedBefore ?_
  · unfold opens
    rw [getElem?_mid]
    obtain ⟨r, rfl | rfl⟩ := hoo
    · simp only [hc, beq_self_eq_true, Bool.true_or]
    · simp only [hc, beq_self_eq_true]
  · have h := closedBefore_forms t _ (pre ++ [o]) (.endL :: post) rfl i
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, List.append_assoc, List.cons_append,
      List.nil_append] at h
    exact h h1 h2

/-- The `}` after an `else` block belongs to the `if`. -/
theorem openerOf_else {pre : List LineForm} {r : Operand} {t e : KCode} {post : List LineForm} :
    openerOf (pre ++ .ifL r :: (t.forms ++ .elseL :: (e.forms ++ .endL :: post)))
      (pre.length + 1 + t.len + 1 + e.len) = some pre.length := by
  have hc := closeOf_forms (pre := pre) (o := .ifL r) (t := t) (post := e.forms ++ .endL :: post) (.inr rfl)
  have hs : pre ++ .ifL r :: (t.forms ++ .elseL :: (e.forms ++ .endL :: post)) =
      (pre ++ .ifL r :: t.forms) ++ .elseL :: (e.forms ++ .endL :: post) := by
    simp only [List.append_assoc, List.cons_append]
  have hl : (pre ++ LineForm.ifL r :: t.forms).length = pre.length + 1 + t.len := by
    rw [List.length_append, List.length_cons, length_forms]; omega
  have hc' := closeOf_forms (pre := pre ++ .ifL r :: t.forms) (o := .elseL) (t := e) (post := post) (.inl rfl)
  have he := getElem?_mid (pre ++ .ifL r :: t.forms) .elseL (e.forms ++ .endL :: post)
  rw [← hs, hl] at hc' he
  have hee : isElseAt (pre ++ .ifL r :: (t.forms ++ .elseL :: (e.forms ++ .endL :: post)))
      (pre.length + 1 + t.len) = true := by rw [isElseAt, he]
  refine openerOf_of (by omega) ?_ fun i h1 h2 => opens_closedBefore ?_
  · unfold opens
    rw [getElem?_mid]
    simp only [hc, Option.bind_some, hee, ↓reduceIte, hc', beq_self_eq_true, Bool.or_true]
  · by_cases hi : i < pre.length + 1 + t.len
    · have h := closedBefore_forms t _ (pre ++ [.ifL r]) (.elseL :: (e.forms ++ .endL :: post)) rfl i
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, List.append_assoc,
        List.cons_append, List.nil_append] at h
      exact (h h1 hi).mono (by omega)
    · by_cases hi' : i = pre.length + 1 + t.len
      · have h := ClosedBefore.other (pre := pre ++ .ifL r :: t.forms) (x := .elseL) (post := e.forms ++ .endL :: post)
          (m := pre.length + 1 + t.len + 1 + e.len) fun r => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
        rw [← hs, hl] at h
        rw [hi']
        exact h
      · have h := closedBefore_forms e _ ((pre ++ .ifL r :: t.forms) ++ [.elseL]) (.endL :: post) rfl i
        rw [List.length_append, hl, List.append_assoc, List.append_assoc] at h
        exact h (by simp only [List.length_cons, List.length_nil]; omega) (by exact h2)

end Gabbro.Core.Lang.M0a
