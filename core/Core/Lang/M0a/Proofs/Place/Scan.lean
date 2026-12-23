module

public import Core.Lang.M0a.Instr
public import Core.Lang.M0a.Proofs.Text.Core

/-
  Which line closes a block, and which line opened it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The forms of the lines of a tree. -/
def KCode.forms (k : KCode) : List LineForm := k.lines.map KLine.form

theorem forms_set (r : Nat) (e : KExpr) (k : KCode) :
    (KCode.set r e k).forms = .assign (.name (regName r)) e.expr :: k.forms := rfl
theorem forms_atom (a : Atom) (k : KCode) : (KCode.atom a k).forms = .atom a.stmt :: k.forms := rfl
theorem forms_cond (r : Nat) (t k : KCode) :
    (KCode.cond r t k).forms = .ifL (.name (regName r)) :: (t.forms ++ .endL :: k.forms) := by
  simp only [KCode.forms, KCode.lines, List.map_cons, List.map_append, List.cons_append, KLine.form]
theorem forms_alt (r : Nat) (t e k : KCode) : (KCode.alt r t e k).forms =
    .ifL (.name (regName r)) :: (t.forms ++ .elseL :: (e.forms ++ .endL :: k.forms)) := by
  simp only [KCode.forms, KCode.lines, List.map_cons, List.map_append, List.cons_append, KLine.form]
theorem forms_loop (r : Nat) (b k : KCode) :
    (KCode.loop r b k).forms = .whileL (.name (regName r)) :: (b.forms ++ .endL :: k.forms) := by
  simp only [KCode.forms, KCode.lines, List.map_cons, List.map_append, List.cons_append, KLine.form]

theorem length_forms (k : KCode) : k.forms.length = k.len := by
  induction k with
  | done => rfl
  | set r e k ih => rw [forms_set, List.length_cons, ih, KCode.len]
  | atom a k ih => rw [forms_atom, List.length_cons, ih, KCode.len]
  | cond r t k iht ihk =>
    rw [forms_cond, List.length_cons, List.length_append, List.length_cons, iht, ihk, KCode.len]
    omega
  | alt r t e k iht ihe ihk =>
    rw [forms_alt, List.length_cons, List.length_append, List.length_cons, List.length_append, List.length_cons, iht,
      ihe, ihk, KCode.len]
    omega
  | loop r t k iht ihk =>
    rw [forms_loop, List.length_cons, List.length_append, List.length_cons, iht, ihk, KCode.len]
    omega

/-- A tree is balanced: the search for a closing line passes over it. -/
theorem closeScan_forms (k : KCode) : ∀ (r : List LineForm) (j d : Nat),
    closeScan (k.forms ++ r) j d = closeScan r (j + k.len) d := by
  induction k with
  | done => exact fun _ _ _ => rfl
  | set x e k ih =>
    intro r j d
    rw [forms_set, List.cons_append]
    exact (ih r (j + 1) d).trans (by rw [KCode.len, Nat.add_assoc, Nat.add_comm 1])
  | atom a k ih =>
    intro r j d
    rw [forms_atom, List.cons_append]
    exact (ih r (j + 1) d).trans (by rw [KCode.len, Nat.add_assoc, Nat.add_comm 1])
  | cond x t k iht ihk =>
    intro r j d
    rw [forms_cond, List.cons_append, List.append_assoc, List.cons_append]
    refine (iht _ (j + 1) (d + 1)).trans ((ihk r (j + 1 + t.len + 1) d).trans ?_)
    rw [KCode.len]
    exact congrArg (closeScan r · d) (by omega)
  | alt x t e k iht ihe ihk =>
    intro r j d
    rw [forms_alt, List.cons_append, List.append_assoc, List.cons_append, List.append_assoc, List.cons_append]
    refine (iht _ (j + 1) (d + 1)).trans ((ihe _ (j + 1 + t.len + 1) (d + 1)).trans
      ((ihk r (j + 1 + t.len + 1 + e.len + 1) d).trans ?_))
    rw [KCode.len]
    exact congrArg (closeScan r · d) (by omega)
  | loop x t k iht ihk =>
    intro r j d
    rw [forms_loop, List.cons_append, List.append_assoc, List.cons_append]
    refine (iht _ (j + 1) (d + 1)).trans ((ihk r (j + 1 + t.len + 1) d).trans ?_)
    rw [KCode.len]
    exact congrArg (closeScan r · d) (by omega)

/-- The line at `pre.length`. -/
theorem getElem?_mid {α : Type} (pre : List α) (x : α) (post : List α) : (pre ++ x :: post)[pre.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

/-- The block opened at `pre.length` around the tree `t` is closed by the line after `t`. -/
theorem closeOf_forms {pre : List LineForm} {o c : LineForm} {t : KCode} {post : List LineForm}
    (hc : c = .endL ∨ c = .elseL) :
    closeOf (pre ++ o :: (t.forms ++ c :: post)) pre.length = some (pre.length + 1 + t.len) := by
  rw [closeOf, List.drop_append, List.drop_eq_nil_of_le (Nat.le_succ _), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_succ_cons, List.drop_zero, closeScan_forms]
  rcases hc with rfl | rfl <;> rfl

/-- Line `i` opens a block that is closed before line `m`, its `else` branch included. -/
def ClosedBefore (fs : List LineForm) (m i : Nat) : Prop :=
  ∀ f, fs[i]? = some f → (∃ r, f = .ifL r ∨ f = .whileL r) →
    ∃ j, closeOf fs i = some j ∧ j < m ∧ (isElseAt fs j = true → ∃ k, closeOf fs j = some k ∧ k < m)

theorem ClosedBefore.mono {fs : List LineForm} {m n i : Nat} (h : ClosedBefore fs m i) (hn : m ≤ n) :
    ClosedBefore fs n i := by
  intro f hf ho
  obtain ⟨j, h1, h2, h3⟩ := h f hf ho
  refine ⟨j, h1, by omega, fun he => ?_⟩
  obtain ⟨k, h4, h5⟩ := h3 he
  exact ⟨k, h4, by omega⟩

/-- A line that opens no block. -/
theorem ClosedBefore.other {pre : List LineForm} {x : LineForm} {post : List LineForm} {m : Nat}
    (hx : ∀ r, x ≠ .ifL r ∧ x ≠ .whileL r) : ClosedBefore (pre ++ x :: post) m pre.length := by
  intro f hf ho
  rw [getElem?_mid] at hf
  obtain ⟨r, h⟩ := ho
  cases hf
  rcases h with h | h
  · exact absurd h (hx r).1
  · exact absurd h (hx r).2

theorem isElseAt_mid {pre post : List LineForm} : isElseAt (pre ++ .endL :: post) pre.length = false := by
  rw [isElseAt, getElem?_mid]

/-- Every block a tree opens is closed inside it. -/
theorem closedBefore_forms (k : KCode) : ∀ (fs pre post : List LineForm), fs = pre ++ (k.forms ++ post) →
    ∀ i, pre.length ≤ i → i < pre.length + k.len → ClosedBefore fs (pre.length + k.len) i := by
  have step : ∀ (x : LineForm) (k : KCode) (n : Nat), (∀ (fs pre post : List LineForm),
      fs = pre ++ (k.forms ++ post) → ∀ i, pre.length ≤ i → i < pre.length + k.len →
      ClosedBefore fs (pre.length + k.len) i) → ∀ (fs pre post : List LineForm),
      fs = pre ++ (x :: (k.forms ++ post)) → pre.length + 1 + k.len ≤ n →
      ∀ i, pre.length < i → i < pre.length + 1 + k.len → ClosedBefore fs n i := by
    intro x k n ih fs pre post hfs hn i h1 h2
    have := ih fs (pre ++ [x]) post (by rw [hfs, List.append_assoc]; rfl) i
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at this
    exact (this h1 h2).mono hn
  induction k with
  | done => intro fs pre post _ i h1 h2; rw [KCode.len] at h2; omega
  | set x e k ih =>
    intro fs pre post hfs i h1 h2
    rw [forms_set, List.cons_append] at hfs
    rw [KCode.len] at h2 ⊢
    by_cases hi : i = pre.length
    · subst hi hfs
      exact .other fun r => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
    · exact step _ k _ ih fs pre post hfs (by omega) i (by omega) (by omega)
  | atom a k ih =>
    intro fs pre post hfs i h1 h2
    rw [forms_atom, List.cons_append] at hfs
    rw [KCode.len] at h2 ⊢
    by_cases hi : i = pre.length
    · subst hi hfs
      exact .other fun r => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
    · exact step _ k _ ih fs pre post hfs (by omega) i (by omega) (by omega)
  | cond x t k iht ihk | loop x t k iht ihk =>
    intro fs pre post hfs i h1 h2
    first
      | rw [forms_cond, List.cons_append, List.append_assoc, List.cons_append] at hfs
      | rw [forms_loop, List.cons_append, List.append_assoc, List.cons_append] at hfs
    obtain ⟨o, hfs⟩ : ∃ o, fs = pre ++ o :: (t.forms ++ .endL :: (k.forms ++ post)) := ⟨_, hfs⟩
    rw [KCode.len] at h2 ⊢
    by_cases hi : i = pre.length
    · subst hi
      intro f _ _
      refine ⟨pre.length + 1 + t.len, by rw [hfs]; exact closeOf_forms (.inl rfl), by omega, fun he => ?_⟩
      have h := isElseAt_mid (pre := pre ++ (o :: t.forms)) (post := k.forms ++ post)
      rw [List.append_assoc, List.cons_append, ← hfs, List.length_append, List.length_cons, length_forms] at h
      rw [show pre.length + 1 + t.len = pre.length + (t.len + 1) by omega, h] at he
      exact Bool.noConfusion he
    · by_cases hi' : i < pre.length + 1 + t.len
      · exact step _ t _ iht fs pre _ hfs (by omega) i (by omega) hi'
      · by_cases hi'' : i = pre.length + 1 + t.len
        · subst hi''
          have h := ClosedBefore.other (pre := pre ++ (o :: t.forms)) (x := .endL) (post := k.forms ++ post)
            (m := pre.length + (t.len + k.len + 2)) fun r => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
          rw [List.append_assoc, List.cons_append, ← hfs, List.length_append, List.length_cons, length_forms] at h
          rwa [show pre.length + 1 + t.len = pre.length + (t.len + 1) by omega]
        · refine step .endL k _ ihk fs (pre ++ (o :: t.forms)) post (by rw [hfs, List.append_assoc]; rfl) ?_ i ?_ ?_ <;>
          rw [List.length_append, List.length_cons, length_forms] <;> omega
  | alt x t e k iht ihe ihk =>
    intro fs pre post hfs i h1 h2
    rw [forms_alt, List.cons_append, List.append_assoc, List.cons_append, List.append_assoc, List.cons_append] at hfs
    rw [KCode.len] at h2 ⊢
    have hfs' : fs = (pre ++ .ifL (.name (regName x)) :: t.forms) ++
        .elseL :: (e.forms ++ .endL :: (k.forms ++ post)) := by rw [hfs, List.append_assoc]; rfl
    have hl : (pre ++ LineForm.ifL (.name (regName x)) :: t.forms).length = pre.length + 1 + t.len := by
      rw [List.length_append, List.length_cons, length_forms]; omega
    have hfs'' : fs = ((pre ++ .ifL (.name (regName x)) :: t.forms) ++ .elseL :: e.forms) ++
        .endL :: (k.forms ++ post) := by simp only [hfs', List.append_assoc, List.cons_append]
    have hl' : ((pre ++ LineForm.ifL (.name (regName x)) :: t.forms) ++ LineForm.elseL :: e.forms).length =
        pre.length + 1 + t.len + 1 + e.len := by
      rw [List.length_append, hl, List.length_cons, length_forms]; omega
    by_cases hi : i = pre.length
    · subst hi
      intro f _ _
      refine ⟨pre.length + 1 + t.len, by rw [hfs]; exact closeOf_forms (.inr rfl), by omega, fun _ => ?_⟩
      have h := closeOf_forms (pre := pre ++ .ifL (.name (regName x)) :: t.forms) (o := .elseL) (t := e)
        (post := k.forms ++ post) (.inl rfl)
      rw [← hfs', hl] at h
      exact ⟨_, h, by omega⟩
    · by_cases hi' : i < pre.length + 1 + t.len
      · exact step _ t _ iht fs pre _ hfs (by omega) i (by omega) hi'
      · by_cases hi'' : i = pre.length + 1 + t.len
        · have h := ClosedBefore.other (pre := pre ++ .ifL (.name (regName x)) :: t.forms) (x := .elseL)
            (post := e.forms ++ .endL :: (k.forms ++ post)) (m := pre.length + (t.len + e.len + k.len + 3))
            fun r => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
          rwa [← hfs', hl, ← hi''] at h
        · by_cases hi3 : i < pre.length + 1 + t.len + 1 + e.len
          · refine step .elseL e _ ihe fs _ _ hfs' ?_ i ?_ ?_ <;> rw [hl] <;> omega
          · by_cases hi4 : i = pre.length + 1 + t.len + 1 + e.len
            · have h := ClosedBefore.other
                (pre := (pre ++ .ifL (.name (regName x)) :: t.forms) ++ .elseL :: e.forms) (x := .endL)
                (post := k.forms ++ post) (m := pre.length + (t.len + e.len + k.len + 3))
                fun r => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
              rwa [← hfs'', hl', ← hi4] at h
            · refine step .endL k _ ihk fs _ post hfs'' ?_ i ?_ ?_ <;> rw [hl'] <;> omega

end Gabbro.Core.Lang.M0a
