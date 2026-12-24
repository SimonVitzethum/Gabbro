module

public import Core.Lang.M0a.Meaning

/-
  What a block leaves of the variables before it: a word it does not assign is the same, an array has its length or is
  gone, and an answer still waits or is taken.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The value `b` after `a`; a word may be another one only where `p`. -/
def Val.Kept (p : Prop) : Val → Val → Prop
  | .word a, .word b => p ∨ a = b
  | .arr a, .arr b => a.length = b.length
  | .ans a, .ans b => a = b
  | .ctx a, .ctx b | .cell a, .cell b => a = b
  | .arr _, .gone | .ans _, .gone | .ctx _, .gone | .gone, .gone => True
  | _, _ => False

theorem Val.Kept.refl (p : Prop) (a : Val) : Val.Kept p a a := by
  cases a with
  | word => exact .inr rfl
  | gone => trivial
  | _ => exact rfl

theorem Val.Kept.trans {p q : Prop} {a b c : Val} (h : Val.Kept p a b) (h' : Val.Kept q b c) : Val.Kept (p ∨ q) a c :=
    by
  cases a <;> cases b <;> first
    | exact h.elim
    | skip
  all_goals cases c <;> first
    | exact h'.elim
    | exact trivial
    | exact Eq.trans h h'
    | skip
  rcases h with h | h
  · exact .inl (.inl h)
  · rcases h' with h' | h'
    · exact .inl (.inr h')
    · exact .inr (h.trans h')

theorem Val.Kept.mono {p q : Prop} {a b : Val} (h : Val.Kept p a b) (hp : p → q) : Val.Kept q a b := by
  cases a <;> cases b <;> first
    | exact h
    | exact h.imp_left hp

/-- The variables `t` after `s`, with new words only for `xs`. -/
def Stays (xs : List Name) (s t : Vals) : Prop :=
  List.Forall₂ (fun a b : Name × Val => a.1 = b.1 ∧ Val.Kept (a.1 ∈ xs) a.2 b.2) s t

variable {xs ys zs : List Name} {s t u : Vals}

theorem Stays.refl (xs : List Name) : ∀ s, Stays xs s s
  | [] => .nil
  | v :: s => .cons ⟨rfl, .refl _ v.2⟩ (Stays.refl xs s)

theorem Stays.length (h : Stays xs s t) : t.length = s.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

theorem Stays.trans (h : Stays xs s t) (h' : Stays ys t u) (hx : xs ⊆ zs) (hy : ys ⊆ zs) : Stays zs s u := by
  induction h generalizing u with
  | nil => cases h'; exact .nil
  | cons h1 _ ih =>
    cases h' with
    | cons h2 h3 =>
      refine .cons ⟨h1.1.trans h2.1, (h1.2.trans h2.2).mono fun h => ?_⟩ (ih h3)
      rcases h with h | h
      · exact hx h
      · exact hy (h1.1 ▸ h)

theorem Stays.put {x : Name} {v : Val} : ∀ {s : Vals}, (∀ w, s.find x = some w → Val.Kept (x ∈ xs) w v) →
    Stays xs s (s.put x v)
  | [], _ => .nil
  | y :: s, h => by
    rw [Vals.put]
    rw [Vals.find, List.find?_cons] at h
    cases hb : y.1 == x with
    | true =>
      rw [hb] at h
      rw [if_pos rfl]
      refine .cons ⟨rfl, ?_⟩ (Stays.refl xs s)
      rw [beq_iff_eq.mp hb]
      exact h _ rfl
    | false =>
      rw [hb] at h
      rw [if_neg Bool.false_ne_true]
      exact .cons ⟨rfl, .refl _ _⟩ (Stays.put h)

theorem leave_self (s : Vals) : s.leave s.length = s := by rw [Vals.leave, Nat.sub_self, List.drop_zero]

/-- The variables behind a new one. -/
theorem Stays.tail {v : Name × Val} (h : Stays xs (v :: s) (t.leave (s.length + 1))) : Stays xs s (t.leave s.length) :=
    by
  have h1 := h.length
  rw [Vals.leave, List.length_drop, List.length_cons] at h1
  have h2 : t.length - s.length = t.length - (s.length + 1) + 1 := by omega
  rw [Vals.leave] at h
  rw [Vals.leave, h2, ← List.drop_drop]
  cases hd : t.drop (t.length - (s.length + 1)) with
  | nil => rw [hd] at h; cases h
  | cons a l =>
    rw [hd] at h
    cases h with
    | cons _ h => exact h

theorem find_word {x : Name} {w : Nat} (h : s.word x = some w) : s.find x = some (.word w) := by
  rw [Vals.word] at h
  split at h
  · rename_i hf
    cases h
    exact hf
  · cases h

theorem find_array {x : Name} {w : List Nat} (h : s.array x = some w) : s.find x = some (.arr w) := by
  rw [Vals.array] at h
  split at h
  · rename_i hf
    cases h
    exact hf
  · cases h

theorem find_quest {x : Name} {w : Nat} (h : s.quest x = some w) : s.find x = some (.ans w) := by
  rw [Vals.quest] at h
  split at h
  · rename_i hf
    cases h
    exact hf
  · cases h

theorem find_context {x : Name} {c : Nat} (h : s.context x = some c) : s.find x = some (.ctx c) := by
  rw [Vals.context] at h
  split at h
  · rename_i hf
    cases h
    exact hf
  · cases h

/-- The values after a block that comes to its end. -/
theorem run_stays {num : Numbers} {b : Body} {tr : List Exchange} {o : Outcome} (h : Run num s b tr o) :
    ∀ s', o = .fin s' → Stays b.assigned s (s'.leave s.length) := by
  have same : ∀ {xs ys : List Name} {s t : Vals}, xs ⊆ ys → Stays xs s t → Stays ys s t := fun h h' =>
    (Stays.refl [] _).trans h' (List.nil_subset _) h
  /- a change, then the rest -/
  have next : ∀ {xs ys zs : List Name} {s t s' : Vals}, Stays xs s t → Stays ys t (s'.leave t.length) → xs ⊆ zs →
      ys ⊆ zs → Stays zs s (s'.leave s.length) := fun h h' hx hy => by
    rw [h.length] at h'
    exact h.trans h' hx hy
  have word : ∀ {x : Name} {v w : Nat} {s : Vals}, s.word x = some v → Stays [x] s (s.put x (.word w)) := fun h =>
    .put fun y hy => by
      rw [find_word h] at hy
      cases hy
      exact .inl List.mem_cons_self
  have ans : ∀ {p : Name} {q : Nat} {s : Vals}, s.quest p = some q → Stays [] s (s.put p .gone) := fun h =>
    .put fun y hy => by
      rw [find_quest h] at hy
      cases hy
      trivial
  have ctx : ∀ {j : Name} {c : Nat} {s : Vals}, s.context j = some c → Stays [] s (s.put j .gone) := fun h =>
    .put fun y hy => by
      rw [find_context h] at hy
      cases hy
      trivial
  induction h with
  | done s => intro s' he; cases he; rw [leave_self]; exact .refl _ _
  | letNum _ _ ih | letLoad _ _ _ _ ih | ask _ _ ih => exact fun s' he => (ih s' he).tail
  | setNum hx _ _ ih | setLoad hx _ _ _ _ ih =>
    exact fun s' he => next (word hx) (ih s' he) (List.cons_subset.mpr ⟨List.mem_cons_self, List.nil_subset _⟩)
      (List.subset_cons_self _ _)
  | store ha _ _ _ _ ih =>
    refine fun s' he => next (xs := []) (.put fun y hy => ?_) (ih s' he) (List.nil_subset _) fun _ => id
    rw [find_array ha] at hy
    cases hy
    exact List.length_set.symm
  | free ha _ ih =>
    refine fun s' he => next (xs := []) (.put fun y hy => ?_) (ih s' he) (List.nil_subset _) fun _ => id
    rw [find_array ha] at hy
    cases hy
    trivial
  | send _ _ ih | assert _ _ ih => exact ih
  | granted _ _ ih => exact fun s' he => same (List.subset_append_right _ _) (ih s' he).tail
  | loopEnd _ _ _ ih => exact fun s' he => same (List.subset_append_right _ _) (ih s' he)
  | answered hq _ _ _ ih =>
    exact fun s' he => next (ans hq) (ih s' he).tail (List.nil_subset _) (List.subset_append_right _ _)
  | @ite s s' c b t k tr tr' o _ _ _ ih1 ih2 =>
    refine fun u he => next (ih1 s' rfl) (ih2 u he) ?_ (List.subset_append_right _ _)
    cases b with
    | true => exact List.subset_append_left _ _
    | false => exact List.nil_subset _
  | @alt s s' c b t e k tr tr' o _ _ _ ih1 ih2 =>
    refine fun u he => next (ih1 s' rfl) (ih2 u he) ?_ (List.subset_append_right _ _)
    cases b with
    | true => exact fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)
    | false => exact fun x hx => List.mem_append_left _ (List.mem_append_right _ hx)
  | @loopPass s s' c invs m b k x y tr tr' o _ _ _ _ _ _ _ _ ih1 ih2 =>
    exact fun u he => next (ih1 s' rfl) (ih2 u he) (List.subset_append_left _ _) fun _ => id
  | started _ ih => exact fun s' he => same (List.subset_append_right _ _) (ih s' he).tail
  | waited hq _ ih => exact fun s' he => next (ctx hq) (ih s' he) (List.nil_subset _) (List.subset_append_right _ _)
  | @locked s s' _ z x y es b e k w v c tr tr' o _ _ h2 _ ih1 ih2 =>
    intro u he
    have h1 := Stays.tail (Stays.tail (ih1 s' rfl))
    exact next h1 (ih2 u he) (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))
      (List.subset_append_right _ _)
  | startRefused _ ho _ | lockedStop _ _ ho _ | refused _ _ ho _ | late _ _ ho _ | iteStop _ _ ho _ | altStop _ _ ho _
  | loopStop _ _ _ _ ho _ =>
    intro s' he
    rw [he] at ho
    exact ho.elim
  | _ => intro s' he; cases he

end Gabbro.Core.Lang.M0a
