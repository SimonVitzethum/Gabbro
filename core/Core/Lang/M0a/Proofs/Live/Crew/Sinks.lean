module

public import Mathlib.Order.WellFounded

/-
  Several processes that each do only finitely many steps, however the others interleave with them, do only finitely
  many steps together; and between them only finitely many steps that make a number smaller.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

section

variable {ι σ : Type} {A : ι → σ → σ → Prop} {cs : List ι} {x y z : σ}

/-- What the processes `cs` may still do in `y` they may do in `x`. -/
def NoMore (A : ι → σ → σ → Prop) (cs : List ι) (y x : σ) : Prop := ∀ d ∈ cs, ∀ z, A d z y → A d z x

theorem NoMore.trans (h : NoMore A cs z y) (h' : NoMore A cs y x) : NoMore A cs z x :=
  fun d hd w hw => h' d hd w (h d hd w hw)

/-- One of the processes does a step from `x` to `y`, and no other one may do more than before. -/
def OneMoved (A : ι → σ → σ → Prop) (cs : List ι) (y x : σ) : Prop :=
  ∃ c ∈ cs, A c y x ∧ ∀ d ∈ cs, d ≠ c → ∀ z, A d z y → A d z x

/-- One of the processes does a step, or the number `T` becomes smaller; and none may do more than before. -/
def Sinks (A : ι → σ → σ → Prop) (cs : List ι) (T : σ → Nat) (y x : σ) : Prop :=
  NoMore A cs y x ∧ ((∃ c ∈ cs, A c y x) ∨ T y < T x)

theorem acc_less {r : σ → σ → Prop} (h : Acc r x) (h' : ∀ z, r z y → r z x) : Acc r y :=
  .intro _ fun z hz => h.inv (h' z hz)

theorem acc_moved : ∀ (cs : List ι) {x : σ}, (∀ c ∈ cs, Acc (A c) x) → Acc (OneMoved A cs) x
  | [], _, _ => .intro _ fun _ ⟨_, hc, _⟩ => by cases hc
  | c :: cs, x, h => by
    classical
    suffices hs : ∀ x, Acc (A c) x → (∀ d ∈ cs, Acc (A d) x) → Acc (OneMoved A (c :: cs)) x from
      hs x (h c List.mem_cons_self) fun d hd => h d (List.mem_cons_of_mem _ hd)
    intro x hc
    induction hc with
    | intro x hx ih =>
      intro hd
      have inner : ∀ y, Acc (OneMoved A cs) y → (∀ z, A c z y → A c z x) → (∀ d ∈ cs, Acc (A d) y) →
          Acc (OneMoved A (c :: cs)) y := by
        intro y hy
        induction hy with
        | intro y _ ih2 =>
          intro h1 h2
          refine .intro _ fun z ⟨e, he, h3, h4⟩ => ?_
          by_cases hec : e = c
          · subst hec
            refine ih z (h1 z h3) fun d hd => ?_
            by_cases hde : d = e
            · subst hde
              exact (h2 d hd).inv h3
            · exact acc_less (h2 d hd) (h4 d (List.mem_cons_of_mem _ hd) hde)
          · have hin : e ∈ cs := (List.mem_cons.mp he).resolve_left hec
            refine ih2 z ⟨e, hin, h3, fun d hd => h4 d (List.mem_cons_of_mem _ hd)⟩
              (fun w hw => h1 w (h4 c List.mem_cons_self (fun h => hec h.symm) w hw)) fun d hd => ?_
            by_cases hde : d = e
            · subst hde
              exact (h2 d hd).inv h3
            · exact acc_less (h2 d hd) (h4 d (List.mem_cons_of_mem _ hd) hde)
      exact inner x (acc_moved cs hd) (fun _ h => h) hd

/-- Where each process does only finitely many steps, all together do, with those that make the number smaller. -/
theorem acc_sinks (T : σ → Nat) (h : ∀ c ∈ cs, Acc (A c) x) : Acc (Sinks A cs T) x := by
  suffices hs : ∀ x, Acc (OneMoved A cs) x → ∀ n y, T y = n → NoMore A cs y x → Acc (Sinks A cs T) y from
    hs x (acc_moved cs h) _ x rfl fun _ _ _ h => h
  intro x hx
  induction hx with
  | intro x _ ih =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n low =>
      intro y hn hy
      refine .intro _ fun z ⟨h1, h2⟩ => ?_
      rcases h2 with ⟨c, hc, h2⟩ | h2
      · exact ih z ⟨c, hc, hy c hc z h2, fun d hd _ w hw => hy d hd w (h1 d hd w hw)⟩ _ z rfl fun _ _ _ h => h
      · exact low _ (hn ▸ h2) z rfl (h1.trans hy)

end

/-- Finitely many bounds have one above them all. -/
theorem bound_all {α : Type} {P : α → Nat → Prop} : ∀ (l : List α), (∀ a ∈ l, ∃ n, ∀ m, n ≤ m → P a m) →
    ∃ n, ∀ a ∈ l, ∀ m, n ≤ m → P a m
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | a :: l, h => by
    obtain ⟨n, h1⟩ := h a List.mem_cons_self
    obtain ⟨k, h2⟩ := bound_all l fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max n k, fun b hb m hm => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1 m (Nat.le_trans (Nat.le_max_left _ _) hm)
    · exact h2 b hb m (Nat.le_trans (Nat.le_max_right _ _) hm)

/-- Where a number has a property there is a least one. -/
theorem least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, h⟩ := h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : ∃ m, m < n ∧ P m
    · obtain ⟨m, h1, h2⟩ := h1
      exact ih m h1 h2
    · exact ⟨n, h, fun m h2 h3 => h1 ⟨m, h2, h3⟩⟩

/-- Where a property holds of fewer elements of a list, there are fewer with it. -/
theorem count_less {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) →
    (∃ a ∈ l, q a = true ∧ p a = false) → l.countP p < l.countP q
  | [], _, ⟨_, h, _⟩ => by cases h
  | a :: l, h, ⟨b, hb, h1, h2⟩ => by
    have hle : l.countP p ≤ l.countP q := List.countP_mono_left fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [h1, h2, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
      omega
    · have := count_less (l := l) (fun c hc => h c (List.mem_cons_of_mem _ hc)) ⟨b, hb, h1, h2⟩
      cases hp : p a with
      | true =>
        rw [h a List.mem_cons_self hp, ite_eq_left rfl]
        omega
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        omega

end Gabbro.Core.Lang.M0a
