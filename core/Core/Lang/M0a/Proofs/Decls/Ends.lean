module

public import Core.Lang.M0a.Lower
public import Core.Lang.M0a.Meaning

/-
  The lines with which a context ends, form by form, and the exchanges they do.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Numbers} {n l : Nat} {Q : KCode → Prop}

/-- The context has, makes, gets and hands over no place of a lock. -/
structure Numbers.Bare (num : Numbers) : Prop where
  gifts : ∀ c, num.gifts c = []
  drops : num.drops = []
  backs : num.backs = []
  locks : num.locks = []

theorem Numbers.Bare.close (h : num.Bare) (n : Nat) : num.close n = .atom .stop .done := by
  rw [Numbers.close, h.drops, h.backs]
  rfl

theorem Numbers.Bare.past (h : num.Bare) (n : Nat) : num.past n = n := by
  rw [Numbers.past, h.backs]

/-- What holds of a `stop`, and stays under each line of the end, holds of the lines of the end. -/
theorem close_ind (stop : Q (.atom .stop .done)) (set : num.backs ≠ [] → ∀ k, Q k → Q (.set n (.lit 0) k))
    (drop : ∀ l ∈ num.drops, ∀ k, Q k → Q (.atom (.more (.lock l l) rfl) (.atom (.free l)
      (.atom (.more (.unlock l) rfl) k))))
    (give : ∀ l ∈ num.backs, ∀ k, Q k → Q (.atom (.more (.grant l n) rfl) k)) : Q (num.close n) := by
  have gives : ∀ ls : List Nat, ls ⊆ num.backs → Q (giveAll n ls (.atom .stop .done)) := by
    intro ls
    induction ls with
    | nil => exact fun _ => stop
    | cons l ls ih => exact fun h => give l (h List.mem_cons_self) _ (ih fun x hx => h (List.mem_cons_of_mem _ hx))
  have drops : ∀ (ls : List Nat) (k : KCode), ls ⊆ num.drops → Q k → Q (dropAll ls k) := by
    intro ls k
    induction ls with
    | nil => exact fun _ h => h
    | cons l ls ih =>
      exact fun h hk => drop l (h List.mem_cons_self) _ (ih (fun x hx => h (List.mem_cons_of_mem _ hx)) hk)
  refine drops _ _ (List.Subset.refl _) ?_
  split
  · exact stop
  · rename_i l ls he
    exact set (by rw [he]; exact nofun) _ (gives _ (by rw [he]))

theorem past_le (num : Numbers) (n : Nat) : n ≤ num.past n := by
  rw [Numbers.past]
  split
  · exact Nat.le_refl n
  · exact Nat.le_succ n

theorem past_lt (h : num.backs ≠ []) (n : Nat) : n < num.past n := by
  rw [Numbers.past]
  split
  · exact absurd (by assumption) h
  · exact Nat.lt_succ_self n

/-- An exchange of the end of a context, or of the making of the places of locks. -/
def Exchange.OfEnd : Exchange → Prop
  | .lock .. | .unlock .. | .room .. | .back _ => True
  | _ => False

theorem closing_end {w : Nat → Nat} {t : List Exchange} (h : t <+: num.closing w) : ∀ x ∈ t, x.OfEnd := by
  intro x hx
  rcases List.mem_append.mp (h.subset hx) with hx | hx
  · obtain ⟨l, _, hx⟩ := List.mem_flatMap.mp hx
    rcases List.mem_cons.mp hx with rfl | hx
    · trivial
    · rw [List.mem_singleton.mp hx]
      trivial
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
    trivial

/-- The places of the locks are made with exchanges like those of an end. -/
theorem Placing.ofEnd {ls : List (Nat × Nat)} {d : List Nat} {tr : List Exchange} {o : Outcome} (h :
    Placing ls d tr o) :
    ∀ x ∈ tr, x.OfEnd := by
  have three : ∀ {a b c : Exchange} {t : List Exchange}, a.OfEnd → b.OfEnd → c.OfEnd → (∀ x ∈ t, x.OfEnd) →
      ∀ x ∈ [a, b, c] ++ t, x.OfEnd := fun h1 h2 h3 ht x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h2
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h3
    · exact ht x hx
  induction h with
  | over => exact fun _ h => by cases h
  | placed _ ih => exact three (a := .lock _ _) (b := .room _ _) (c := .unlock _ _) trivial trivial trivial ih
  | refused =>
    exact three (a := .lock _ _) (b := .room _ _) (c := .unlock _ _)
      trivial trivial trivial (closing_end (List.prefix_refl _))
  | cut _ h =>
    rcases h with h | h
    · exact fun x hx => three (a := .lock _ _) (b := .room _ _) (c := .unlock _ _) (t := [])
        trivial trivial trivial (fun _ h => by cases h) x
        (by rw [List.append_nil]; exact h.subset hx)
    · exact fun x hx => three (a := .lock _ _) (b := .room _ _) (c := .unlock _ _)
        trivial trivial trivial (closing_end (List.prefix_refl _)) x (h.subset hx)

/-- What holds of nothing, and with an exchange of an end before it, holds of such exchanges. -/
theorem ends_ind {P : List Exchange → Prop} (h0 : P []) (h : ∀ x t, x.OfEnd → P t → P (x :: t)) :
    ∀ {t : List Exchange}, (∀ x ∈ t, x.OfEnd) → P t
  | [], _ => h0
  | x :: _, ht => h x _ (ht x List.mem_cons_self) (ends_ind h0 h fun y hy => ht y (List.mem_cons_of_mem _ hy))

end Gabbro.Core.Lang.M0a
