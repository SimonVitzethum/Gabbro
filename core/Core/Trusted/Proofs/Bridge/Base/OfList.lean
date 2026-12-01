module

public import Core.Trusted.Bridge.ReadB
public import Core.Trusted.Proofs.Model.CheckSound2

/-
  Facts about the execution of an event list (`Execution.ofList`): happens-before points forward when
  every synchronisation does, and it only grows when an event is appended.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Axiomatic

/-- Every synchronisation of the execution of `L` goes from an earlier to a later event. -/
def SwForward (L : List Ev) (d : Nat → Nat) (m : Nat → List Nat) : Prop :=
  ∀ i j, Sw (Execution.ofList L d m) i j → i < j

/-- With forward synchronisation, happens-before goes from an earlier to a later event. -/
theorem hb_lt {L : List Ev} {d : Nat → Nat} {m : Nat → List Nat} (hf : SwForward L d m) {i j : Nat}
    (h : Hb (Execution.ofList L d m) i j) : i < j := by
  induction h with
  | po hpo => exact hpo.1
  | sw hsw => exact hf _ _ hsw
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- With forward synchronisation, no event happens before itself. -/
theorem hb_irrefl {L : List Ev} {d : Nat → Nat} {m : Nat → List Nat} (hf : SwForward L d m) (i : Nat) :
    ¬ Hb (Execution.ofList L d m) i i :=
  fun h => Nat.lt_irrefl i (hb_lt hf h)

theorem get_append_of_some {L : List Ev} {e a : Ev} {i : Nat} (h : L[i]? = some a) :
    (L ++ [e])[i]? = some a :=
  Gabbro.Core.Model.getElem?_append_of_some h

theorem lt_of_get_some {L : List Ev} {a : Ev} {i : Nat} (h : L[i]? = some a) : i < L.length := by
  apply Nat.lt_of_not_le
  intro hc
  rw [List.getElem?_eq_none hc] at h
  cases h

/-- Synchronisation only grows when an event is appended. -/
theorem sw_append {L : List Ev} {e : Ev} {d : Nat → Nat} {m : Nat → List Nat} {i j : Nat}
    (h : Sw (Execution.ofList L d m) i j) : Sw (Execution.ofList (L ++ [e]) d m) i j := by
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw⟩ | ⟨hlt, c, c', l, rank, hi, hj, hk⟩ |
      ⟨c, c', dd, ev, hi, hj, hc⟩ | ⟨c, c', hi, hj⟩ | ⟨c, c', mm, q, hi, hj, hq⟩
  · exact Or.inl ⟨h1, e1, a1, d1, h2, e2, a2, d2, get_append_of_some hi, get_append_of_some hj, hw⟩
  · refine Or.inr (Or.inl ⟨hlt, c, c', l, rank, get_append_of_some hi, get_append_of_some hj, ?_⟩)
    intro k hik hkj c'' r
    have hkl : k < L.length := Nat.lt_trans hkj (lt_of_get_some hj)
    rw [List.getElem?_append_left hkl]
    exact hk k hik hkj c'' r
  · exact Or.inr (Or.inr (Or.inl ⟨c, c', dd, ev, get_append_of_some hi, get_append_of_some hj, hc⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c', get_append_of_some hi, get_append_of_some hj⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, c', mm, q, get_append_of_some hi, get_append_of_some hj, hq⟩)))

/-- Happens-before only grows when an event is appended. -/
theorem hb_append {L : List Ev} {e : Ev} {d : Nat → Nat} {m : Nat → List Nat} {i j : Nat}
    (h : Hb (Execution.ofList L d m) i j) : Hb (Execution.ofList (L ++ [e]) d m) i j := by
  induction h with
  | po hpo =>
      obtain ⟨hlt, a, b, ha, hb, hc⟩ := hpo
      exact .po ⟨hlt, a, b, get_append_of_some ha, get_append_of_some hb, hc⟩
  | sw hsw => exact .sw (sw_append hsw)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Program order between two events of one context. -/
theorem hb_po {L : List Ev} {d : Nat → Nat} {m : Nat → List Nat} {i j : Nat} {a b : Ev}
    (hij : i < j) (ha : L[i]? = some a) (hb : L[j]? = some b) (hc : a.ctx = b.ctx) :
    Hb (Execution.ofList L d m) i j :=
  .po ⟨hij, a, b, ha, hb, hc⟩

end Gabbro.Core.Bridge
