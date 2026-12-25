module

public import Core.Trusted.Proofs.Solo.Events
public import Core.Trusted.Axiomatic.FlowB

/-
  The events a context still has before it (`Left`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {n : Nat} {evs rest : List (Nat × Ev)}

/-- The events of context `c` from `n` on are `evs`, in their order. -/
structure Left (x : Execution) (c : Ctx) (n : Nat) (evs : List (Nat × Ev)) : Prop where
  le : n ≤ x.size
  is : ∀ q ∈ evs, n ≤ q.1 ∧ x.event q.1 = some q.2 ∧ q.2.Of c
  sorted : evs.Pairwise fun p q => p.1 < q.1
  all : ∀ i e, n ≤ i → x.event i = some e → e.Of c → (i, e) ∈ evs

theorem Execution.EventsOf.left (hw : x.WellFormed) (h : x.EventsOf c evs) : Left x c 0 evs :=
  ⟨Nat.zero_le _, fun q hq => ⟨Nat.zero_le _, h.2.1 q hq⟩, h.sorted hw, fun i e _ he hc => h.1 i e he hc⟩

/-- The context does nothing before the next event of the list. -/
theorem Left.next (hw : x.WellFormed) (h : Left x c n evs) : n ≤ nextIndex x evs ∧ Left x c (nextIndex x evs) evs ∧
    ∀ k e, n ≤ k → k < nextIndex x evs → x.event k = some e → ¬ e.Of c := by
  have hm : n ≤ nextIndex x evs ∧ nextIndex x evs ≤ x.size ∧ ∀ p ∈ evs, nextIndex x evs ≤ p.1 := by
    cases evs with
    | nil => exact ⟨h.le, Nat.le_refl _, fun p hp => by cases hp⟩
    | cons p evs =>
      obtain ⟨h2, h3, -⟩ := h.is p List.mem_cons_self
      refine ⟨h2, Nat.le_of_lt (hw.lt_size h3), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp h.sorted).1 q hq)
  exact ⟨hm.1, ⟨hm.2.1, fun q hq => ⟨hm.2.2 q hq, (h.is q hq).2⟩, h.sorted,
    fun i e hi => h.all i e (Nat.le_trans hm.1 hi)⟩,
    fun k e hk hk' he hc => absurd (hm.2.2 _ (h.all k e hk he hc)) (Nat.not_le.mpr hk')⟩

/-- What is left after some events and one more. -/
theorem Left.drop (hw : x.WellFormed) {l : List (Nat × Ev)} {k : Nat} {e : Ev} (h : Left x c n (l ++ (k, e) :: rest)) :
    n ≤ k ∧ x.event k = some e ∧ Left x c (k + 1) rest := by
  obtain ⟨h1, h2, -⟩ := h.is (k, e) (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨-, h3, h4⟩ := List.pairwise_append.mp h.sorted
  obtain ⟨h5, h6⟩ := List.pairwise_cons.mp h3
  refine ⟨h1, h2, hw.lt_size h2, fun q hq => ⟨h5 q hq, (h.is q (List.mem_append_right _
    (List.mem_cons_of_mem _ hq))).2⟩, h6, fun i e' hi he hc => ?_⟩
  rcases List.mem_append.mp (h.all i e' (Nat.le_trans h1 (Nat.le_of_succ_le hi)) he hc) with h7 | h7
  · exact absurd (h4 _ h7 _ List.mem_cons_self) (Nat.not_lt.mpr (Nat.le_of_succ_le hi))
  · rcases List.mem_cons.mp h7 with h8 | h8
    · cases h8; exact absurd hi (Nat.not_succ_le_self _)
    · exact h8

end Gabbro.Core.Axiomatic
