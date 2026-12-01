module

public import Core.Trusted.Proofs.Bridge.Memory.Crypto3

/-
  Domains in index form. `DA P dom0 c i d` says that the domain of context `c` before index `i` is `d`:
  its last domain switch before `i` names `d`, or it never switched and `d` is the start domain. The
  domains of `Ref` correspond to it.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

/-- The domain of context `c` before index `i` is `d`, in index form. -/
def DA (P : List Ev) (dom0 c i d : Nat) : Prop :=
  (∃ s, s < i ∧ P[s]? = some (Ev.switchDomain c d) ∧
    ∀ t, s < t → t < i → ∀ d', P[t]? ≠ some (Ev.switchDomain c d')) ∨
  ((∀ s, s < i → ∀ d', P[s]? ≠ some (Ev.switchDomain c d')) ∧ dom0 = d)

theorem da_unique {P : List Ev} {dom0 c i d1 d2 : Nat} (h1 : DA P dom0 c i d1) (h2 : DA P dom0 c i d2) :
    d1 = d2 := by
  rcases h1 with ⟨s1, hs1, he1, hn1⟩ | ⟨hn1, hd1⟩ <;> rcases h2 with ⟨s2, hs2, he2, hn2⟩ | ⟨hn2, hd2⟩
  · rcases Nat.lt_trichotomy s1 s2 with hlt | rfl | hgt
    · exact absurd he2 (hn1 s2 hlt hs2 d2)
    · have h := Option.some.inj (he1.symm.trans he2)
      injection h
    · exact absurd he1 (hn2 s1 hgt hs1 d1)
  · exact absurd he1 (hn2 s1 hs1 d1)
  · exact absurd he2 (hn1 s2 hs2 d2)
  · exact hd1.symm.trans hd2

/-- The domain before an old index does not see appended events. -/
theorem da_append {P : List Ev} {e : Ev} {dom0 c i d : Nat} (hi : i ≤ P.length) :
    DA (P ++ [e]) dom0 c i d ↔ DA P dom0 c i d := by
  constructor
  · rintro (⟨s, hs, he, hn⟩ | ⟨hn, hd⟩)
    · refine Or.inl ⟨s, hs, ?_, fun t hst hti d' => ?_⟩
      · rw [← get_append_lt (e := e) (Nat.lt_of_lt_of_le hs hi)]
        exact he
      · have h := hn t hst hti d'
        rw [get_append_lt (Nat.lt_of_lt_of_le hti hi)] at h
        exact h
    · refine Or.inr ⟨fun s hs d' => ?_, hd⟩
      have h := hn s hs d'
      rw [get_append_lt (Nat.lt_of_lt_of_le hs hi)] at h
      exact h
  · rintro (⟨s, hs, he, hn⟩ | ⟨hn, hd⟩)
    · refine Or.inl ⟨s, hs, ?_, fun t hst hti d' => ?_⟩
      · rw [get_append_lt (Nat.lt_of_lt_of_le hs hi)]
        exact he
      · rw [get_append_lt (Nat.lt_of_lt_of_le hti hi)]
        exact hn t hst hti d'
    · refine Or.inr ⟨fun s hs d' => ?_, hd⟩
      rw [get_append_lt (Nat.lt_of_lt_of_le hs hi)]
      exact hn s hs d'

/-- The domain before the new end, from the domain before the old end and an appended event that is no
    switch of `c`. -/
theorem da_extend {P : List Ev} {e : Ev} {dom0 c d : Nat} (h : DA P dom0 c P.length d)
    (he : ∀ d', e ≠ Ev.switchDomain c d') : DA (P ++ [e]) dom0 c (P ++ [e]).length d := by
  have hlast : (P ++ [e])[P.length]? = some e := get_append_len
  rw [len_append_one]
  rcases h with ⟨s, hs, hev, hn⟩ | ⟨hn, hd⟩
  · refine Or.inl ⟨s, Nat.lt_succ_of_lt hs, by rw [get_append_lt hs]; exact hev, fun t hst hti d' => ?_⟩
    rcases lt_succ_cases hti with htl | rfl
    · rw [get_append_lt htl]
      exact hn t hst htl d'
    · rw [hlast]
      intro h'
      exact he d' (Option.some.inj h')
  · refine Or.inr ⟨fun s hs d' => ?_, hd⟩
    rcases lt_succ_cases hs with hsl | rfl
    · rw [get_append_lt hsl]
      exact hn s hsl d'
    · rw [hlast]
      intro h'
      exact he d' (Option.some.inj h')

/-- The domain after a switch is its target. -/
theorem da_switch {P : List Ev} {dom0 c d : Nat} :
    DA (P ++ [Ev.switchDomain c d]) dom0 c (P ++ [Ev.switchDomain c d]).length d := by
  rw [len_append_one]
  exact Or.inl ⟨P.length, Nat.lt_succ_self _, get_append_len, fun t hst hti => absurd hti (by omega)⟩

end Gabbro.Core.Bridge
