module

public import Core.Trusted.Axiomatic
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

def protoEvs : List Ev :=
  [.crash, .alloc 0 100 1 0 0 0 .data 0 0,
    .access ⟨100, 0, true, 0⟩ ⟨0, .read, 100, .na, 0, none⟩ none 0]

theorem proto_len : protoEvs.length = 3 := rfl

theorem proto_uniq_crash : ∀ i, protoEvs[i]? = some .crash → i = 0 := by
  intro i h
  have hb : i < protoEvs.length := by
    by_contra hc
    have hle : protoEvs.length ≤ i := by omega
    have hn : protoEvs[i]? = none := List.getElem?_eq_none_iff.mpr hle
    rw [h] at hn
    cases hn
  have hb2 : i < 3 := by rw [← proto_len]; exact hb
  interval_cases i <;> cases h <;> rfl

theorem proto_uniq_access : ∀ i h e a d, protoEvs[i]? = some (.access h e a d) → i = 2 := by
  intro i h e a d hh
  have hb : i < protoEvs.length := by
    by_contra hc
    have hle : protoEvs.length ≤ i := by omega
    have hn : protoEvs[i]? = none := List.getElem?_eq_none_iff.mpr hle
    rw [hh] at hn
    cases hn
  have hb2 : i < 3 := by rw [← proto_len]; exact hb
  interval_cases i <;> cases hh <;> rfl

theorem proto_ctorIdx : ∀ e : Ev, e = .crash ∨ True := by
  intro e
  exact Or.inr trivial

theorem proto_ctorIdx_rfl : (Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 0, .na, 0, none⟩ none 0).ctorIdx =
    (Ev.access ⟨1, 1, false, 1⟩ ⟨2, .write, 3, .sc, 4, some 5⟩ (some 6) 7).ctorIdx := rfl

theorem proto_idx_list : ∀ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
    Consistent x d budget → (GuaranteeList x d budget)[0]! := by
  intro x d budget h
  exact h.wellFormed

end Gabbro.Core.Axiomatic
