module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 14 of machine B (`NonVacuous.GuaranteeList`): erasure. The witness
  allocates a secret cell, writes it and switches domain without erasing it; the write is spatially and
  temporally safe.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used by the erasure run. -/
def hE : Handle := ⟨0, 0, true⟩

/-- The write event used by the erasure run. -/
def eWrE : Event := ⟨0, .write, 0, .na, 0, none, 1, 0, 1, {}, none, none⟩

/-- The event list for erasure independence: secret allocation, write, free, domain switch. The free ends
    the cell before the switch (the new `NoLeak` switch clause) without erasing it, so erasure still fails. -/
def evsE : List Ev := [.alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0, .access hE eWrE none 0,
  .free 0 hE 0 0, .switchDomain 0 5 0]

/-- The run for erasure independence. -/
def xErase : Execution := Execution.ofList evsE (fun _ => 0)

/-- Every event of the erasure run is one of its four list entries. -/
theorem xErase_cases : ∀ i (e : Ev), xErase.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ e = .access hE eWrE none 0) ∨ (i = 2 ∧ e = .free 0 hE 0 0) ∨
    (i = 3 ∧ e = .switchDomain 0 5 0) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0, .access hE eWrE none 0,
    .free 0 hE 0 0, .switchDomain 0 5 0] : List Ev)[i]? = some e := h
  have hlt : i < 4 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr (Or.inl ⟨rfl, h'.symm⟩)
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr (Or.inr (Or.inl ⟨rfl, h'.symm⟩))
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr (Or.inr (Or.inr ⟨rfl, h'.symm⟩))

/-- Membership in the erasure list is one of the four entries. -/
theorem xErase_mem_cases : ∀ {e : Ev}, e ∈ evsE →
    e = .alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0 ∨ e = .access hE eWrE none 0 ∨
    e = .free 0 hE 0 0 ∨ e = .switchDomain 0 5 0 := by
  intro e he
  simp only [evsE, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the erasure run lies in its list. -/
theorem xErase_mem_of {l : Nat} {e : Ev} (h : xErase.event l = some e) : e ∈ evsE :=
  List.mem_of_getElem? h

end Gabbro.Core.Axiomatic
