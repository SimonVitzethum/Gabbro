module

public import Core.Trusted.Proofs.Bridge.Base.AdmRun

/-
  Small facts used throughout bridge B: lookups in an event list with one event appended, how the
  reading maps contexts, and which parts of the reference state only grow.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem get_append_lt {L : List Ev} {e : Ev} {i : Nat} (h : i < L.length) : (L ++ [e])[i]? = L[i]? :=
  List.getElem?_append_left h

theorem get_append_len {L : List Ev} {e : Ev} : (L ++ [e])[L.length]? = some e := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The entry at an index of a list with one event appended: an old entry or the new event. -/
theorem get_append_cases {L : List Ev} {e a : Ev} {i : Nat} (h : (L ++ [e])[i]? = some a) :
    (i < L.length ∧ L[i]? = some a) ∨ (i = L.length ∧ a = e) := by
  by_cases hi : i < L.length
  · rw [get_append_lt hi] at h
    exact Or.inl ⟨hi, h⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h
    by_cases he : i - L.length = 0
    · rw [he] at h
      have hi' : i = L.length := by omega
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact Or.inr ⟨hi', h.symm⟩
    · have hpos : i - L.length = (i - L.length - 1) + 1 := by omega
      rw [hpos, List.getElem?_cons_succ, List.getElem?_nil] at h
      cases h

/-- The context of the event a step is read as is the context of the step, when an access is an event of
    its own context. -/
theorem event_ctx {rd : Reader} {r : Step}
    (hacc : ∀ c via ev a dur, r = .access c via ev a dur → ev.ctx = c) : (rd.event r).ctx = r.ctx := by
  cases r with
  | access c via ev a dur => exact hacc c via ev a dur rfl
  | _ => rfl

theorem asked_apply {s : State} {r : Step} {q : Nat} (h : q ∈ s.asked) : q ∈ (Step.apply s r).asked := by
  cases r <;> first | exact h | exact List.mem_append_left _ h

theorem ended_apply {s : State} {r : Step} {c : Ctx} (h : s.ended c = true) :
    (Step.apply s r).ended c = true := by
  cases r <;> first | exact h | (simp only [Step.apply, upd]; split <;> first | rfl | exact h)

end Gabbro.Core.Bridge
