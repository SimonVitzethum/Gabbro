module

public import Core.Trusted.Proofs.Bridge.Control.Locks

/-
  An admitted step keeps `LockInv`: a step that neither acquires nor releases a lock, an acquisition of a
  free lock that was never acquired before, and a release by the holder.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem lockNames_update {k : Book} {r : Step} {x : Nat} (h : x ∈ k.lockNames) : x ∈ (k.update r).lockNames := by
  cases r <;> first | exact h | exact List.Mem.tail _ h

theorem lt_succ_cases {a n : Nat} (h : a < n + 1) : a < n ∨ a = n := Nat.lt_succ_iff_lt_or_eq.mp h

/-- No release in `(a, n]` of the list with the new event, from none in `(a, n)` and a new event that is not
    that release. -/
theorem noRel_ext {P : List Ev} {e : Ev} {a c l : Nat}
    (hold : ∀ t : Nat, a < t → t < P.length → P[t]? ≠ some (Ev.lockRelease c l)) (he : e ≠ Ev.lockRelease c l) :
    ∀ t : Nat, a < t → t < (P ++ [e]).length → (P ++ [e])[t]? ≠ some (Ev.lockRelease c l) := by
  intro t hat htl
  rw [len_append_one] at htl
  rcases lt_succ_cases htl with ht | rfl
  · rw [get_append_lt ht]
    exact hold t hat ht
  · rw [get_append_len]
    intro h
    exact he (Option.some.inj h)

/-- No release in `(a, n)` from none in `(a, n]` of the list with the new event. -/
theorem noRel_restrict {P : List Ev} {e : Ev} {a c l : Nat}
    (h : ∀ t : Nat, a < t → t < (P ++ [e]).length → (P ++ [e])[t]? ≠ some (Ev.lockRelease c l)) :
    ∀ t : Nat, a < t → t < P.length → P[t]? ≠ some (Ev.lockRelease c l) := by
  intro t hat ht
  have h2 := h t hat (by rw [len_append_one]; exact Nat.lt_succ_of_lt ht)
  rw [get_append_lt ht] at h2
  exact h2

theorem lockInv_other {P : List Ev} {rd : Reader} {k : Book} {r : Step} (hl : LockInv P rd k)
    (h1 : ∀ c l rank, r ≠ .lockAcquire c l rank) (h2 : ∀ c l, r ≠ .lockRelease c l) :
    LockInv (P ++ [rd.event r]) (rd.next P.length r) (k.update r) := by
  have hlocks : (rd.next P.length r).state.locks = rd.state.locks := locks_apply_other h1 h2
  have ne1 : ∀ c l rank, rd.event r ≠ Ev.lockAcquire c l rank := fun c l rank h => h1 c l rank (event_eq_lockAcquire h)
  have ne2 : ∀ c l, rd.event r ≠ Ev.lockRelease c l := fun c l h => h2 c l (event_eq_lockRelease h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l c r' hs
    rw [hlocks] at hs
    obtain ⟨a, ha, hacq, hrel⟩ := hl.held l c r' hs
    refine ⟨a, by rw [len_append_one]; exact Nat.lt_succ_of_lt ha, by rw [get_append_lt ha]; exact hacq, ?_⟩
    exact noRel_ext hrel (ne2 c l)
  · intro a c l r' ha
    rcases get_append_cases ha with ⟨_, ha'⟩ | ⟨_, heq⟩
    · exact lockNames_update (hl.named a c l r' ha')
    · exact absurd heq.symm (ne1 c l r')
  · intro a b c c' l r1 r2 ha hb
    rcases get_append_cases ha with ⟨_, ha'⟩ | ⟨_, heq⟩
    · rcases get_append_cases hb with ⟨_, hb'⟩ | ⟨_, heq'⟩
      · exact hl.once a b c c' l r1 r2 ha' hb'
      · exact absurd heq'.symm (ne1 c' l r2)
    · exact absurd heq.symm (ne1 c l r1)
  · intro a c l r' _ ha hno
    rcases get_append_cases ha with ⟨hal, ha'⟩ | ⟨_, heq⟩
    · rw [hlocks]
      exact hl.live a c l r' hal ha' (noRel_restrict hno)
    · exact absurd heq.symm (ne1 c l r')
  · intro i c l rank hi
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨_, heq⟩
    · obtain ⟨hnot, hrank⟩ := hl.acq i c l rank hi'
      refine ⟨fun hh => hnot ((hl_append (Nat.le_of_lt hil)).mp hh), ?_⟩
      intro s l' r' hs hsa hh
      rw [get_append_lt (Nat.lt_trans hs hil)] at hsa
      exact hrank s l' r' hs hsa ((hl_append (Nat.le_of_lt hil)).mp hh)
    · exact absurd heq.symm (ne1 c l rank)
  · intro i c l hi
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨_, heq⟩
    · exact (hl_append (Nat.le_of_lt hil)).mpr (hl.rel i c l hi')
    · exact absurd heq.symm (ne2 c l)

end Gabbro.Core.Bridge
