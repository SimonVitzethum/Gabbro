module

public import Core.Trusted.Proofs.Bridge.Control.Control1

/-
  Lock discipline in the reading of an admitted run. In index form, `HL P c l i` says that context `c`
  holds lock `l` before event `i`; the lock state of `Ref` corresponds to it, and every acquisition and
  release of the run keeps B's rule. A lock is acquired at most once in an admitted run, so the rank of
  any earlier acquisition of a held lock is the rank it is held at.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

/-- Context `c` holds lock `l` before index `i`: it acquired it before `i` and has not released it since. -/
def HL (P : List Ev) (c l i : Nat) : Prop :=
  ∃ a rank, a < i ∧ P[a]? = some (Ev.lockAcquire c l rank) ∧
    ∀ t : Nat, a < t → t < i → P[t]? ≠ some (Ev.lockRelease c l)

/-- The lock state of `Ref` corresponds to the events, every lock is acquired once, and every event so far
    keeps the lock rule of B in index form. -/
structure LockInv (P : List Ev) (rd : Reader) (k : Book) : Prop where
  held : ∀ (l c r : Nat), rd.state.locks l = some (c, r) → ∃ a, a < P.length ∧ P[a]? = some (Ev.lockAcquire c l r) ∧
    ∀ t : Nat, a < t → t < P.length → P[t]? ≠ some (Ev.lockRelease c l)
  named : ∀ (a c l r : Nat), P[a]? = some (Ev.lockAcquire c l r) → l ∈ k.lockNames
  once : ∀ (a b c c' l r r' : Nat), P[a]? = some (Ev.lockAcquire c l r) → P[b]? = some (Ev.lockAcquire c' l r') → a = b
  live : ∀ (a c l r : Nat), a < P.length → P[a]? = some (Ev.lockAcquire c l r) →
    (∀ t : Nat, a < t → t < P.length → P[t]? ≠ some (Ev.lockRelease c l)) → rd.state.locks l = some (c, r)
  acq : ∀ (i c l rank : Nat), P[i]? = some (Ev.lockAcquire c l rank) → ¬ HL P c l i ∧
    ∀ (s l' r' : Nat), s < i → P[s]? = some (Ev.lockAcquire c l' r') → HL P c l' i → r' < rank
  rel : ∀ (i c l : Nat), P[i]? = some (Ev.lockRelease c l) → HL P c l i

theorem event_eq_lockAcquire {rd : Reader} {r : Step} {c l rank : Nat} (h : rd.event r = Ev.lockAcquire c l rank) :
    r = .lockAcquire c l rank := by
  cases r with
  | lockAcquire a b e =>
      simp only [Reader.event, Ev.lockAcquire.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  | _ => cases h

theorem event_eq_lockRelease {rd : Reader} {r : Step} {c l : Nat} (h : rd.event r = Ev.lockRelease c l) :
    r = .lockRelease c l := by
  cases r with
  | lockRelease a b =>
      simp only [Reader.event, Ev.lockRelease.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | _ => cases h

theorem locks_apply_other {s : State} {r : Step} (h1 : ∀ c l rank, r ≠ .lockAcquire c l rank)
    (h2 : ∀ c l, r ≠ .lockRelease c l) : (Step.apply s r).locks = s.locks := by
  cases r with
  | lockAcquire c l rank => exact absurd rfl (h1 c l rank)
  | lockRelease c l => exact absurd rfl (h2 c l)
  | _ => rfl

/-- Holding a lock before an old index does not see an appended event. -/
theorem hl_append {P : List Ev} {e : Ev} {c l i : Nat} (hi : i ≤ P.length) : HL (P ++ [e]) c l i ↔ HL P c l i := by
  constructor
  · rintro ⟨a, rank, ha, hacq, hrel⟩
    refine ⟨a, rank, ha, ?_, ?_⟩
    · rw [← get_append_lt (Nat.lt_of_lt_of_le ha hi)]
      exact hacq
    · intro t hat hti
      rw [← get_append_lt (e := e) (Nat.lt_of_lt_of_le hti hi)]
      exact hrel t hat hti
  · rintro ⟨a, rank, ha, hacq, hrel⟩
    refine ⟨a, rank, ha, ?_, ?_⟩
    · rw [get_append_lt (Nat.lt_of_lt_of_le ha hi)]
      exact hacq
    · intro t hat hti
      rw [get_append_lt (Nat.lt_of_lt_of_le hti hi)]
      exact hrel t hat hti

end Gabbro.Core.Bridge
