module

public import Core.Trusted.Proofs.Bridge.Control.Locks4

/-
  Only active contexts act in the reading of an admitted run. In index form, `IA P c i` says that context
  `c` is suspended or stopped before event `i`; then `Ref` has it not running, and `Ref` admits only status
  changes and crashes from a context that is not running.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

/-- Context `c` is suspended or stopped before index `i` and not resumed since. -/
def IA (P : List Ev) (c i : Nat) : Prop :=
  ∃ a, a < i ∧ (P[a]? = some (Ev.suspend c) ∨ ∃ kk, P[a]? = some (Ev.stopCore c kk)) ∧
    ∀ t : Nat, a < t → t < i → ∀ kk, P[t]? ≠ some (Ev.resume c kk)

/-- An event that a context may make while not running. -/
def StatusEv (e : Ev) : Prop :=
  (∃ c, e = .suspend c) ∨ (∃ c k, e = .resume c k) ∨ (∃ c k, e = .stopCore c k) ∨ e = .crash

/-- A context inactive by the events is not running in `Ref`, and every event so far keeps B's rule. -/
structure ActInv (P : List Ev) (rd : Reader) (k : Book) : Prop where
  inactive : ∀ c : Nat, IA P c P.length → rd.state.status c ≠ .running
  rule : ∀ (i : Nat) (e : Ev), P[i]? = some e → IA P e.ctx i → StatusEv e

theorem ia_append {P : List Ev} {e : Ev} {c i : Nat} (hi : i ≤ P.length) : IA (P ++ [e]) c i ↔ IA P c i := by
  constructor
  · rintro ⟨a, ha, hev, hres⟩
    refine ⟨a, ha, ?_, ?_⟩
    · rw [get_append_lt (Nat.lt_of_lt_of_le ha hi)] at hev
      exact hev
    · intro t hat hti kk
      have h := hres t hat hti kk
      rw [get_append_lt (Nat.lt_of_lt_of_le hti hi)] at h
      exact h
  · rintro ⟨a, ha, hev, hres⟩
    refine ⟨a, ha, ?_, ?_⟩
    · rw [get_append_lt (Nat.lt_of_lt_of_le ha hi)]
      exact hev
    · intro t hat hti kk
      rw [get_append_lt (Nat.lt_of_lt_of_le hti hi)]
      exact hres t hat hti kk

/-- A step other than a resume of `c` keeps `c` from running if it was not running. -/
theorem status_apply_not_running {s : State} {r : Step} {c : Nat} (h : s.status c ≠ .running)
    (hr : ∀ kk, r ≠ .resume c kk) : (Step.apply s r).status c ≠ .running := by
  cases r with
  | suspend c0 =>
      show upd s.status c0 .suspended c ≠ .running
      unfold upd
      split
      · intro h'
        cases h'
      · exact h
  | resume c0 core =>
      show upd s.status c0 .running c ≠ .running
      unfold upd
      split
      · next hc =>
          subst hc
          exact absurd rfl (hr core)
      · exact h
  | stopCore c0 core =>
      show upd s.status c0 .stopped c ≠ .running
      unfold upd
      split
      · intro h'
        cases h'
      · exact h
  | _ => exact h

theorem status_suspend {s : State} {c : Nat} : (Step.apply s (.suspend c)).status c ≠ .running := by
  show upd s.status c .suspended c ≠ .running
  unfold upd
  rw [if_pos rfl]
  intro h
  cases h

theorem status_stop {s : State} {c kk : Nat} : (Step.apply s (.stopCore c kk)).status c ≠ .running := by
  show upd s.status c .stopped c ≠ .running
  unfold upd
  rw [if_pos rfl]
  intro h
  cases h

theorem event_statusEv {rd : Reader} {r : Step}
    (h : r = .crash ∨ (∃ c, r = .suspend c) ∨ (∃ c k, r = .resume c k) ∨ (∃ c k, r = .stopCore c k)) :
    StatusEv (rd.event r) := by
  rcases h with rfl | ⟨c, rfl⟩ | ⟨c, k, rfl⟩ | ⟨c, k, rfl⟩
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr (Or.inl ⟨c, k, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, k, rfl⟩))

end Gabbro.Core.Bridge
