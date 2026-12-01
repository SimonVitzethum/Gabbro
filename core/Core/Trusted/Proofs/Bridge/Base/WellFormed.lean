module

public import Core.Trusted.Proofs.Bridge.Base.Lists

/-
  The reading of an admitted reference run is a well-formed execution of B. The only non-trivial part is
  that happens-before has no cycle: every synchronisation goes from an earlier to a later event, kept as an
  invariant (`WInv`) while the run is read event by event.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep)

/-- The facts behind forward synchronisation, about the events `P` read so far with memory `rd`. -/
structure WInv (d0 : Ctx → Nat) (m0 : Nat → List Ctx) (P : List Ev) (rd : Reader) (k : Book) : Prop where
  rfBelow : ∀ (j : Nat) (h : Handle) (e : Ref.Event) (a : Option Nat) (dd i : Nat),
    P[j]? = some (Ev.access h e a dd) → e.rf = some i → i < j
  ctxStarted : ∀ (j : Nat) (ev : Ev), P[j]? = some ev → ev = Ev.crash ∨ ev.ctx ∈ k.started
  zeroStarted : 0 ∈ k.started
  askedEvent : ∀ q ∈ rd.state.asked, ∃ (a : Nat) (c : Ctx), a < P.length ∧ P[a]? = some (Ev.ask c q)
  recvAsked : ∀ (j : Nat) (c : Ctx) (m : Message), P[j]? = some (Ev.recv c m) → m.qid ∈ rd.state.asked
  joinEnded : ∀ (j : Nat) (c c' : Ctx), P[j]? = some (Ev.join c c') → rd.state.ended c' = true
  accBelow : ∀ x ∈ rd.accesses, x < P.length
  swf : ∀ i j, Sw (Execution.ofList P d0 m0) i j → i < j

theorem started_update {k : Book} {r : Step} {x : Ctx} (h : x ∈ k.started) : x ∈ (k.update r).started := by
  cases r <;> first | exact h | exact List.Mem.tail _ h

theorem adm_actor {k : Book} {s : State} {r : Step} (h : admitted k s r = true) (hr : r ≠ .crash) :
    r.ctx ∈ k.started ∧ s.ended r.ctx = false := by
  cases r with
  | crash => exact absurd rfl hr
  | _ =>
      simp only [admitted, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, _⟩ := h
      exact ⟨Gabbro.Core.Model.holds_of_decide h1, Gabbro.Core.Model.eq_false_of_not h2⟩

theorem adm_step {k : Book} {s : State} {r : Step} (h : admitted k s r = true) : admittedStep k s r = true := by
  simp only [admitted, Bool.and_eq_true] at h
  exact h.2

theorem sw_events {L : List Ev} {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {i j : Nat}
    (h : Sw (Execution.ofList L d0 m0) i j) : i < L.length ∧ j < L.length := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hi, hj, _⟩ | ⟨_, _, _, _, _, hi, hj, _⟩ |
      ⟨_, _, _, _, hi, hj, _⟩ | ⟨_, _, hi, hj⟩ | ⟨_, _, _, _, hi, hj, _⟩ <;>
    exact ⟨lt_of_get_some hi, lt_of_get_some hj⟩

theorem sw_restrict {L : List Ev} {e : Ev} {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {i j : Nat}
    (h : Sw (Execution.ofList (L ++ [e]) d0 m0) i j) (hi : i < L.length) (hj : j < L.length) :
    Sw (Execution.ofList L d0 m0) i j := by
  have gi : (L ++ [e])[i]? = L[i]? := get_append_lt hi
  have gj : (L ++ [e])[j]? = L[j]? := get_append_lt hj
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi', hj', hw⟩ | ⟨hlt, c, c', l, rank, hi', hj', hk⟩ |
      ⟨c, c', dd, ev, hi', hj', hc⟩ | ⟨c, c', hi', hj'⟩ | ⟨c, c', mm, q, hi', hj', hq⟩
  · replace hi' := gi.symm.trans hi'
    replace hj' := gj.symm.trans hj'
    exact Or.inl ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi', hj', hw⟩
  · replace hi' := gi.symm.trans hi'
    replace hj' := gj.symm.trans hj'
    refine Or.inr (Or.inl ⟨hlt, c, c', l, rank, hi', hj', ?_⟩)
    intro k' hik hkj c'' r
    have hk2 := hk k' hik hkj c'' r
    rw [get_append_lt (Nat.lt_trans hkj hj)] at hk2
    exact hk2
  · replace hi' := gi.symm.trans hi'
    replace hj' := gj.symm.trans hj'
    exact Or.inr (Or.inr (Or.inl ⟨c, c', dd, ev, hi', hj', hc⟩))
  · replace hi' := gi.symm.trans hi'
    replace hj' := gj.symm.trans hj'
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c', hi', hj'⟩)))
  · replace hi' := gi.symm.trans hi'
    replace hj' := gj.symm.trans hj'
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, c', mm, q, hi', hj', hq⟩)))

/-- The event a step is read as is an access only for an access, with its read-from index translated. -/
theorem event_access {rd : Reader} {r : Step} {h : Handle} {e : Ref.Event} {a : Option Nat} {dd : Nat}
    (heq : rd.event r = .access h e a dd) :
    ∃ c via ev ab, r = .access c via ev ab dd ∧ e.rf = ev.rf.bind fun k => rd.accesses[k]? := by
  cases r with
  | access c via ev ab dur =>
      simp only [Reader.event, Ev.access.injEq] at heq
      obtain ⟨_, he, _, hd⟩ := heq
      subst hd
      subst he
      exact ⟨c, via, ev, ab, rfl, rfl⟩
  | _ => cases heq

end Gabbro.Core.Bridge
