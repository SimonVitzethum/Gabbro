module

public import Core.Trusted.Proofs.Bridge.Base.Framework

/-
  The guarantees of B that speak about single events: no downward flow, constant time, current answers
  (no effect cites an answer in an accepted run), and barriers (every group has one member).
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem event_eq_send {rd : Reader} {r : Step} {c : Nat} {m : Message} {ch : Nat} {rel : Bool} {a : Option Nat}
    (h : rd.event r = Ev.send c m ch rel a) :
    ∃ m0 ab, r = .send c m0 ch rel ab ∧ m = toMessage m0 ∧ a = ab.bind rd.answerIndex := by
  cases r with
  | send c0 m0 ch0 rel0 ab =>
      simp only [Reader.event, Ev.send.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨m0, ab, rfl, rfl, rfl⟩
  | _ => cases h

theorem event_eq_ctEq {rd : Reader} {r : Step} {c a b dur : Nat} (h : rd.event r = Ev.ctEq c a b dur) :
    r = .ctEq c a b dur := by
  cases r with
  | ctEq c0 a0 b0 d0 =>
      simp only [Reader.event, Ev.ctEq.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
  | _ => cases h

theorem event_eq_barrier {rd : Reader} {r : Step} {c g k : Nat} (h : rd.event r = Ev.barrier c g k) :
    r = .barrier c g := by
  cases r with
  | barrier c0 g0 =>
      simp only [Reader.event, Ev.barrier.injEq] at h
      obtain ⟨rfl, rfl, _⟩ := h
      rfl
  | _ => cases h

theorem event_eq_arrive {rd : Reader} {r : Step} {c g k : Nat} (h : rd.event r = Ev.arrive c g k) :
    r = .arrive c g := by
  cases r with
  | arrive c0 g0 =>
      simp only [Reader.event, Ev.arrive.injEq] at h
      obtain ⟨rfl, rfl, _⟩ := h
      rfl
  | _ => cases h

theorem event_eq_grant {rd : Reader} {r : Step} {c d : Nat} {h : Handle} {a : Option Nat}
    (heq : rd.event r = Ev.grant c d h a) : ∃ cap ab, r = .grant c d cap ab ∧ a = ab.bind rd.answerIndex := by
  cases r with
  | grant c0 d0 cap ab =>
      simp only [Reader.event, Ev.grant.injEq] at heq
      obtain ⟨rfl, rfl, _, rfl⟩ := heq
      exact ⟨cap, ab, rfl, rfl⟩
  | _ => cases heq

theorem event_access_auth {rd : Reader} {r : Step} {h : Handle} {e : Ref.Event} {a : Option Nat} {dd : Nat}
    (heq : rd.event r = Ev.access h e a dd) : ∃ c via ev ab, r = .access c via ev ab dd ∧ a = ab.bind rd.answerIndex := by
  cases r with
  | access c via ev ab dur =>
      simp only [Reader.event, Ev.access.injEq] at heq
      obtain ⟨_, _, rfl, rfl⟩ := heq
      exact ⟨c, via, ev, ab, rfl, rfl⟩
  | _ => cases heq

/-- No send of an admitted run goes down a channel unless it is a declared release. -/
def FlowOk (e : Ev) : Prop := ∀ c m ch r a, e = .send c m ch r a → r = true ∨ m.label ≤ ch

/-- Every comparison of an admitted run takes the declared duration. -/
def TimeOk (d : Nat) (e : Ev) : Prop := ∀ c a b dur, e = .ctEq c a b dur → dur = d

/-- No effect of an admitted run cites an answer. -/
def NoCite (e : Ev) : Prop :=
  (∀ h ev a dd, e = .access h ev (some a) dd → False) ∧ (∀ c m ch r a, e = .send c m ch r (some a) → False) ∧
    (∀ c d h a, e = .grant c d h (some a) → False)

theorem flowOk_step {rd : Reader} {k : Book} {r : Step} {d : Nat} {budget : Domain → Option Nat}
    (hg : stepGuarantees d budget rd.state r) : FlowOk (rd.event r) := by
  intro c m ch rel a heq
  obtain ⟨m0, ab, rfl, rfl, _⟩ := event_eq_send heq
  exact hg.2.2.2.1

theorem timeOk_step {rd : Reader} {r : Step} {d : Nat} {budget : Domain → Option Nat}
    (hg : stepGuarantees d budget rd.state r) : TimeOk d (rd.event r) := by
  intro c a b dur heq
  have hr := event_eq_ctEq heq
  subst hr
  exact hg.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem noCite_step {rd : Reader} {k : Book} {r : Step} (hadm : admitted k rd.state r = true) :
    NoCite (rd.event r) := by
  have hs := adm_step hadm
  refine ⟨?_, ?_, ?_⟩
  · intro h ev a dd heq
    obtain ⟨c, via, ev0, ab, rfl, ha⟩ := event_access_auth heq
    simp only [admittedStep, Bool.and_eq_true] at hs
    cases ab with
    | none => cases ha
    | some _ => cases hs.1
  · intro c m ch rel a heq
    obtain ⟨m0, ab, rfl, _, ha⟩ := event_eq_send heq
    cases ab with
    | none => cases ha
    | some _ => cases hs
  · intro c d h a heq
    obtain ⟨cap, ab, rfl, ha⟩ := event_eq_grant heq
    simp only [admittedStep, Bool.and_eq_true] at hs
    cases ab with
    | none => cases ha
    | some _ => cases hs.2

/-- The reading of an admitted run sends down no channel. -/
theorem noDownFlow_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : NoDownFlow (readB p run) := by
  obtain ⟨_, _, hall⟩ := kept_readB (kept_allEvents (Q := FlowOk) (fun _ _ _ _ hg _ => flowOk_step (k := Book.empty) hg))
    (fun j e hj => by cases hj) h
  intro i c m ch r a hi
  exact hall i _ hi c m ch r a rfl

/-- The reading of an admitted run compares at the declared duration. -/
theorem constTime_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : ConstTime (readB p run) d := by
  obtain ⟨_, _, hall⟩ := kept_readB (kept_allEvents (Q := TimeOk d) (fun _ _ _ _ hg _ => timeOk_step hg))
    (fun j e hj => by cases hj) h
  intro i c a b dur hi
  exact hall i _ hi c a b dur rfl

/-- No effect in the reading of an admitted run cites an answer, so every cited answer is current. -/
theorem current_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : Current (readB p run) := by
  obtain ⟨_, _, hall⟩ := kept_readB (kept_allEvents (Q := NoCite) (fun _ _ _ _ _ hadm => noCite_step hadm))
    (fun j e hj => by cases hj) h
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a dd hi
    exact ((hall i _ hi).1 h e a dd rfl).elim
  · intro i c m ch r a hi
    exact ((hall i _ hi).2.1 c m ch r a rfl).elim
  · intro i c d h a hi
    exact ((hall i _ hi).2.2 c d h a rfl).elim

end Gabbro.Core.Bridge
