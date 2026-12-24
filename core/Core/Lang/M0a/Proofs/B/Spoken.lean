module

public import Core.Lang.M0a.Proofs.A.Links
public import Core.Lang.M0a.Proofs.A.Said
public import Core.Lang.M0a.Proofs.B.Walked

/-
  What a run of an accepted program says: it sends and asks on declared channels only (`Prog.Accepted.declared`), and
  asks no question twice (`Prog.Accepted.askOnce`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The question an exchange asks. -/
def Exchange.asks : Exchange → Option Nat
  | .ask q => some q
  | _ => none

/-- The channel or question an exchange speaks on. -/
def Exchange.speaks : Exchange → Option Nat
  | .send c _ | .ask c => some c
  | _ => none

variable {tr : List Exchange} {o : Outcome} {p : Prog}

theorem asks_eq (tr : List Exchange) : tr.filterMap Exchange.asks = asksOf tr :=
  congrArg (List.filterMap · tr) (funext fun e => by cases e <;> rfl)

/-- No run of an accepted program asks a question twice. -/
theorem Prog.Accepted.askOnce (hp : p.Accepted) (h : p.Runs p.number tr o) : (tr.filterMap Exchange.asks).Nodup := by
  rw [asks_eq]
  exact (hp.said h).2.2

/-- What a run of an accepted program speaks on is a link of its header. -/
theorem Prog.Accepted.spoken (hp : p.Accepted) (h : p.Runs p.number tr o) {e : Exchange} (he : e ∈ tr) {c : Nat}
    (hc : e.speaks = some c) : c ∈ p.linkNumbers := by
  obtain ⟨h1, h2, _⟩ := hp.said h
  cases e with
  | send => cases hc; exact h1 _ (List.mem_filterMap.mpr ⟨_, he, rfl⟩)
  | ask => cases hc; exact (h2 _ (List.mem_filterMap.mpr ⟨_, he, rfl⟩)).2
  | _ => cases hc

/-- What a run of an accepted program asks is a question of the header. -/
theorem Prog.Accepted.question (hp : p.Accepted) (h : p.Runs p.number tr o) {q : Nat} (he : .ask q ∈ tr) :
    q ∈ p.questionNumbers := ((hp.said h).2.1 q (List.mem_filterMap.mpr ⟨_, he, rfl⟩)).1

theorem ofText_channel (t : String) (c : Nat) : (Decl.ofText t).channel c = channelOfText t c := rfl

/-- Every channel and question a run of an accepted program speaks on is declared. -/
theorem Prog.Accepted.declared (hp : p.Accepted) (h : p.Runs p.number tr o) {e : Exchange} (he : e ∈ tr) {c : Nat}
    (hc : e.speaks = some c) : (channelOfText p.text c).isSome = true := by
  rw [← ofText_channel]
  exact hp.channel (hp.spoken h he hc)

end Gabbro.Core.Lang.M0a
