module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold17

/-
  The facts behind cryptographic hygiene of the reading, fixed at the events: allocations are not empty,
  a cryptographic operation uses a key cell of its purpose and a nonce cell, its (key, nonce value) pair is
  remembered by `Ref` and used by no other operation, and a wrap uses a key cell.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

/-- The event-time facts behind cryptographic hygiene. -/
structure CInv (P : List Ev) (rd : Reader) : Prop where
  allocPos : ∀ (a c b sz g o l pu du : Nat) (kd : CellKind), P[a]? = some (Ev.alloc c b sz g o l kd pu du) → 0 < sz
  keyOk : ∀ (i c : Nat) (key : Handle) (nonce : Option (Loc × Nat)) (purpose : Nat) (algo : Option Nat) (d : Nat),
    P[i]? = some (Ev.crypto c key nonce purpose algo d) →
    (∃ (n size owner label c' du : Nat), P[n]? = some (Ev.alloc c' key.base size key.gen owner label .key purpose du)) ∧
    algo = none ∧ ∀ nl v, nonce = some (nl, v) →
      ∃ (n size owner label p g c' du : Nat), P[n]? = some (Ev.alloc c' nl size g owner label .nonce p du)
  seen : ∀ (i c : Nat) (key : Handle) (nl v purpose : Nat) (algo : Option Nat) (d : Nat),
    P[i]? = some (Ev.crypto c key (some (nl, v)) purpose algo d) → (key.base, v) ∈ rd.state.noncesSeen
  distinct : ∀ (i j c c' : Nat) (key key' : Handle) (nl nl' v purpose purpose' : Nat) (algo algo' : Option Nat)
    (d d' : Nat), i ≠ j → P[i]? = some (Ev.crypto c key (some (nl, v)) purpose algo d) →
    P[j]? = some (Ev.crypto c' key' (some (nl', v)) purpose' algo' d') → key'.base = key.base → False
  wrapKey : ∀ (i c : Nat) (key : Handle) (dest : Nat), P[i]? = some (Ev.wrap c key dest) →
    ∃ (n size owner label purpose c' du : Nat), P[n]? = some (Ev.alloc c' key.base size key.gen owner label .key purpose du)

theorem seen_apply {s : State} {r : Step} {x : Loc × Nat} (h : x ∈ s.noncesSeen) : x ∈ (Step.apply s r).noncesSeen := by
  cases r with
  | crypto c key nonce purpose algo dur =>
      cases nonce with
      | none => exact h
      | some n => exact List.Mem.tail _ h
  | _ => exact h

theorem event_eq_crypto {rd : Reader} {r : Step} {c purpose d : Nat} {key : Handle} {nonce : Option (Loc × Nat)}
    {algo : Option Nat} (heq : rd.event r = Ev.crypto c key nonce purpose algo d) :
    ∃ k0 n0 af, r = .crypto c k0 n0 purpose af d ∧ key = toHandle k0 ∧
      nonce = n0.map (fun n => (n, rd.state.word n)) ∧ algo = af.bind rd.answerIndex := by
  cases r with
  | crypto c0 k0 n0 p0 af d0 =>
      simp only [Reader.event, Ev.crypto.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      exact ⟨k0, n0, af, rfl, rfl, rfl, rfl⟩
  | _ => cases heq

theorem event_eq_wrap' {rd : Reader} {r : Step} {c dest : Nat} {key : Handle} (heq : rd.event r = Ev.wrap c key dest) :
    ∃ k0, r = .wrap c k0 dest ∧ key = toHandle k0 := by
  cases r with
  | wrap c0 k0 d0 =>
      simp only [Reader.event, Ev.wrap.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨k0, rfl, rfl⟩
  | _ => cases heq

end Gabbro.Core.Bridge
