module

public import Core.Staged.Axiomatic
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Axiomatic.Memory
public import Core.Trusted.Axiomatic.Control
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  The legs of B beyond the nineteen guarantees of `GuaranteeList`, in the order the goal lists them (`BList`):
  memory limits, stores within the label of their cell, clauses, outside parties cleared, shares confined,
  hold limits, declared releases, typed memory, protocols, reach, one ask and one spawn per start, one rank
  per lock, erasures ordered, the memory of a start ended by a crash, faithful reads, joins confined to
  ended contexts, ticket order for locks and the silence of a forced-out context. Their parameters are bundled in
  `BParams`; with the neutral parameters (`BParams.neutral`) the legs that only read a declaration hold of every
  execution. Independence of all legs, as predicates on executions: each is broken by an execution that
  keeps all others.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Without a spawn no cell stays in the domain that context `0` leaves: no other context runs. -/
theorem not_stays_of_no_spawn {x : Execution} (h : ∀ s c₀ c d, x.event s ≠ some (.spawn c₀ c d)) (d b i : Nat) :
    ¬ x.StaysInDomain 0 d b i := by
  rintro ⟨c', _, _, hne, hst, _⟩
  rcases hst with hst | ⟨s, c₀, d', hs, _⟩
  · exact hne hst
  · exact h s c₀ c' d' hs

/-- A plain hardware choice for the parameter bundle: unit durations, one timing cell, nothing confined,
    no faults (the value of `plainHw` on the A side). -/
def BParams.hwPlain : Hw :=
  { dur := fun _ _ => 1, timingCell := fun _ => 0, touch := fun w _ _ => w, isolated := fun _ => false,
    hash := fun a b => a + b, confined := fun _ => false, faults := false,
    outsideTouches := fun _ => false, wall := fun _ => 0, clock := fun _ _ => 0,
    cpuFaults := false, crashes := false,
    specBarrier := false, mca := false }

/-- The declarations the legs of B read, and the hardware choice outside clearance is read at (its page
    granule decides which cells reach an outside party). -/
structure BParams where
  d : Option Nat
  budget : Nat → Option Nat
  recover : (Nat → Nat) → Bool
  limit : Nat → Option Nat
  outside : Ctx → Bool
  clearance : Ctx → Nat
  holdLimit : Nat → Option Nat
  release : Ctx → Nat → Bool
  protocol : Nat → Option (List (Nat × Nat × Nat))
  reach : Ctx → Option (List Nat × List Nat)
  dur : Option (Nat × Nat)
  switches : Nat → Nat → Bool
  device : Ctx → Bool := fun _ => false
  hw : Hw
  /-- Large enough for every execution stated here to reveal all its comparisons. -/
  reveal : Ctx → Nat := fun _ => 1000

/-- The legs of B beyond `GuaranteeList`, in the order of the goal. -/
def bExtraList (x : Execution) (P : BParams) : List Prop :=
  [MemoryWithin x P.limit, StoresWithinLabel x, ClausesKept x, OutsideCleared x P.hw P.outside P.clearance,
   SharesConfined x, HoldWithin x P.holdLimit, x.ReleasesDeclared P.release P.reveal, Typed x, x.ProtocolsKept P.protocol,
   x.ReachKept P.reach P.outside (fun _ => some (1, 0)) (fun _ => []), AskOnce x, SpawnsConfined x P.device, LockRanked x, ErasesOrdered x,
   CrashScoped x P.outside P.dur, x.SwitchesDeclared P.switches, FaithfulB x, JoinEnded x, LockFifo x,
   PreemptSilent x P.outside]

/-- Every leg of B, as the goal lists them. -/
def bFullList (x : Execution) (P : BParams) : List Prop :=
  GuaranteeList x (fun ch => ch) P.d P.budget P.recover P.outside true ++ bExtraList x P

/-- The number of legs of B. -/
def bLegCount : Nat := 39

/-- The legs of B are independent: each is broken by some execution that keeps every other. -/
def BLegsIndependent : Prop :=
  ∀ k, k < bLegCount → ∃ (x : Execution) (P : BParams),
    (∀ j, j < bLegCount → j ≠ k → (bFullList x P).getD j True) ∧ ¬ (bFullList x P).getD k True

/-- No limit, no outside party, every release declared, no protocol, no reach, no durable region, every domain
    change declared. -/
def BParams.neutral (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool) : BParams :=
  ⟨d, budget, recover, fun _ => none, fun _ => false, fun _ => 0, fun _ => none, fun _ _ => true, fun _ => none,
   fun _ => none, none, fun _ _ => true, fun _ => false, BParams.hwPlain, fun _ => 1000⟩

theorem memoryWithin_none (x : Execution) : MemoryWithin x (fun _ => none) := by
  intro i d lim h
  cases h


theorem holdWithin_none (x : Execution) : HoldWithin x (fun _ => none) := by
  intro i c l rank lim _ h
  cases h

theorem releasesDeclared_all (x : Execution) {n : Nat} (hn : x.size ≤ n) :
    x.ReleasesDeclared (fun _ _ => true) fun _ => n := by
  refine ⟨fun i c m ch a _ => rfl, fun c i j _ => ?_⟩
  refine Nat.le_trans List.countP_le_length (Nat.le_trans (Nat.le_of_eq List.length_range) hn)

theorem protocolsKept_none (x : Execution) : x.ProtocolsKept (fun _ => none) := by
  intro ch ts h
  cases h

theorem reachKept_none (x : Execution) (outside : Ctx → Bool) :
    x.ReachKept (fun _ => none) outside (fun _ => some (1, 0)) (fun _ => []) := by
  intro i e _
  cases e <;> first | exact True.intro | (intro r h; cases h) | exact ⟨fun _ => rfl, fun r h => by cases h⟩ |
    exact ⟨fun _ _ => rfl, fun r h => by cases h⟩

/-- The legs that read a declaration hold under the neutral parameters, and the others follow from the nine
    facts about the execution. -/
theorem extra_of_neutral {x : Execution} {d : Option Nat} {budget : Nat → Option Nat}
    {recover : (Nat → Nat) → Bool} (h1 : StoresWithinLabel x) (h2 : ClausesKept x) (h3 : SharesConfined x)
    (h4 : Typed x) (h5 : AskOnce x) (h6 : SpawnsConfined x (fun _ => false)) (h7 : LockRanked x) (h8 : ErasesOrdered x)
    (h9 : CrashScoped x (fun _ => false) none) (h10 : x.SwitchesDeclared (fun _ _ => true))
    (h11 : ∀ cl, OutsideCleared x (BParams.neutral d budget recover).hw (fun _ => false) cl)
    (h12 : FaithfulB x) (h13 : JoinEnded x) (h14 : LockFifo x)
    (h15 : PreemptSilent x (fun _ => false))
    (h16 : x.size ≤ 1000 := by exact Nat.le_of_ble_eq_true rfl) :
    ∀ j, j < 20 → (bExtraList x (BParams.neutral d budget recover)).getD j True := by
  intro j hj
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact memoryWithin_none x
  · exact h1
  · exact h2
  · exact h11 _
  · exact h3
  · exact holdWithin_none x
  · exact releasesDeclared_all x h16
  · exact h4
  · exact protocolsKept_none x
  · exact reachKept_none x _
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · omega

/-- The number of single-run guarantees of B. -/
def guaranteeCount : Nat := 19

end Gabbro.Core.Axiomatic
