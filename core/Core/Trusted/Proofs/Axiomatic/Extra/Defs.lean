module

public import Core.Trusted.Axiomatic
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Axiomatic.Memory
public import Core.Trusted.Axiomatic.Control
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  The legs of B beyond the twenty guarantees of `GuaranteeList`, in the order the goal lists them (`BList`):
  memory limits, stores within the label of their cell, clauses, outside parties cleared, shares confined,
  hold limits, declared releases, typed memory, protocols, reach, one ask and one spawn per start, one rank
  per lock, erasures ordered and the memory of a start ended by a crash. Their parameters are bundled in
  `BParams`; with the neutral parameters (`BParams.neutral`) the legs that only read a declaration hold of every
  execution. Independence of all legs, as predicates on executions: each is broken by an execution that
  keeps all others.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The declarations the legs of B read. -/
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

/-- The legs of B beyond `GuaranteeList`, in the order of the goal. -/
def bExtraList (x : Execution) (P : BParams) : List Prop :=
  [MemoryWithin x P.limit, StoresWithinLabel x, ClausesKept x, OutsideCleared x P.outside P.clearance,
   SharesConfined x, HoldWithin x P.holdLimit, x.ReleasesDeclared P.release, Typed x, x.ProtocolsKept P.protocol,
   x.ReachKept P.reach P.outside, AskOnce x, SpawnOnce x, LockRanked x, ErasesOrdered x,
   CrashScoped x P.outside P.dur, x.SwitchesDeclared P.switches]

/-- Every leg of B, as the goal lists them. -/
def bFullList (x : Execution) (P : BParams) : List Prop :=
  GuaranteeList x P.d P.budget P.recover P.outside ++ bExtraList x P

/-- The number of legs of B. -/
def bLegCount : Nat := 36

/-- The legs of B are independent: each is broken by some execution that keeps every other. -/
def BLegsIndependent : Prop :=
  ∀ k, k < bLegCount → ∃ (x : Execution) (P : BParams),
    (∀ j, j < bLegCount → j ≠ k → (bFullList x P).getD j True) ∧ ¬ (bFullList x P).getD k True

/-- No limit, no outside party, every release declared, no protocol, no reach, no durable region, every domain
    change declared. -/
def BParams.neutral (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool) : BParams :=
  ⟨d, budget, recover, fun _ => none, fun _ => false, fun _ => 0, fun _ => none, fun _ _ => true, fun _ => none,
   fun _ => none, none, fun _ _ => true⟩

theorem memoryWithin_none (x : Execution) : MemoryWithin x (fun _ => none) := by
  intro i d lim h
  cases h

theorem outsideCleared_none (x : Execution) (cl : Ctx → Nat) : OutsideCleared x (fun _ => false) cl := by
  intro i c d h _ ho
  cases ho

theorem holdWithin_none (x : Execution) : HoldWithin x (fun _ => none) := by
  intro i c l rank lim _ h
  cases h

theorem releasesDeclared_all (x : Execution) : x.ReleasesDeclared (fun _ _ => true) := by
  intro i c m ch a _
  rfl

theorem protocolsKept_none (x : Execution) : x.ProtocolsKept (fun _ => none) := by
  intro ch ts h
  cases h

theorem reachKept_none (x : Execution) (outside : Ctx → Bool) : x.ReachKept (fun _ => none) outside := by
  intro i e _
  cases e <;> first | exact True.intro | (intro r h; cases h)

theorem switchesDeclared_all (x : Execution) : x.SwitchesDeclared (fun _ _ => true) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-- The legs that read a declaration hold under the neutral parameters, and the others follow from the nine
    facts about the execution. -/
theorem extra_of_neutral {x : Execution} {d : Option Nat} {budget : Nat → Option Nat}
    {recover : (Nat → Nat) → Bool} (h1 : StoresWithinLabel x) (h2 : ClausesKept x) (h3 : SharesConfined x)
    (h4 : Typed x) (h5 : AskOnce x) (h6 : SpawnOnce x) (h7 : LockRanked x) (h8 : ErasesOrdered x)
    (h9 : CrashScoped x (fun _ => false) none) :
    ∀ j, j < 16 → (bExtraList x (BParams.neutral d budget recover)).getD j True := by
  intro j hj
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact memoryWithin_none x
  · exact h1
  · exact h2
  · exact outsideCleared_none x _
  · exact h3
  · exact holdWithin_none x
  · exact releasesDeclared_all x
  · exact h4
  · exact protocolsKept_none x
  · exact reachKept_none x _
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact switchesDeclared_all x
  · omega

end Gabbro.Core.Axiomatic
