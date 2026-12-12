/-
  File:      core/Core/Assumption/Clause/Domain.lean
  Subject:   The complete finite enumeration of the clause-language domains.

  Every decision walks these lists. They are written so that integers are intervals and quantifiers
  are bounded enumerations; efficiency is not part of the model, completeness is. Soundness uses
  membership in these lists directly as the premise that an assignment lies in the domain.
-/
module

public import Core.Assumption.Clause.Syntax

@[expose] public section

namespace Gabbro.Core.Assumption.Clause

/-- All integers of the closed interval `[lo, hi]`; empty when `hi < lo`. -/
def intRange (lo hi : Int) : List Int :=
  if hi < lo then [] else (List.range ((hi - lo).toNat + 1)).map (fun (k : Nat) => lo + (k : Int))

/-- The index interval of an array with base `lo` and `n` elements. -/
def indexRange (lo : Int) (n : Nat) : List Int := intRange lo (lo + (n : Int) - 1)

/-- The length of an array with index interval `[lo, hi]`; empty when `hi < lo`. -/
def arrayLength (lo hi : Int) : Nat :=
  if hi < lo then 0 else (hi - lo).toNat + 1

/-- Concatenate the results of applying `f` to every element of a list. -/
def bindList {α β : Type} : List α → (α → List β) → List β
  | [], _ => []
  | x :: xs, f => f x ++ bindList xs f

/-- All lists of length `n` whose entries come from `vals`. -/
def listProd (n : Nat) (vals : List Val) : List (List Val) :=
  match n with
  | 0 => [[]]
  | k + 1 => bindList vals (fun v => (listProd k vals).map (v :: ·))

/-- All ways to pick one element from each list of a list of lists. -/
def prodLists {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => bindList (prodLists rest) (fun tail => xs.map (fun x => x :: tail))

/-- All duplicate-free subsets of `Fin n`, represented by lists of universe indices. -/
def subsets (n : Nat) : List (List Nat) :=
  let rec go : List Nat → List (List Nat)
    | [] => [[]]
    | x :: xs => go xs ++ (go xs).map (x :: ·)
  go (List.range n)

/-- The complete list of values of a sort. -/
def sortValues : ClauseSort → List Val
  | .int lo hi => (intRange lo hi).map Val.int
  | .bool => [Val.bool false, Val.bool true]
  | .bitvec w => (List.range (2 ^ w)).map (Val.bit w)
  | .array lo hi elem => (listProd (arrayLength lo hi) (sortValues elem)).map (Val.array lo)
  | .finSet n => (subsets n).map Val.set

/-- Complete enumeration of every environment over a signature: all current snapshots, all old
    snapshots and all finite function tables. -/
def environments (sig : Signature) : List Env :=
  let ns := sig.vars.map sortValues
  let fs := sig.funcs.map (fun (k, s) => listProd k (sortValues s))
  bindList (prodLists ns) (fun now =>
    bindList (prodLists ns) (fun old =>
      (prodLists fs).map (fun fns => ⟨now, old, fns⟩)))

end Gabbro.Core.Assumption.Clause
