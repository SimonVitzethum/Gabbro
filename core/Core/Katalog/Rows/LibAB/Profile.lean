module

public import Core.Katalog.Rows.LibAB.Link

/-
  libAB: the structural profile of a device program. Each predicate is a property of single instructions;
  a device proves it for its whole program by computation over its instruction list (`rfl`), and
  `ofList_all` carries it to every instruction its code can fetch. A device that keeps authority never
  creates, frees, grants, revokes, widens or quarantines a handle and starts or moves no context, so
  whatever it touches it touches through handles it was given; a quiet device talks to no outside party;
  a device whose handles lie within `n` uses only its first `n` handle registers.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The instruction neither creates, frees, grants, revokes nor widens authority, and starts or moves no
    context. -/
def Instr.keepsAuthority : Instr → Bool
  | .alloc .. | .free _ | .grant .. | .quarantine _ | .revoke _ | .protect .. | .spawn .. | .switchDomain _
  | .preempt _ => false
  | _ => true

/-- The instruction keeps authority except that it may start, force out or wait for contexts. -/
def Instr.keepsAuthorityButStarts : Instr → Bool
  | .spawn .. | .join _ | .preempt _ => true
  | i => Instr.keepsAuthority i

/-- The instruction keeps authority except that it may start, force out or wait for contexts and grant a
    handle on (a unit that gives back what it took). -/
def Instr.keepsAuthorityButHandsBack : Instr → Bool
  | .grant .. => true
  | i => Instr.keepsAuthorityButStarts i

/-- The instruction keeps authority except that it may change its domain. -/
def Instr.keepsAuthorityButSwitches : Instr → Bool
  | .switchDomain _ => true
  | i => Instr.keepsAuthority i

/-- The instruction keeps authority except that it may create a cell and share a handle. -/
def Instr.keepsAuthorityButSetsUp : Instr → Bool
  | .alloc .. | .allocS .. | .allocP .. | .share .. => true
  | i => Instr.keepsAuthority i

/-- The instruction talks to no outside party. -/
def Instr.quiet : Instr → Bool
  | .send .. | .ask _ | .take .. | .msgPayload .. => false
  | _ => true

/-- The handle registers an instruction uses. -/
def Instr.handles : Instr → List Reg
  | .alloc k .. => [k]
  | .allocS k .. => [k]
  | .allocP k .. => [k]
  | .free k => [k]
  | .load _ k .. => [k]
  | .store k .. => [k]
  | .rmw _ _ k .. => [k]
  | .grant k .. => [k]
  | .pick k _ => [k]
  | .quarantine k => [k]
  | .revoke k => [k]
  | .erase k => [k]
  | .persist k => [k]
  | .protect k => [k]
  | .crypto k .. => [k]
  | .wrap k _ => [k]
  | .ctEq _ a b => [a, b]
  | _ => []

/-- The instruction uses only handle registers below `n`. -/
def Instr.handlesWithin (n : Nat) (i : Instr) : Bool := (Instr.handles i).all fun k => decide (k < n)

/-- The address an instruction transfers control to, if it jumps or branches. -/
def Instr.target : Instr → Option Nat
  | .jump t => some t
  | .branch _ t => some t
  | _ => none

/-- The instruction puts a handle into handle register `k`. -/
def Instr.setsHandle (k : Reg) : Instr → Bool
  | .pick k' _ => decide (k' = k)
  | .alloc k' .. => decide (k' = k)
  | _ => false

/-- A property of every instruction together with its address, as one Boolean check over a list. -/
def allAt (is : List Instr) (p : Nat → Instr → Bool) : Bool :=
  (List.range is.length).all fun a => match is[a]? with
    | some i => p a i
    | none => true

/-- What `allAt` checks holds at every address of the list. -/
theorem allAt_spec {is : List Instr} {p : Nat → Instr → Bool} (h : allAt is p = true) {a : Nat} {i : Instr}
    (hi : is[a]? = some i) : p a i = true := by
  have hlt : a < is.length := (List.getElem?_eq_some_iff.mp hi).1
  have hm := List.all_eq_true.mp h a (List.mem_range.mpr hlt)
  simp only [hi] at hm
  exact hm

/-- A property every instruction of a list has, every instruction its code fetches has. -/
theorem ofList_all {is : List Instr} {entry : Ctx → Nat} {p : Instr → Bool} (h : is.all p = true)
    {a : Nat} {i : Instr} (hi : (Code.ofList is entry).instr a = some i) : p i = true :=
  List.all_eq_true.mp h i (List.mem_of_getElem? hi)

end Gabbro.Core.LibAB
