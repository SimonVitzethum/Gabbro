module

public import Core.Trusted.Axiomatic.OfEvents

/-
  A run without requirements keeps every order obligation, a run without a crash is crash consistent, and a
  run without a lock acquisition keeps mutual exclusion.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

variable {dur0 : Option (Nat × Nat)}

/-- The event is a requirement. -/
def Ev.isRequire : Ev → Bool
  | .require .. => true
  | _ => false

/-- An event list without requirements keeps every order obligation. -/
theorem required_ofList (evs : List Ev) (dom0 : Ref.Ctx → Nat) (h : (evs.all fun e => !e.isRequire) = true) :
    Required (Execution.ofList evs dom0 dur0) := by
  intro i c p hi
  have hmem : Ev.require c p ∈ evs := List.mem_of_getElem? hi
  have hall := List.all_eq_true.mp h _ hmem
  cases hall

/-- The event is a crash. -/
def Ev.isCrash : Ev → Bool
  | .crash => true
  | .crashWarm => true
  | _ => false

/-- An event list without a crash is crash consistent. -/
theorem crash_ofList {r : (Nat → Nat) → Bool} (evs : List Ev) (dom0 : Ref.Ctx → Nat) (h : (evs.all fun e => !e.isCrash) = true) :
    CrashConsistent (Execution.ofList evs dom0 dur0) r true := by
  intro i hi
  rcases hi with hi | hi
  · have hmem : Ev.crash ∈ evs := List.mem_of_getElem? hi
    have hall := List.all_eq_true.mp h _ hmem
    cases hall
  · have hmem : Ev.crashWarm ∈ evs := List.mem_of_getElem? hi
    have hall := List.all_eq_true.mp h _ hmem
    cases hall

/-- In an event list without a crash no crash lies between two events. -/
theorem noCrashBetween_ofList {evs : List Ev} {dom0 : Ref.Ctx → Nat} (h : (evs.all fun e => !e.isCrash) = true)
    {a b : Nat} : ¬ (Execution.ofList evs dom0 dur0).CrashBetween a b := by
  rintro ⟨k, hk, _, _⟩
  rcases hk with hk | hk
  · have hall := List.all_eq_true.mp h _ (List.mem_of_getElem? hk)
    cases hall
  · have hall := List.all_eq_true.mp h _ (List.mem_of_getElem? hk)
    cases hall

/-- The event acquires a lock. -/
def Ev.isAcquire : Ev → Bool
  | .lockAcquire .. => true
  | _ => false

/-- An event list without a lock acquisition keeps mutual exclusion. -/
theorem exclusive_ofList (evs : List Ev) (dom0 : Ref.Ctx → Nat) (h : (evs.all fun e => !e.isAcquire) = true) :
    LockExclusive (Execution.ofList evs dom0 dur0) := by
  intro i j c c' l r r' hi
  have hmem : Ev.lockAcquire c l r ∈ evs := List.mem_of_getElem? hi
  have hall := List.all_eq_true.mp h _ hmem
  cases hall

/-- The event is a comparison. -/
def Ev.isCtEq : Ev → Bool
  | .ctEq .. => true
  | _ => false

/-- An event list without a comparison keeps spatial safety of comparisons. -/
theorem spatialCompare_ofList (evs : List Ev) (dom0 : Ref.Ctx → Nat) (h : (evs.all fun e => !e.isCtEq) = true) :
    SpatialCompare (Execution.ofList evs dom0 dur0) := by
  intro i c a b d fa fb told hi
  have hmem : Ev.ctEq c a b d fa fb told ∈ evs := List.mem_of_getElem? hi
  have hall := List.all_eq_true.mp h _ hmem
  cases hall

end Gabbro.Core.Axiomatic
