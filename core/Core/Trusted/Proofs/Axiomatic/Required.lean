module

public import Core.Trusted.Axiomatic.OfEvents

/-
  A run without requirements keeps every order obligation.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

/-- The event is a requirement. -/
def Ev.isRequire : Ev → Bool
  | .require .. => true
  | _ => false

/-- An event list without requirements keeps every order obligation. -/
theorem required_ofList (evs : List Ev) (dom0 : Ref.Ctx → Nat) (h : (evs.all fun e => !e.isRequire) = true) :
    Required (Execution.ofList evs dom0) := by
  intro i c p hi
  have hmem : Ev.require c p ∈ evs := List.mem_of_getElem? hi
  have hall := List.all_eq_true.mp h _ hmem
  cases hall

end Gabbro.Core.Axiomatic
