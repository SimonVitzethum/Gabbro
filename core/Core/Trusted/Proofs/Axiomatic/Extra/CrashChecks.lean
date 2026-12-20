module

public import Core.Trusted.Proofs.Axiomatic.Extra.Checks

/- Checks of an event list that give the crash scoping leg of B. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
variable {evs : List Ev} {dom : Ctx → Nat} {outside : Ctx → Bool}

/-- No crash after the first event. -/
def crashesFirst (evs : List Ev) : Bool := (evs.drop 1).all fun e => match e with
  | .crash => false
  | .crashWarm => false
  | _ => true

theorem crashScoped_of (h : crashesFirst evs = true)
    (hfwd : ∀ i j, Hb (Execution.ofList evs dom) i j → i < j) :
    CrashScoped (Execution.ofList evs dom) outside none := by
  refine ⟨fun i e c hh _ _ _ a size owner label kind purpose _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ hd => by cases hd⟩
  rintro ⟨k, hk, h1, _⟩
  have hak := hfwd a k h1
  rcases hk with hk | hk
  · have hk' : (evs.drop 1)[k - 1]? = some .crash := by
      rw [List.getElem?_drop, show 1 + (k - 1) = k by omega]
      exact hk
    have := List.all_eq_true.mp h _ (List.mem_of_getElem? hk')
    cases this
  · have hk' : (evs.drop 1)[k - 1]? = some .crashWarm := by
      rw [List.getElem?_drop, show 1 + (k - 1) = k by omega]
      exact hk
    have := List.all_eq_true.mp h _ (List.mem_of_getElem? hk')
    cases this

/-- No crash. -/
def noCrash (evs : List Ev) : Bool := evs.all fun e => match e with
  | .crash => false
  | .crashWarm => false
  | _ => true

theorem crashScoped_noCrash (h : noCrash evs = true) :
    CrashScoped (Execution.ofList evs dom) outside none := by
  refine ⟨fun i e c hh _ _ _ a size owner label kind purpose _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ hd => by cases hd⟩
  rintro ⟨k, hk, _, _⟩
  rcases hk with hk | hk <;> have := List.all_eq_true.mp h _ (mem_of_event hk) <;> cases this

end Gabbro.Core.Axiomatic
