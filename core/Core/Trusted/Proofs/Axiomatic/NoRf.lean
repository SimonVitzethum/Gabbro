module

public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Axiomatic.IndepA.Owed
public import Core.Trusted.Proofs.Axiomatic.Flow

/-
  Executions whose accesses name no write they read from satisfy `ReadsFromReal` trivially. Most
  constructions of the independence and occurrence proofs are such executions; this module lets them
  discharge the guarantee by one Boolean check over their event list.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

variable {dur0 : Option (Nat × Nat)}

/-- The event is not an access that names the write it reads from. -/
def Ev.noRf : Ev → Bool
  | .access _ e _ _ => e.rf.isNone
  | _ => true

/-- If no access of `x` names a write, reads-from is real. -/
theorem readsFromReal_of_noRf {x : Execution} (h : ∀ j ev, x.event j = some ev → ev.noRf = true) :
    ReadsFromReal x := by
  intro j hh e a d i hj hrf
  have hn := h j _ hj
  simp only [Ev.noRf, hrf, Option.isNone_some, Bool.false_eq_true] at hn

/-- An event-list run without reads-from has real reads-from. -/
theorem readsFromReal_ofList (evs : List Ev) (dom0 : Nat → Nat) (h : evs.all Ev.noRf = true) :
    ReadsFromReal (Execution.ofList evs dom0 dur0) :=
  readsFromReal_of_noRf fun _ ev hj => List.all_eq_true.mp h ev (List.mem_of_getElem? hj)

end Gabbro.Core.Axiomatic
