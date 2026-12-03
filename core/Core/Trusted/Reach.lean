module

public import Core.Trusted.Properties

/-
  Finite runs of a transition system, with and without the events they take, and the reference run a
  list of events stands for. Machine A and the composed systems use them.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Finite runs of a system. -/
inductive Reaches {Sys Ev : Type} (step : Sys → Option Ev → Sys → Prop) : Sys → Sys → Prop where
  | refl (s : Sys) : Reaches step s s
  | cons {s t u : Sys} (e : Option Ev) : step s e t → Reaches step t u → Reaches step s u

/-- Finite runs of a system together with the events they take, first event first. -/
inductive ReachesBy {Sys Ev : Type} (step : Sys → Option Ev → Sys → Prop) :
    Sys → List (Option Ev) → Sys → Prop where
  | refl (s : Sys) : ReachesBy step s [] s
  | cons {s t u : Sys} (e : Option Ev) {es : List (Option Ev)} :
      step s e t → ReachesBy step t es u → ReachesBy step s (e :: es) u

/-- The reference run that a list of system events stands for: its visible events, in order. -/
def emitted {Ev : Type} (emit : Option Ev → Option Step) (es : List (Option Ev)) : Run :=
  es.filterMap emit

end Gabbro.Core.Ref
