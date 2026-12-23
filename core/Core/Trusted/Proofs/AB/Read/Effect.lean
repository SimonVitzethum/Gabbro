module

public import Core.Trusted.Reading
public import Core.Trusted.Axiomatic.FlowB
public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Decl.StepEffect

/-
  The two machines name the same effect and the same contribution to the memory shape: the event a step of A is read as
  has the effect class of the step and adds the label the step adds. One case per step, so a step one of the two tables
  forgets is found here.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

theorem readStep_effect (s : State) (evs : List Ev) (r : Step) : (readStep s evs r).effect = r.effect := by
  cases r <;> rfl

theorem readStep_shapeContrib (s : State) (evs : List Ev) (r : Step) :
    (readStep s evs r).shapeContrib = r.shapeContrib := by
  cases r <;> rfl

end Gabbro.Core.AB
