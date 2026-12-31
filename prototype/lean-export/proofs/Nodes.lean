import Source
import Prog.desk
/-!
# What a call that writes places may not do

Lean gives a place its new value behind the call. So nothing that the call writes may say where one of the places is.
-/
namespace Source
open Spec Prog

mutual
/-- A tree and all that are in it, as they stand in the words. -/
def nodes : Tree → List Tree
  | .node r v ks => .node r v ks :: nodesOf ks
def nodesOf : List Tree → List Tree
  | [] => []
  | t :: ts => nodes t ++ nodesOf ts
end

/-- The variables that trees name. -/
def variablesOf (ts : List Tree) : List Name := (nodesOf ts).filterMap fun | .node r v _ => if r = source.VARIABLE then some v else none

/-- The places that a call writes. -/
def lentOf (as : List Arg) : List Spot := as.filterMap fun | .value _ => none | .lent p => some p

/-- The place that gets the value of a call. -/
def Target.spots : Target → List Spot
  | .to p => [p]
  | _ => []

/-- The way into a place that a call writes, or that gets its value, names no variable that is written then; and what is
lent as a whole is lent once. -/
structure Separate (T : desk.Tables) (t : Target) (as : List Arg) : Prop where
  ways : ∀ p ∈ t.spots ++ lentOf as, ∀ x ∈ variablesOf (p.ways.map fun w => w.step.tree), ∀ q ∈ t.spots ++ lentOf as,
    desk.same T q.name x = false
  once : ∀ A B C p q, as = A ++ .lent p :: B ++ .lent q :: C →
    (p.ways = [] → desk.same T q.name p.name = false) ∧ (q.ways = [] → desk.same T p.name q.name = false)

end Source
