import Means
/-!
# What the Lean definitions say

`Defines` reads a declaration, `DefinesGroup` functions that call each other: the first text is their common function
`tie'`, which gives all of them for a number of calls inside each other, the others take theirs out of it.
-/
namespace Means
open Spec Prog

section
variable {K V : Type} [DecidableEq K] (I : Sem K V) (key : Int → K)

def child (n : Nat) (t : Tree) : Tree := (kids t)[n]?.getD (.node 0 0 [])
/-- `_root_.Prog.«module».«name»`, also where it is declared. -/
def pathOf (t : Tree) : K × K := (key (valueOf t), key (valueOf (child 0 t)))
/-- The names of the parameters, with types or without. -/
def paramsOf (t : Tree) : List K := (kids t).map fun p => key (valueOf (if rowOf p = pattern.PARAMETER then child 0 p else p))

/-- Functions by their full names. -/
def outer : (K × K) ⊕ K → List V → V × List V
  | .inl p => I.call p
  | .inr _ => fun _ => (I.unit, [])
/-- And by the names that a tuple gives to them. -/
def inner (names : List K) (fs : List (List V → V × List V)) : (K × K) ⊕ K → List V → V × List V
  | .inl p => I.call p
  | .inr k => ((names.zip fs).lookup k).getD fun _ => (I.unit, [])

open pattern in
/-- The definition holds for the reading `I`. -/
def Defines (t : Tree) : Prop :=
  if rowOf t = FUNCTION then ∀ vs, I.call (pathOf key (child 0 t)) vs = bodyOf I key (outer I) (paramsOf key (child 1 t)) (child 3 t) vs
  else if rowOf t = CONSTANT then I.const (pathOf key (child 0 t)) = val I key (outer I) (fun _ => I.unit) (child 2 t)
  else True

/-- `tie'`: for no calls inside each other something, for one more all of them, whose calls are those before. -/
def Ties (t : Tree) (T : Nat → List (List V → V × List V)) : Prop :=
  (T 0).length = (kids (child 4 t)).length ∧ ∀ n, T (n + 1) = (kids (child 4 t)).map fun d =>
    bodyOf I key (inner I (paramsOf key (child 3 t)) (T n)) (paramsOf key (child 0 d)) (child 1 d)

/-- One of the tuple: `.2` goes on, `.1` takes. -/
def position (t : Tree) : Nat := (kids t).countP fun s => decide (rowOf s = pattern.SECOND)

/-- `def f … := (tie' (m.toNat + 1)).2.1 …` -/
def Takes (T : Nat → List (List V → V × List V)) (t : Tree) : Prop :=
  ∀ vs, I.call (pathOf key (child 0 t)) vs =
    ((T ((I.toInt (val I key (outer I) (Store.sets I.unit (fun _ => I.unit) ((paramsOf key (child 1 t)).map .named) vs) (child 5 t))).toNat + 1))[
      position (child 6 t)]?.getD fun _ => (I.unit, [])) vs

def DefinesGroup : List Tree → Prop
  | t :: ts => ∃ T, Ties I key t T ∧ ∀ d ∈ ts, Takes I key T d
  | [] => True
end
end Means
