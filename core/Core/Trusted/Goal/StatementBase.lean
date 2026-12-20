module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate

/-
  The skeleton of the goal model: the choice-run vocabulary the probabilistic legs read (`choiceRuns`,
  `TakenWhole`, `ProbOnly`). `GabbroGoal` is in `Goal.Statement`, `CodeModel.NonVacuous` in
  `Goal.StatementNonVacuous`; the legs are in `Goal.Legs` and `Goal.LegsS`.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A choice of a transient script that runs an instruction (a redirect runs none). -/
def choiceRuns : TChoice → Bool
  | .redirect _ => false
  | _ => true

/-- A transient run of `n` instructions took its whole script `sc`: every choice that runs an instruction ran
    one, and the script ends with such a choice, so no choice of it was squashed. -/
def TakenWhole (n : Nat) (sc : List TChoice) : Prop :=
  n = (sc.filter choiceRuns).length ∧ 0 < n ∧ sc.getLast?.any choiceRuns = true

/-- The declarations `d` declare probabilistic bounds of the kind `k` only: `0` bounds on ending, `1` ending
    almost surely, `2` bounds on the expected steps, `3` privacy bounds, `4` guessing bounds. -/
def ProbOnly (d : Decl) (k : Nat) : Prop :=
  (k ≠ 0 → d.ends = []) ∧ (k ≠ 1 → ∀ c, d.terminates c = false) ∧ (k ≠ 2 → ∀ c, d.expected c = none) ∧
    (k ≠ 3 → ∀ q, d.privacy q = none) ∧ (k ≠ 4 → ∀ q, d.guess q = none)


end Gabbro.Core.Goal
