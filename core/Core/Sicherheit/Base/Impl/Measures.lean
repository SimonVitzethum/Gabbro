module

public import Core.Sicherheit.Base.Impl.Checked
public import Core.Sicherheit.Base.Impl.Proofs
public import Core.Annahme.Klausel.Decision

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel

/-! The named premise bundle of the checked core fragment. Two of its fields are decided by
    syntactic local rules (`breakScoped`, `callsResolved`), two are runtime facts about the
    environment and the function table (`divisorSafe`, `targetSafe`), and one is a verification
    condition over environments (`measureDescends`). Nothing here is a witness and nothing is
    checked at run time. -/

/-- A loop's descent verification condition: whenever the loop head is entered and one full
    iteration has run, the measure at the next head is strictly smaller. -/
def MeasureVC {scope : Scope} (condition : Expr scope .bool) (measure : Measure scope) : Prop :=
  ∀ (before after : Umgebung scope),
    exprBool before condition = true →
    measureValue after measure < measureValue before measure

/-- The facts the checker decides about a function table. The two syntactic fields are proved by
    the walks of `Checked`; the measure field is delivered later by the clause calculus (M5). -/
structure BCoreChecked (functions : List BFunction) : Prop where
  /-- Every written break stands below a matching label (decidable local rule). -/
  breakScoped : ∀ fn ∈ functions, BBraced.breakLabelsOk [] fn.body = true
  /-- Every direct call names a declared function with fitting parameter types (decidable). -/
  callsResolved : ∀ fn ∈ functions, BBraced.callsResolved functions fn.body = true
  /-- Every loop's measure strictly descends (verification condition). -/
  measureDescends : ∀ {scope : Scope} (condition : Expr scope .bool) (measure : Measure scope),
    MeasureVC condition measure
  /-- No checked expression divides by zero in the current environment. -/
  divisorSafe : ∀ {scope : Scope} (env : Umgebung scope) (ty : Ty .value) (e : Expr scope ty),
    exprDividesByZero env e = false
  /-- Every indirect target index denotes a function of the table. -/
  targetSafe : ∀ n : Nat, (functions[n]?).isSome = true

/-- A continuation carries the marks of its enclosing labelled loops. The list records the labels
    still in scope; every other frame is transparent. -/
inductive BreakMarks : {scope : Scope} → List Identifier → BCont scope → Prop where
  | nil {scope : Scope} : BreakMarks (scope := scope) [] .nil
  | mark {scope : Scope} (label : Identifier) (env : Umgebung scope)
      {labels : List Identifier} {outer : BCont scope} (rest : BreakMarks labels outer) :
      BreakMarks (label :: labels) (BCont.cons (BFrame.breakMark label env) outer)
  | skip {outer inner : Scope} (frame : BFrame outer inner) (cont : BCont outer)
      {labels : List Identifier} (rest : BreakMarks labels cont) :
      BreakMarks labels (BCont.cons frame cont)

/-- A break whose label is in the carried list finds its mark. -/
theorem seekBreak_of_breakMarks {scope : Scope} (label : Identifier) (functions : List BFunction)
    {labels : List Identifier} {cont : BCont scope} (marks : BreakMarks labels cont)
    (inScope : labels.any (fun enclosing => enclosing.val == label.val) = true) :
    (seekBreak label functions cont).isSome = true := by
  induction marks with
  | nil =>
      simp only [List.any_nil] at inScope
      cases inScope
  | mark found env rest ih =>
      by_cases same : (found.val == label.val) = true
      · simp only [seekBreak, if_pos same, Option.isSome]
      · simp only [List.any_cons, same, Bool.false_or] at inScope
        simp only [seekBreak, same]
        exact ih inScope
  | skip frame cont rest ih =>
      cases frame with
      | breakMark found env =>
          by_cases same : (found.val == label.val) = true
          · simp only [seekBreak, if_pos same, Option.isSome]
          · simp only [seekBreak, if_neg same]
            exact ih inScope
      | block current => simp only [seekBreak]; exact ih inScope
      | braced bindings identity => simp only [seekBreak]; exact ih inScope
      | loop condition measure body remaining => simp only [seekBreak]; exact ih inScope
      | forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
          simp only [seekBreak]; exact ih inScope
      | foreverLoop body => simp only [seekBreak]; exact ih inScope
      | callReturnVoid callerEnv callerRest => simp only [seekBreak]; exact ih inScope
      | callReturnBind callerEnv binding restBlock outerRest =>
          simp only [seekBreak]; exact ih inScope

/-- Each error-producing guard of the core step relation is excluded by the checker facts. -/
structure CoreErrorFree (c : BaseConfig) : Prop where
  /-- No checked expression has a zero divisor. -/
  divisor : ∀ (ty : Ty .value) (e : Expr c.scope ty), exprDividesByZero c.env e = false
  /-- No indirect target is missing. -/
  indirect : ∀ n : Nat, c.functions[n]? ≠ none
  /-- A loop whose head condition holds descends strictly after one iteration. -/
  measure : ∀ {scope : Scope} (condition : Expr scope .bool) (measure : Measure scope)
      (before after : Umgebung scope) (remaining : Nat),
      exprBool before condition = true → remaining = measureValue before measure →
      measureValue after measure < remaining
  /-- A break in a continuation carrying its label finds a mark. -/
  breakMarkFound : ∀ {scope : Scope} (label : Identifier) {labels : List Identifier} {cont : BCont scope},
      BreakMarks labels cont → labels.any (fun enclosing => enclosing.val == label.val) = true →
      (seekBreak label c.functions cont).isSome = true
  /-- Every direct call of every declared function resolves in the table. -/
  calls : ∀ fn ∈ c.functions, BBraced.callsResolved c.functions fn.body = true
  /-- Every break of every declared function stands below a matching label. -/
  breaksScoped : ∀ fn ∈ c.functions, BBraced.breakLabelsOk [] fn.body = true

/-- From the named premise bundle to the exclusion of every error step. No assumption beyond
    `BCoreChecked` is needed: the two syntactic fields are decided, the measure field is a VC, and
    the break field is discharged against the continuation invariant carried in `CoreErrorFree`. -/
theorem no_error_step_of_checked (c : BaseConfig) (checked : BCoreChecked c.functions) :
    CoreErrorFree c where
  divisor := fun ty e => checked.divisorSafe c.env ty e
  indirect := fun n missing => call_error_excluded c.functions n (checked.targetSafe n) missing
  measure := by
    intro scope condition measure before after remaining headCond remainingEq
    have descent := checked.measureDescends condition measure before after headCond
    rw [remainingEq]
    exact descent
  breakMarkFound := by
    intro scope label labels cont marks inScope
    exact seekBreak_of_breakMarks label c.functions marks inScope
  calls := checked.callsResolved
  breaksScoped := checked.breakScoped

/-- The interface to the clause calculus. Acceptance gives soundness: the formula holds on every
    assignment in its finite domain. The remaining two premises state what the formula means and
    how a pair of runtime environments is read as an assignment. They are the vocabulary bridge;
    the clause language itself carries no `Umgebung`, so the bridge cannot be proved inside it. -/
theorem MeasureVC_of_clauseAccepted {scope : Scope} (condition : Expr scope .bool)
    (measure : Measure scope) (φ : Formula) (accepted : decide φ = .valid)
    (meaning : ∀ e : Env, Holds e φ →
      evalInt e (Term.intVar 0) > evalInt e (Term.intVar 1))
    (interpret : ∀ (before after : Umgebung scope), exprBool before condition = true →
      ∃ e : Env, e ∈ environments φ.sig ∧ Holds e φ ∧
        evalInt e (Term.intVar 0) = (measureValue before measure : Int) ∧
        evalInt e (Term.intVar 1) = (measureValue after measure : Int)) :
    MeasureVC condition measure := by
  intro before after headCond
  obtain ⟨e, inDomain, holds, beforeEq, afterEq⟩ := interpret before after headCond
  have sound : Holds e φ := decide_sound φ accepted e inDomain
  have descent := meaning e sound
  rw [beforeEq, afterEq] at descent
  omega

end Gabbro.Core.Base.Impl
