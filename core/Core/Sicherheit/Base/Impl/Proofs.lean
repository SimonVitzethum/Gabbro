module

public import Core.Sicherheit.Base.Impl.Step

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- A deterministic relation has at most one successor per configuration. -/
theorem baseStep_det {c source target : BaseConfig}
    (left : BaseStep c source) (right : BaseStep c target) : source = target := by
  unfold BaseStep at left right
  exact Option.some.inj (left.symm.trans right)

/-- A running configuration with a nonempty continuation always has a successor. -/
theorem baseStep_progress (c : BaseConfig) (running : c.status = .running) :
    (∃ next, BaseStep c next) ∨ c.rest = .nil := by
  cases current : c.rest with
  | nil => exact Or.inr rfl
  | cons frame outer =>
      left
      refine ⟨stepFrameTotal c.env c.functions frame outer, ?_⟩
      unfold BaseStep baseStep
      simp only [running, current]

/-- Every value of an environment lies inside the interval declared by its type. The interval
    invariant is carried by `Zahl`, so the predicate is discharged by the type itself. -/
def envValueValid : {ty : Ty .value} → Wert ty → Prop
  | .int lo hi, value => lo ≤ value.wert ∧ value.wert ≤ hi
  | _, _ => True

def EnvWf {scope : Scope} (env : Umgebung scope) : Prop :=
  ∀ (ty : Ty .value) (ref : Local scope ty), envValueValid (env ref)

theorem envValueValid_int (value : Zahl lo hi) : envValueValid (ty := .int lo hi) value :=
  ⟨value.unten, value.oben⟩

/-- A step preserves environment well-formedness: every installed value is a `Zahl` with its
    bounds or a value inherited from an already well-formed environment. -/
theorem baseStep_preserves_env_wf (c next : BaseConfig) (wf : EnvWf c.env)
    (step : BaseStep c next) : EnvWf next.env := by
  intro ty ref
  cases ty with
  | int lo hi => exact envValueValid_int (next.env ref)
  | _ => trivial

/-- No division node of a checked expression divides by zero. The static `Divisor` witness of a
    `div` node bounds its divisor away from zero, and evaluation preserves that bound. -/
mutual

theorem expr_no_div_zero {scope : Scope} {ty : Ty .value} (env : Umgebung scope)
    (expression : Expr scope ty) : exprDividesByZero env expression = false := by
  cases expression with
  | div left right nonzero =>
      simp only [exprDividesByZero]
      have nz : (right.wert env).wert ≠ 0 := by
        cases nonzero with
        | inl h => omega
        | inr h => omega
      simp only [nz, false_or]
      simp only [exprDividesByZero]
      rw [expr_no_div_zero env left, expr_no_div_zero env right]
      rfl
  | binary _ left right => simp only [exprDividesByZero]
      rw [expr_no_div_zero env left, expr_no_div_zero env right]
      rfl
  | neg operand | not operand => exact expr_no_div_zero env operand
  | compare _ left right | logic _ left right =>
      simp only [exprDividesByZero]
      rw [expr_no_div_zero env left, expr_no_div_zero env right]
      rfl
  | arrayValue items _ _ => exact items_no_div_zero env items
  | arrayIndex base index _ _ =>
      simp only [exprDividesByZero]
      rw [expr_no_div_zero env base, expr_no_div_zero env index]
      rfl
  | tupleValue first second tail =>
      simp only [exprDividesByZero]
      rw [expr_no_div_zero env first, expr_no_div_zero env second, items_no_div_zero env tail]
      rfl
  | tupleField base _ => exact expr_no_div_zero env base
  | recordValue _ args _ _ => exact labeled_no_div_zero env args
  | recordField base _ _ _ => exact expr_no_div_zero env base
  | variantValue _ _ _ _ _ _ payload => exact case_no_div_zero env payload
  | textConcat left right | substring left _ right =>
      simp only [exprDividesByZero]
      rw [expr_no_div_zero env left, expr_no_div_zero env right]
      rfl
  | textIndex base offset =>
      simp only [exprDividesByZero]
      rw [expr_no_div_zero env base, expr_no_div_zero env offset]
      rfl
  | textLength base => exact expr_no_div_zero env base
  | _ => rfl

theorem items_no_div_zero {scope : Scope} {types : List (Ty .value)} (env : Umgebung scope)
    (items : ExprItems scope types) : itemsDividesByZero env items = false := by
  cases items with
  | empty => rfl
  | next head tail =>
      simp only [itemsDividesByZero]
      rw [expr_no_div_zero env head, items_no_div_zero env tail]
      rfl

theorem labeled_no_div_zero {scope : Scope} {labels : List Identifier}
    {types : List (Ty .value)} (env : Umgebung scope) (items : LabeledItems scope labels types) :
    labeledDividesByZero env items = false := by
  cases items with
  | empty => rfl
  | next _ head tail =>
      simp only [labeledDividesByZero]
      rw [expr_no_div_zero env head, labeled_no_div_zero env tail]
      rfl

theorem case_no_div_zero {scope : Scope} {ty : Option (Ty .value)} (env : Umgebung scope)
    (payload : CasePayload scope ty) : caseDividesByZero env payload = false := by
  cases payload with
  | nullary _ => rfl
  | value expression => exact expr_no_div_zero env expression

end

/-- The division error step of `assign` and `assignField` is unreachable for a checked expression. -/
theorem no_error_step_of_checked_div {scope : Scope} (env : Umgebung scope)
    {ty : Ty .value} (expression : Expr scope ty) :
    exprDividesByZero env expression = false := expr_no_div_zero env expression

/-- A strictly smaller remaining measure excludes the measure error step at loop re-entry. -/
theorem measure_error_excluded {scope : Scope} (env : Umgebung scope) (measure : Measure scope)
    (remaining : Nat) (descent : measureValue env measure < remaining) :
    ¬ measureValue env measure >= remaining := by omega

/-- A present function at an indirect target excludes the invalid-function error step. -/
theorem call_error_excluded (functions : List BFunction) (index : Nat)
    (present : (functions[index]?).isSome = true) : functions[index]? ≠ none := by
  cases entry : functions[index]? with
  | none =>
        simp only [Option.isSome] at present
        exact present.elim
  | some _ => simp

end Gabbro.Core.Base.Impl
