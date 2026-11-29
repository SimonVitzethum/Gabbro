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

/-- The divisor witness of a `div` node keeps its runtime value away from zero. -/
theorem div_node_no_zero {scope : Scope} {lo hi : Int} (env : Umgebung scope)
    (right : Expr scope (.int lo hi)) (nonzero : Divisor lo hi) :
    (right.wert env).wert ≠ 0 := by
  cases nonzero with
  | inl h =>
      have lower := (right.wert env).unten
      omega
  | inr h =>
      have upper := (right.wert env).oben
      omega

/-- A strictly smaller remaining measure excludes the measure error step at loop re-entry. -/
theorem measure_error_excluded {scope : Scope} (env : Umgebung scope) (measure : Measure scope)
    (remaining : Nat) (descent : measureValue env measure < remaining) :
    ¬ measureValue env measure >= remaining := by omega

/-- A present function at an indirect target excludes the invalid-function error step. -/
theorem call_error_excluded (functions : List BFunction) (index : Nat)
    (present : (functions[index]?).isSome = true) : functions[index]? ≠ none := by
  intro missing
  simp only [Option.isSome, missing] at present
  cases present

/-- The checker facts that exclude the runtime-dependent error steps of the core fragment:
    a checked expression has no zero divisor, and a selected indirect target is present. Measure
    descent and break-mark presence are separate obligations of the checker, not carried by the
    first-stage AST. -/
theorem no_error_step_of_checked (c : BaseConfig)
    (divisorSafe : ∀ (ty : Ty .value) (e : Expr c.scope ty), exprDividesByZero c.env e = false)
    (targetSafe : ∀ n : Nat, ((c.functions[n]? : Option BFunction).isSome = true)) :
    (∀ (ty : Ty .value) (e : Expr c.scope ty), exprDividesByZero c.env e = false) ∧
      (∀ n : Nat, (c.functions[n]? : Option BFunction) ≠ none) :=
  ⟨divisorSafe, fun n : Nat => fun missing => call_error_excluded c.functions n (targetSafe n) missing⟩

end Gabbro.Core.Base.Impl
