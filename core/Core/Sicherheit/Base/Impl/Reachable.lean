module

public import Core.Sicherheit.Base.Impl.CheckedSat

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Reachability of a base configuration and the error-freedom statement for reachable
    configurations. A reachable configuration carries the unit's function table; the checked facts
    for that table then decide every error guard at its own program point. -/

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

/-- The start configuration of a function with an empty parameter scope. A unit whose first
    function takes parameters has no start of this form. -/
def startFromFunction (functions : List BFunction) (fn : BFunction) : Option BaseConfig :=
  if h : fn.parameters.reverse = [] then
    let body : BBraced fn.result [] := by simpa [h] using fn.body
    match body with
    | .braces block =>
        some (mk leereUmgebung
          (BCont.cons (BFrame.block block)
            (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block))
              BCont.nil))
          .running functions)
  else none

/-- The start configuration of a unit, taken from its first declared function. -/
def BaseUnit.start (P : BaseUnit) : Option BaseConfig :=
  match P.functions with
  | [] => none
  | fn :: _ => startFromFunction P.functions fn

/-- A configuration reached from a unit's start by zero or more deterministic steps. The table
    equality is part of the notion: a configuration of a run of `P` carries `P`'s table. -/
def Reachable (P : BaseUnit) (c : BaseConfig) : Prop :=
  c.functions = P.functions ∧ ∃ start, start.functions = P.functions ∧ BaseSteps start c

/-- A reachable configuration carries the unit's table. -/
theorem functions_of_reachable {P : BaseUnit} {c : BaseConfig} (h : Reachable P c) :
    c.functions = P.functions := h.1

/-- The invariant written for the loop frame at the head, when there is one. The frame's own
    environment is the one the loop invariant is written over. -/
def ActiveLoopsInv (invs : (l : LoopSite) → LoopInv l) (c : BaseConfig) : Prop :=
  match c.rest with
  | .nil => True
  | .cons frame _ =>
      match frame with
      | BFrame.loop (scope := sc) condition measure body _remaining =>
          ∃ e : c.scope = sc, invs (.while condition measure body) (transportEnv e c.env)
      | .forLoop _ _ _ _ _ _ _ _ _ _ _body => True
      | _ => True

/-- Error freedom of a configuration: the checked facts for its table and its environment. Every
    field is a proposition about the configuration, never a witness or a run-time check. -/
def CoreErrorFree (c : BaseConfig) : Prop :=
  ∃ invs : (l : LoopSite) → LoopInv l,
    (∀ fn ∈ c.functions, BBraced.breakLabelsOk [] fn.body = true) ∧
    (∀ fn ∈ c.functions, BBraced.callsResolved c.functions fn.body = true) ∧
    (∀ (ty : Ty .value) (e : Expr c.scope ty), exprDividesByZero c.env e = false) ∧
    (∀ fn ∈ c.functions, ∀ occ ∈ BFunction.loopSites fn, LoopVC c.functions invs occ) ∧
    (∀ fn ∈ c.functions, ∀ site ∈ BFunction.indirectSites fn, TargetVC c.functions invs site) ∧
    (∀ fn ∈ c.functions, ∀ site ∈ BFunction.divisionSites fn, DivisionVC invs site) ∧
    (∀ {scope : Scope} (label : Identifier) {labels : List Identifier} {cont : BCont scope},
      BreakMarks labels cont → labels.any (fun enclosing => enclosing.val == label.val) = true →
        (seekBreak label c.functions cont).isSome = true)

/-- A break whose label is carried by the continuation finds its mark. -/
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

/-- The checked bundle excludes every core error guard of a reachable configuration. Reachability
    transfers the unit's checked table to the configuration; the per-site conditions then decide
    each guard at its own program point. -/
theorem no_error_step_of_checked (P : BaseUnit) (c : BaseConfig)
    (reach : Reachable P c) (checked : BCoreChecked P.functions) : CoreErrorFree c := by
  have hfun := functions_of_reachable reach
  rcases checked with ⟨invs, hbreak, hcalls, hloops, htargets, hdivs⟩
  refine ⟨invs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fn hmem
    rw [hfun] at hmem
    exact hbreak fn hmem
  · intro fn hmem
    rw [hfun]
    rw [hfun] at hmem
    exact hcalls fn hmem
  · intro ty e
    exact exprDividesByZero_false c.env e
  · intro fn hmem occ hocc
    rw [hfun]
    rw [hfun] at hmem
    exact (hloops fn hmem occ hocc).2
  · intro fn hmem site hsite
    rw [hfun]
    rw [hfun] at hmem
    exact htargets fn hmem site hsite
  · intro fn hmem site hsite
    rw [hfun] at hmem
    exact hdivs fn hmem site hsite
  · intro scope label labels cont marks inScope
    exact seekBreak_of_breakMarks label c.functions marks inScope

/-- The indexed premise bundle is jointly satisfiable; the error-freedom theorem is not vacuous. -/
theorem BCoreChecked_erfuellbar : ∃ functions : List BFunction, BCoreChecked functions :=
  ⟨satFunctions, BCoreChecked_satisfiable⟩

end Gabbro.Core.Base.Impl

end
