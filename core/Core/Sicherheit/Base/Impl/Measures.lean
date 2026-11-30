module

public import Core.Sicherheit.Base.Impl.Sites
public import Core.Sicherheit.Base.Impl.Proofs
public import Core.Sicherheit.Base.Impl.Run
public import Core.Sicherheit.Base.Impl.Satisfiable
public import Core.Annahme.Klausel.Decision

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel

/-- The standalone descent condition over two environments. It is not a premise of the checked
    bundle: a loop's condition is the induction step of its written invariant instead. Kept as the
    interface to an accepted clause formula. -/
def MeasureVC {scope : Scope} (condition : Expr scope .bool) (measure : Measure scope) : Prop :=
  ∀ (before after : Umgebung scope),
    exprBool before condition = true →
    measureValue after measure < measureValue before measure

/-! The premise bundle of the checked core fragment is indexed by program point. A loop carries a
    written invariant and a written measure; its condition is the induction step, conditional on the
    invariant and on the invariants of the enclosing loops. Divisions and indirect targets are
    indexed by their occurrence, not by all environments or all table indices. -/

/-- The invariant assigned to one loop occurrence. -/
abbrev LoopInv (l : LoopSite) := Umgebung l.scope → Prop

/-- The environment of an enclosing loop at a site: shrink the site's environment by the recorded
    binder prefix. -/
def EnclosingLoop.envAt {scope : Scope} (e : EnclosingLoop scope) (env : Umgebung scope) :
    Umgebung e.loop.scope :=
  Umgebung.schrumpfe e.bs (transportEnv e.eq env)

/-- A site's environment satisfies every enclosing loop invariant. -/
def EnclosingInv (invs : (l : LoopSite) → LoopInv l) {scope : Scope}
    (enclosing : List (EnclosingLoop scope)) (env : Umgebung scope) : Prop :=
  ∀ e ∈ enclosing, invs e.loop (e.envAt env)

/-- One iteration of a written loop, from the loop head back to the next loop head. The relation is
    the deterministic small-step relation: the body is entered below a fresh loop frame and the run
    ends when that frame is at the head again. -/
def BodyRel {scope : Scope} {result : Option (Ty .value)}
    (functions : List BFunction) (condition : Expr scope .bool) (measure : Measure scope)
    (body : BBraced result scope) (env env' : Umgebung scope) : Prop :=
  match body with
  | .braces block =>
      let loopFrame : BFrame scope scope :=
        .loop condition measure body (measureValue env measure)
      ∃ (_final : BaseConfig), BaseSteps
        (mk env (BCont.cons (BFrame.block block)
          (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block))
            (BCont.cons loopFrame BCont.nil))) .running functions)
        (mk env' (BCont.cons loopFrame BCont.nil) .running functions)

/-- The invariant holds at loop entry under the enclosing invariants. -/
def InvEntry (invs : (l : LoopSite) → LoopInv l) (occ : LoopOccurrence) : Prop :=
  ∀ env, EnclosingInv invs occ.enclosing env → invs occ.loop env

/-- The remaining-iteration measure of a range frame at its head. Advancing the current index by one
    strictly lowers this measure. -/
def forLoopRemaining (stop current : Int) : Int := stop - current

/-- Whether a continuation holds a range frame with the given endpoint and current index. -/
def HasForLoopFrame (stop current : Int) : {scope : Scope} → BCont scope → Prop
  | _, .nil => False
  | _, .cons frame outer =>
      (match frame with
       | .forLoop _ _ _ stop' current' _ _ _ _ _ _ => stop' = stop ∧ current' = current
       | _ => False) ∨ HasForLoopFrame stop current outer

/-- The counter variant of a range loop. A step from a range frame at the head whose current index
    is inside the range produces a continuation holding the frame of the next index, with a strictly
    smaller remaining count. The condition is independent of the particular loop and its invariant;
    the generic frame step discharges it for every range frame. -/
def ForRangeCounterVC (functions : List BFunction) {scope : Scope} : Prop :=
  ∀ {result : Option (Ty .value)} (binding : Binding) (body : BBraced result (binding :: scope))
    (rlo rhi start stop current : Int)
    (typeEq : binding.type = .int rlo rhi) (startLower : rlo ≤ start)
    (stopUpper : stop ≤ rhi) (fromStart : start ≤ current)
    (env : Umgebung scope) (outerRest : BCont scope),
    current ≤ stop →
    ∃ next : BaseConfig,
      BaseStep (mk env (BCont.cons
        (BFrame.forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body)
        outerRest) .running functions) next ∧
      HasForLoopFrame stop (current + 1) next.rest ∧
      forLoopRemaining stop (current + 1) < forLoopRemaining stop current

/-- The verification condition of one loop occurrence. A `whileMeasure` loop must preserve its
    written invariant and strictly descend its written measure over one full iteration whose head
    condition holds. A `forRange` loop carries the counter variant: an iteration advances its index
    and strictly lowers the frame's remaining count. -/
def LoopVC (functions : List BFunction) (invs : (l : LoopSite) → LoopInv l)
    (occ : LoopOccurrence) : Prop :=
  match occ with
  | ⟨.while (scope := scope) condition measure body, enclosing⟩ =>
      let loop : LoopSite := .while condition measure body
      ∀ env : Umgebung scope, EnclosingInv invs enclosing env → invs loop env →
        exprBool env condition = true →
        ∀ env', BodyRel functions condition measure body env env' →
          invs loop env' ∧ measureValue env' measure < measureValue env measure
  | ⟨.forRange (scope := scope) name ordinary lo hi staticLo staticHi body, enclosing⟩ =>
      let loop : LoopSite := .forRange name ordinary lo hi staticLo staticHi body
      ∀ env : Umgebung scope, EnclosingInv invs enclosing env → invs loop env →
        ForRangeCounterVC (scope := scope) functions

/-- The target of an indirect call at this occurrence denotes a declared function. -/
def TargetVC (functions : List BFunction) (invs : (l : LoopSite) → LoopInv l)
    (site : IndirectCallSite) : Prop :=
  ∀ env : Umgebung site.scope, EnclosingInv invs site.enclosing env →
    (site.target.wert env).wert.toNat < functions.length

/-- No checked division has a zero divisor. The static `Divisor` witness discharges this for every
    environment, so the clause calculus carries no premise for it. -/
def DivisionVC (invs : (l : LoopSite) → LoopInv l) (site : DivisionSite) : Prop :=
  ∀ env : Umgebung site.scope, EnclosingInv invs site.enclosing env →
    exprDividesByZero env site.expression = false

/-- The named premise bundle: written break scopes and resolved direct calls are decidable local
    rules; the remaining three fields existentially quantify the invariant assignment supplied by
    the written clauses. No field is a datum of the checker. -/
def BCoreChecked (functions : List BFunction) : Prop :=
  ∃ invs : (l : LoopSite) → LoopInv l,
    (∀ fn ∈ functions, BBraced.breakLabelsOk [] fn.body = true) ∧
    (∀ fn ∈ functions, BBraced.callsResolved functions fn.body = true) ∧
    (∀ fn ∈ functions, ∀ occ ∈ BFunction.loopSites fn,
      InvEntry invs occ ∧ LoopVC functions invs occ) ∧
    (∀ fn ∈ functions, ∀ site ∈ BFunction.indirectSites fn, TargetVC functions invs site) ∧
    (∀ fn ∈ functions, ∀ site ∈ BFunction.divisionSites fn, DivisionVC invs site)

/- Every typed expression has a nonzero divisor at every runtime value. The `Divisor` witness at
   each division node proves its own right operand nonzero; the remaining nodes recurse. -/
mutual

theorem exprDividesByZero_false {scope : Scope} {ty : Ty .value} (env : Umgebung scope) :
    (e : Expr scope ty) → exprDividesByZero env e = false
  | .div left right nonzero => by
      simp only [exprDividesByZero]
      have hz : ((right.wert env).wert == 0) = false :=
        beq_eq_false_iff_ne.mpr (div_node_no_zero env right nonzero)
      simp only [hz, false_or, exprDividesByZero_false env left,
        exprDividesByZero_false env right, Bool.false_or]
  | .binary _ left right => by
      simp only [exprDividesByZero, exprDividesByZero_false env left,
        exprDividesByZero_false env right, Bool.false_or]
  | .neg operand | .not operand => by
      simp only [exprDividesByZero, exprDividesByZero_false env operand]
  | .compare _ left right | .logic _ left right => by
      simp only [exprDividesByZero, exprDividesByZero_false env left,
        exprDividesByZero_false env right, Bool.false_or]
  | .arrayValue items _ _ => by
      simp only [exprDividesByZero, itemsDividesByZero_false env items]
  | .arrayIndex base index _ _ => by
      simp only [exprDividesByZero, exprDividesByZero_false env base,
        exprDividesByZero_false env index, Bool.false_or]
  | .tupleValue first second tail => by
      simp only [exprDividesByZero, exprDividesByZero_false env first,
        exprDividesByZero_false env second, itemsDividesByZero_false env tail, Bool.false_or]
  | .tupleField base _ => by
      simp only [exprDividesByZero, exprDividesByZero_false env base]
  | .recordValue _ args _ _ => by
      simp only [exprDividesByZero, labeledDividesByZero_false env args]
  | .recordField base _ _ _ => by
      simp only [exprDividesByZero, exprDividesByZero_false env base]
  | .variantValue _ _ _ _ _ _ payload => by
      simp only [exprDividesByZero, caseDividesByZero_false env payload]
  | .textConcat left right | .substring left _ right => by
      simp only [exprDividesByZero, exprDividesByZero_false env left,
        exprDividesByZero_false env right, Bool.false_or]
  | .textIndex base offset => by
      simp only [exprDividesByZero, exprDividesByZero_false env base,
        exprDividesByZero_false env offset, Bool.false_or]
  | .textLength base => by
      simp only [exprDividesByZero, exprDividesByZero_false env base]
  | .lit _ | .trueLit | .falseLit | .negativeLit _ | .textLiteral _ => rfl
  | .variable _ _ _ | .optionIsSome _ _ _ => rfl

theorem itemsDividesByZero_false {scope : Scope} {types : List (Ty .value)}
    (env : Umgebung scope) : (items : ExprItems scope types) → itemsDividesByZero env items = false
  | .empty => rfl
  | .next head tail => by
      simp only [itemsDividesByZero, exprDividesByZero_false env head,
        itemsDividesByZero_false env tail, Bool.false_or]

theorem labeledDividesByZero_false {scope : Scope} {labels : List Identifier}
    {types : List (Ty .value)} (env : Umgebung scope) :
    (items : LabeledItems scope labels types) → labeledDividesByZero env items = false
  | .empty => rfl
  | .next _ head tail => by
      simp only [labeledDividesByZero, exprDividesByZero_false env head,
        labeledDividesByZero_false env tail, Bool.false_or]

theorem caseDividesByZero_false {scope : Scope} {ty : Option (Ty .value)}
    (env : Umgebung scope) : (payload : CasePayload scope ty) → caseDividesByZero env payload = false
  | .nullary _ => rfl
  | .value expression => exprDividesByZero_false env expression

end

/-- The division premise is discharged generically: no environment and no invariant can defeat the
    written divisor witness. -/
theorem divisionVC_all (invs : (l : LoopSite) → LoopInv l) (site : DivisionSite) :
    DivisionVC invs site := by
  intro env _h
  exact exprDividesByZero_false env site.expression

/-- The interface to the clause calculus. Acceptance gives soundness over the finite domain; the
    two remaining premises state what the formula means and how a pair of runtime environments is
    read as an assignment. -/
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

end
