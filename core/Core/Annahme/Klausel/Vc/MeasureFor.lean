/-
  File:      core/Core/Annahme/Klausel/Vc/MeasureFor.lean
  Subject:   Discharge of the related-pair measure premise for accepted loops.

  The universal interpretation premise of the measure bridge quantifies over arbitrary snapshots
  and has no non-vacuous instance once the loop head can hold. The snapshot relation of one loop
  iteration is carried as a premise instead; the loop's written verification condition supplies
  the descent and a singleton-domain clause discharges the interpretation. Both new premise
  bundles have proved inhabited instances.
-/
module

public import Core.Annahme.Klausel.Vc.Sound
public import Core.Annahme.Klausel.Vc.MeasureConcrete

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base
open Gabbro.Core.Base.Impl
open Gabbro.Core.Annahme.Klausel

/-- Descent is read off a satisfying assignment of the singleton-domain clause. -/
theorem measurePairMeaning (m n : Int) (e : Env) (h : Holds e (measurePairFormula m n)) :
    evalInt e (Term.intVar 0) > evalInt e (Term.intVar 1) := by
  by_cases hlt : evalInt e (Term.intVar 1) < evalInt e (Term.intVar 0)
  · exact hlt
  · exfalso
    have hf : holdsBool e (.ltF (Term.intVar 1) (Term.intVar 0)) = false := by
      simp only [holdsBool, decide_eq_false, hlt]
      rfl
    unfold Holds at h
    rw [measurePairFormula, hf] at h
    cases h

/-- The interpretation premise for the descent relation itself: the checker clause is the
    singleton-domain one, decided valid by the descent fact. -/
theorem measureInterpretPremiseFor_descent {scope : Scope}
    (condition : Expr scope .bool) (measure : Measure scope) :
    MeasureInterpretPremiseFor
      (fun before after => measureValue after measure < measureValue before measure)
      condition measure := by
  intro before after hdesc hcond
  have hdescInt : (measureValue after measure : Int) < (measureValue before measure : Int) := by
    exact_mod_cast hdesc
  refine ⟨measurePairFormula (measureValue before measure : Int) (measureValue after measure : Int),
    measurePair_accepted hdescInt, ?_, ?_⟩
  · exact measurePairMeaning _ _
  · exact iterationMeasurePremise_concrete condition measure before after hdesc hcond

/-- The snapshot relation of one loop iteration: the enclosing invariants at the head together
    with the deterministic body step. This is the wp step the generator writes. -/
def LoopIterationRelation {scope : Scope} {result : Option (Ty .value)} (functions : List BFunction)
    (invs : (l : LoopSite) → LoopInv l)
    (condition : Expr scope .bool) (measure : Measure scope)
    (body : BBraced result scope) (enclosing : List (EnclosingLoop scope)) :
    Umgebung scope → Umgebung scope → Prop :=
  fun before after =>
    EnclosingInv invs enclosing before ∧
    BodyRel functions condition measure body before after

/-- Every accepted loop discharges the related-pair interpretation: a related body step descends
    by the loop's verification condition, and the descent-relation premise applies. -/
theorem measureInterpretPremiseFor_of_accepted_loop
    {scope : Scope} {result : Option (Ty .value)} (functions : List BFunction)
    (condition : Expr scope .bool) (measure : Measure scope) (body : BBraced result scope)
    (invs : (l : LoopSite) → LoopInv l) (enclosing : List (EnclosingLoop scope))
    (entry : InvEntry invs ⟨.while condition measure body, enclosing⟩)
    (hvc : LoopVC functions invs ⟨.while condition measure body, enclosing⟩) :
    MeasureInterpretPremiseFor
      (LoopIterationRelation functions invs condition measure body enclosing)
      condition measure := by
  intro before after hrel hcond
  rcases hrel with ⟨hencl, hbody⟩
  have hdescent := (hvc before hencl (entry before hencl) hcond after hbody).2
  exact measureInterpretPremiseFor_descent condition measure before after hdescent hcond

/-- The premise bundle of the descent relation is jointly satisfiable: a written measure takes two
    successive values while the head holds. -/
def DescentPremiseAussage : Prop :=
  ∃ (scope : Scope) (condition : Expr scope .bool) (measure : Measure scope)
    (before after : Umgebung scope),
    exprBool before condition = true ∧
    measureValue after measure < measureValue before measure

theorem descentPremiseAussage_erfuellbar : DescentPremiseAussage := by
  let binding : Binding := ⟨Gabbro.Core.Base.Impl.witnessName, .int 0 2, true, false, false⟩
  let counter : Expr [binding] (.int 0 2) :=
    Expr.variable (Local.here : Local [binding] (.int 0 2)) (by trivial)
      Gabbro.Core.Base.Impl.witnessOrdinary
  let measure : Measure [binding] := ⟨0, 2, counter, by omega⟩
  let before : Umgebung [binding] :=
    Umgebung.erweitere leereUmgebung binding (⟨2, by omega, by omega⟩ : Zahl 0 2)
  let after : Umgebung [binding] :=
    Umgebung.erweitere leereUmgebung binding (⟨1, by omega, by omega⟩ : Zahl 0 2)
  refine ⟨[binding], Expr.trueLit, measure, before, after, ?_, ?_⟩
  · rfl
  · have hb : before (Local.here : Local [binding] (.int 0 2)) =
        (⟨2, by omega, by omega⟩ : Zahl 0 2) := by
      rfl
    have ha : after (Local.here : Local [binding] (.int 0 2)) =
        (⟨1, by omega, by omega⟩ : Zahl 0 2) := by
      rfl
    simp only [measureValue, measure, counter, Expr.wert, hb, ha]
    omega

/-- The related-pair interpretation premise bundle is jointly satisfiable with a concrete related
    pair, so no step is proved over contradictory premises. -/
def MeasureInterpretForPremiseAussage : Prop :=
  ∃ (scope : Scope) (R : Umgebung scope → Umgebung scope → Prop)
    (condition : Expr scope .bool) (measure : Measure scope)
    (before after : Umgebung scope),
    R before after ∧ exprBool before condition = true ∧
    MeasureInterpretPremiseFor R condition measure

theorem measureInterpretForPremiseAussage_erfuellbar : MeasureInterpretForPremiseAussage := by
  rcases descentPremiseAussage_erfuellbar with
    ⟨scope, condition, measure, before, after, hcond, hdesc⟩
  refine ⟨scope, (fun b a => measureValue a measure < measureValue b measure),
    condition, measure, before, after, hdesc, hcond, ?_⟩
  exact measureInterpretPremiseFor_descent condition measure

end Gabbro.Core.Annahme.Klausel.Vc
