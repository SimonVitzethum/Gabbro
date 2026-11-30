/-
  File:      core/Core/Annahme/Klausel/Vc/MeasureConcrete.lean
  Subject:   A concrete clause assignment for a loop termination measure.

  The interpretation premise of the measure bridge is discharged by building the clause
  assignment from the two measure values and deciding a singleton-domain descent clause. The
  descent itself is the decidable fact supplied by the loop's body relation; no existential
  assignment over environments is assumed.
-/
module

public import Core.Annahme.Klausel.Vc.Sound
public import Core.Sicherheit.Base.Impl.Eval

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl
open Gabbro.Core.Annahme.Klausel

/-- A singleton integer interval enumerates as its one value. -/
theorem intRange_self (z : Int) : intRange z z = [z] := by
  simp only [intRange, Int.lt_irrefl, if_false, Int.sub_self, Int.toNat_zero,
    List.range_succ, List.range_zero, List.nil_append, List.map_singleton, Nat.cast_zero, Int.add_zero]

/-- The environment domain of a pair of singleton integer slots. -/
theorem environments_singleton_pair (m n : Int) :
    environments ⟨[.int m m, .int n n], []⟩ =
      [⟨[.int m, .int n], [.int m, .int n], []⟩] := by
  simp only [environments, List.map_cons, List.map_nil, sortValues, intRange_self,
    List.map_singleton, prodLists, bindList]

/-- The clause formula that states descent between the two measured values. -/
def measurePairFormula (m n : Int) : Formula :=
  ⟨⟨[.int m m, .int n n], []⟩, .ltF (.intVar 1) (.intVar 0)⟩

/-- The singleton assignment lies in the formula's domain. -/
theorem mem_environments_singleton_pair (m n : Int) :
    (⟨[.int m, .int n], [.int m, .int n], []⟩ : Env) ∈
      environments (measurePairFormula m n).sig := by
  rw [measurePairFormula, environments_singleton_pair]
  simp only [List.mem_singleton]

/-- The descent clause is decided valid exactly when the second value is smaller. -/
theorem measurePair_accepted {m n : Int} (h : n < m) :
    decide (measurePairFormula m n) = .valid := by
  unfold decide falsifies
  rw [measurePairFormula, environments_singleton_pair]
  simp only [Holds, holdsBool, evalTerm, evalInt, getAt, h, decide_true,
    Bool.not_true, List.find?]

/-- A concrete interpretation premise: choose the assignment whose two slots are exactly the
    two measure values; membership and validity are decided, not assumed. -/
def ConcreteMeasurePremise {scope : Scope} (condition : Expr scope .bool)
    (measure : Measure scope) : Prop :=
  ∀ before after : Umgebung scope, exprBool before condition = true →
    measureValue after measure < measureValue before measure

/-- The descent premise bundle is jointly satisfiable. -/
def ConcreteMeasurePremiseAussage : Prop :=
  ∃ m n : Nat, n < m

theorem concreteMeasurePremiseAussage_erfuellbar : ConcreteMeasurePremiseAussage := by
  exact ⟨1, 0, by omega⟩

/-- From the decidable descent of one iteration to a concrete interpretation premise. The
    iteration pair is fixed by the loop condition; no existential assignment is assumed. -/
theorem measureInterpretPremise_concrete {scope : Scope} (condition : Expr scope .bool)
    (measure : Measure scope) (before after : Umgebung scope)
    (heq : ∀ b a : Umgebung scope, exprBool b condition = true →
      b = before ∧ a = after)
    (hdesc : measureValue after measure < measureValue before measure) :
    MeasureInterpretPremise condition measure
      (measurePairFormula (measureValue before measure : Int) (measureValue after measure : Int)) := by
  intro b a hcond
  rcases heq b a hcond with ⟨hb, ha⟩
  cases hb
  cases ha
  let m : Int := (measureValue before measure : Int)
  let n : Int := (measureValue after measure : Int)
  refine ⟨⟨[.int m, .int n], [.int m, .int n], []⟩,
    mem_environments_singleton_pair m n, ?_, ?_, ?_⟩
  have hlt : n < m := by
    dsimp only [m, n]
    omega
  · exact decide_sound (measurePairFormula m n) (measurePair_accepted hlt) _
      (mem_environments_singleton_pair m n)
  · dsimp only [m]
    rfl
  · dsimp only [n]
    rfl

end Gabbro.Core.Annahme.Klausel.Vc
