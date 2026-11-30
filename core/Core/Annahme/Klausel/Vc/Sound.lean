/-
  File:      core/Core/Annahme/Klausel/Vc/Sound.lean
  Subject:   Soundness of the generated verification conditions.

  A valid condition holds on every assignment of its finite domain (by the proved completeness of
  the clause decision procedure). The generator therefore produces no condition that can be trusted
  on one assignment and fail on another. The machine-level link is made with the named premise of
  the core fragment: a descent condition accepted as a clause gives `MeasureVC`, and the already
  proved `no_error_step_of_checked` excludes the measure and divisor error steps.
-/
module

public import Core.Annahme.Klausel.Vc.Wp
public import Core.Sicherheit.Base.Impl.Reachable

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Ast
open Gabbro.Core.Base
open Gabbro.Core.Base.Impl
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel

/-- Every valid condition holds on every assignment of its finite domain. -/
theorem vc_sound_holds (vcs : VCList) (hv : VCsValid vcs) (vc : VC) (mem : vc ∈ vcs)
    (env : Env) (inDomain : env ∈ environments vc.formula.sig) : Holds env vc.formula := by
  exact Gabbro.Core.Annahme.Klausel.decide_sound vc.formula (hv vc mem) env inDomain

/-- Clause-level soundness of the generator: all conditions of a generated list hold on their
    domains. This is the part of the guarantee that lives entirely inside the decidable language. -/
theorem wp_sound (ctx : SpecEnv) {result : Option (Ty .value)} {before after : Scope}
    (stmt : BStmt result before after) (post : Formula) (vcs : VCList)
    (gen : Gabbro.Core.Annahme.Klausel.Vc.wp ctx stmt post = some vcs) (hv : VCsValid vcs) :
    ∀ vc ∈ vcs, ∀ env ∈ environments vc.formula.sig, Holds env vc.formula := by
  intro vc mem env inDomain
  exact vc_sound_holds vcs hv vc mem env inDomain

/-- The formula that states strict descent between two bounded integer slots. -/
def measureVCFormula (lo hi : Int) : Formula :=
  ⟨⟨[.int lo hi, .int lo hi], []⟩, .ltF (.intVar 1) (.intVar 0)⟩

/-- The meaning premise of the measure bridge: a satisfying assignment of the descent formula
    indeed makes the first slot larger than the second. -/
theorem measureMeaning (lo hi : Int) (e : Env) (h : Holds e (measureVCFormula lo hi)) :
    evalInt e (Term.intVar 0) > evalInt e (Term.intVar 1) := by
  by_cases hlt : evalInt e (Term.intVar 1) < evalInt e (Term.intVar 0)
  · exact hlt
  · exfalso
    have hf : holdsBool e (.ltF (Term.intVar 1) (Term.intVar 0)) = false := by
      simp only [holdsBool, decide_eq_false, hlt]
      rfl
    unfold Holds at h
    rw [measureVCFormula] at h
    rw [hf] at h
    cases h

/-- The interpretation premise of the measure bridge, stated as an explicit obligation. It is the
    point where a pair of Base snapshots is read as a clause assignment; supplying it generally is
    the remaining step of the bridge. -/
def MeasureInterpretPremise {scope : Scope} (condition : Expr scope .bool)
    (measure : Measure scope) (φ : Formula) : Prop :=
  ∀ before after : Umgebung scope, exprBool before condition = true →
    ∃ e : Env, e ∈ environments φ.sig ∧ Holds e φ ∧
      evalInt e (Term.intVar 0) = (measureValue before measure : Int) ∧
      evalInt e (Term.intVar 1) = (measureValue after measure : Int)

/-- From an accepted descent clause and its interpretation, the machine-level measure condition
    follows. This is the core fragment's named bridge, connected to the clause calculus. -/
theorem measureVC_of_accepted_clause {scope : Scope} (condition : Expr scope .bool)
    (measure : Measure scope)
    (accepted : Gabbro.Core.Annahme.Klausel.decide
      (measureVCFormula measure.lo measure.hi) = Decision.valid)
    (interpret : MeasureInterpretPremise condition measure
      (measureVCFormula measure.lo measure.hi)) :
    MeasureVC condition measure := by
  exact MeasureVC_of_clauseAccepted condition measure (measureVCFormula measure.lo measure.hi)
    accepted (measureMeaning measure.lo measure.hi) interpret

/-- The measure bridge as a pin-worthy obligation: checker acceptance of the written descent
    clause and its interpretation give the machine-level measure condition. -/
def MeasureVCAussage : Prop :=
  ∀ {scope : Scope} (condition : Expr scope .bool) (measure : Measure scope),
    decide (measureVCFormula measure.lo measure.hi) = Decision.valid →
    MeasureInterpretPremise condition measure (measureVCFormula measure.lo measure.hi) →
    MeasureVC condition measure

/-- From checker acceptance and the named interpretation premise to the measure condition. -/
theorem MeasureVC_of_accepted_clause : MeasureVCAussage := by
  intro scope condition measure accepted interpret
  exact measureVC_of_accepted_clause condition measure accepted interpret

/-- The checked bundle as a pin-worthy obligation: the invariant assignment is supplied by the
    written clauses, and the syntactic rules are checker decisions. -/
def CheckedFromFieldsAussage : Prop :=
  ∀ (functions : List BFunction),
    ∀ (invs : (l : LoopSite) → LoopInv l),
    (∀ fn ∈ functions, BBraced.breakLabelsOk [] fn.body = true) →
    (∀ fn ∈ functions, BBraced.callsResolved functions fn.body = true) →
    (∀ fn ∈ functions, ∀ occ ∈ BFunction.loopSites fn,
      InvEntry invs occ ∧ LoopVC functions invs occ) →
    (∀ fn ∈ functions, ∀ site ∈ BFunction.indirectSites fn,
      TargetVC functions invs site) →
    (∀ fn ∈ functions, ∀ site ∈ BFunction.divisionSites fn,
      DivisionVC invs site) →
    BCoreChecked functions

/-- The bridge to the new existential `BCoreChecked`: assemble the bundle from its fields. -/
theorem checkedFromFields : CheckedFromFieldsAussage := by
  intro functions invs hbreak hcalls hloops htargets hdivs
  exact coreChecked_of_fields functions invs hbreak hcalls hloops htargets hdivs

/-- Assemble the checked core bundle from the written clause assignment and the program-point
    conditions. Divisor safety is discharged generically by the static divisor witness. -/
theorem coreChecked_of_fields (functions : List BFunction)
    (invs : (l : LoopSite) → LoopInv l)
    (breakScoped : ∀ fn ∈ functions, BBraced.breakLabelsOk [] fn.body = true)
    (callsResolved : ∀ fn ∈ functions, BBraced.callsResolved functions fn.body = true)
    (loopVCs : ∀ fn ∈ functions, ∀ occ ∈ BFunction.loopSites fn,
      InvEntry invs occ ∧ LoopVC functions invs occ)
    (targetVCs : ∀ fn ∈ functions, ∀ site ∈ BFunction.indirectSites fn,
      TargetVC functions invs site)
    (divisionVCs : ∀ fn ∈ functions, ∀ site ∈ BFunction.divisionSites fn,
      DivisionVC invs site) :
    BCoreChecked functions :=
  ⟨invs, breakScoped, callsResolved, loopVCs, targetVCs, divisionVCs⟩

/-- A program whose clauses are accepted and whose checked bundle is assembled takes no core error
    step. This is the connection to the machine semantics of the core fragment. -/
theorem no_error_of_checked (P : BaseUnit) (c : BaseConfig) (reach : Reachable P c)
    (checked : BCoreChecked P.functions) : CoreErrorFree c :=
  no_error_step_of_checked P c reach checked

end Gabbro.Core.Annahme.Klausel.Vc
