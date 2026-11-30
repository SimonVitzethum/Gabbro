/-
  File:      core/Core/Annahme/Klausel/Vc/Sound.lean
  Subject:   Soundness of the generated verification conditions.

  A valid condition holds on every assignment of its finite domain (by the proved completeness of
  the clause decision procedure). This is a clause-language fact only. The machine-level link for
  the descent condition is made with the named premise of the core fragment: a descent condition
  accepted as a clause gives `MeasureVC`, and the already proved `no_error_step_of_checked` excludes
  the measure and divisor error steps. There is deliberately no claim here that validity of a `wp`
  condition list implies a property of a program run; that weakest-precondition link is open (see the
  note on `valid_vcs_hold_on_domains`).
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

/-- Every condition of a valid list holds on every assignment of its finite domain. This is a fact
    entirely inside the decidable clause language and holds for any list of valid conditions, whether
    or not the list was produced by `wp`. It is NOT a machine-level soundness statement: no theorem
    here derives from `wp ctx stmt post = some vcs` and `VCsValid vcs` a property of a run of `stmt`
    (that needs a weakest-precondition semantics over `Umgebung`/`exprBool` connecting `Holds` to
    the machine state), nor a `BCoreChecked` / `ContGood` / `CoreErrorFree` fact. That VC soundness
    over the implementation is an open obligation, not something this theorem claims. -/
theorem valid_vcs_hold_on_domains (vcs : VCList) (hv : VCsValid vcs) :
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

/-- The interpretation premise of the measure bridge, kept as an auxiliary concept. It quantifies
    over arbitrary `after` snapshots and so has no non-vacuous instance once the loop head can hold;
    `MeasureInterpretPremiseFor` carries the snapshot relation instead. -/
def MeasureInterpretPremise {scope : Scope} (condition : Expr scope .bool)
    (measure : Measure scope) (φ : Formula) : Prop :=
  ∀ before after : Umgebung scope, exprBool before condition = true →
    ∃ e : Env, e ∈ environments φ.sig ∧ Holds e φ ∧
      evalInt e (Term.intVar 0) = (measureValue before measure : Int) ∧
      evalInt e (Term.intVar 1) = (measureValue after measure : Int)

/-- The old universal premise has no instance once the head condition can hold: choosing the same
    snapshot twice makes both slots equal while the descent clause demands strict descent. -/
theorem measureInterpretPremise_unsatisfiable {scope : Scope}
    (condition : Expr scope .bool) (measure : Measure scope) (before : Umgebung scope)
    (hcond : exprBool before condition = true) :
    ¬ MeasureInterpretPremise condition measure (measureVCFormula measure.lo measure.hi) := by
  intro interpret
  obtain ⟨e, indomain, holds, h0, h1⟩ := interpret before before hcond
  have descent := measureMeaning measure.lo measure.hi e holds
  rw [h0, h1] at descent
  omega

/-- The machine-level descent restricted to snapshots related by `R` and a true loop head. -/
def MeasureVCFor {scope : Scope} (R : Umgebung scope → Umgebung scope → Prop)
    (condition : Expr scope .bool) (measure : Measure scope) : Prop :=
  ∀ before after : Umgebung scope, R before after → exprBool before condition = true →
    measureValue after measure < measureValue before measure

/-- The interpretation premise with the snapshot relation as a premise. Per related pair the
    checker supplies a finite clause decided valid, its descent meaning and an assignment whose two
    slots are the two measure values. -/
def MeasureInterpretPremiseFor {scope : Scope} (R : Umgebung scope → Umgebung scope → Prop)
    (condition : Expr scope .bool) (measure : Measure scope) : Prop :=
  ∀ before after : Umgebung scope, R before after → exprBool before condition = true →
    ∃ φ : Formula, decide φ = Decision.valid ∧
      (∀ e : Env, Holds e φ →
        evalInt e (Term.intVar 0) > evalInt e (Term.intVar 1)) ∧
      ∃ e : Env, e ∈ environments φ.sig ∧ Holds e φ ∧
        evalInt e (Term.intVar 0) = (measureValue before measure : Int) ∧
        evalInt e (Term.intVar 1) = (measureValue after measure : Int)

/-- From the interpreted clause of a related pair to machine-level descent on that pair. -/
theorem measureVCFor_of_accepted_clause {scope : Scope}
    (R : Umgebung scope → Umgebung scope → Prop)
    (condition : Expr scope .bool) (measure : Measure scope)
    (interpret : MeasureInterpretPremiseFor R condition measure) :
    MeasureVCFor R condition measure := by
  intro before after hrel hcond
  obtain ⟨φ, haccepted, hmeaning, e, indomain, holds, h0, h1⟩ :=
    interpret before after hrel hcond
  have descent := hmeaning e holds
  rw [h0, h1] at descent
  omega

/-- The measure bridge as a pin-worthy obligation: the related-pair interpretation of written
    clauses gives the machine-level descent on related snapshots. -/
def MeasureVCAussage : Prop :=
  ∀ {scope : Scope} (R : Umgebung scope → Umgebung scope → Prop)
    (condition : Expr scope .bool) (measure : Measure scope),
    MeasureInterpretPremiseFor R condition measure →
    MeasureVCFor R condition measure

/-- From the named related-pair interpretation premise to the measure condition. -/
theorem MeasureVC_of_accepted_clause : MeasureVCAussage := by
  intro scope R condition measure interpret
  exact measureVCFor_of_accepted_clause R condition measure interpret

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
  exact ⟨invs, hbreak, hcalls, hloops, htargets, hdivs⟩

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
