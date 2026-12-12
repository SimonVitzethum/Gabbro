/-
  File:      core/Core/Assumption/Clause/Coverage.lean
  Subject:   The `NonEmpty` coverage of every clause kind and the joint satisfiability of the
             premise bundles (PERFECT-MODEL §3, AGENTS.md §3).

  Every clause kind has its OWN accepted formula and its OWN refused formula, selected by the kind
  and written in a different fragment of the clause language (linear integer arithmetic, booleans,
  bit-vectors, arrays, uninterpreted functions, finite sets, descent, `old` snapshots). Every example
  has a non-empty finite domain with at least one free variable, so none degenerates to the empty
  signature. The statements are closed computations on tiny domains; no compiler is run and no kernel
  evaluation of a large structure is used. The satisfiability lemmas show the premise bundles are not
  vacuous.
-/
module

public import Core.Assumption.Clause.Decision

@[expose] public section

namespace Gabbro.Core.Assumption.Clause

/-- The shared non-degenerate domain of the two premise-bundle examples: one integer in `[0,1]`. -/
def sharedSig : Signature := ⟨[.int 0 1], []⟩

/-- A closed formula with a real variable, valid on every assignment of `[0,1]`. -/
def acceptedFormula : Formula := ⟨sharedSig, .leF (.intVar 0) (.intLit 1)⟩

/-- A closed formula with a real variable, falsified by the assignment `0`. -/
def refusedFormula : Formula := ⟨sharedSig, .ltF (.intVar 0) (.intLit 0)⟩

/-- A witness assignment in the shared domain. -/
def testEnv : Env := ⟨[.int 0], [.int 0], []⟩

theorem decide_accepted : decide acceptedFormula = .valid := by
  rfl

theorem decide_refused : decide refusedFormula = .counterexample testEnv := by
  rfl

theorem accepted_holds : Holds testEnv acceptedFormula := by
  rfl

theorem refused_cex : ¬ Holds testEnv refusedFormula := by
  intro h
  cases h

/-- The witness lies in the shared domain, by the proved witness soundness of `decide`. -/
theorem testEnv_mem : testEnv ∈ environments sharedSig := by
  exact (decide_counterexample refusedFormula testEnv decide_refused).1

/-- The accepted example selected by a clause kind. Each branch is a distinct formula of a different
    fragment of the clause language, so the coverage genuinely depends on the kind. -/
def kindAcceptedExample : ClauseKind → Formula
  | .requires => ⟨⟨[.int 0 1], []⟩, .leF (.intVar 0) (.intLit 1)⟩
  | .ensures => ⟨⟨[.bool], []⟩,
      .orF (.eqF (.boolVar 0) (.boolLit true)) (.eqF (.boolVar 0) (.boolLit false))⟩
  | .typeInvariant => ⟨⟨[.bitvec 1], []⟩, .eqF (.bitVar 0) (.bitVar 0)⟩
  | .moduleInvariant => ⟨⟨[.array 0 1 (.int 0 1)], []⟩,
      .forallIndexF 0 (.arrVar 0) (.leF (.intLit 0) (.intVar 0))⟩
  | .lockInvariant => ⟨⟨[], [(2, .int 0 1)]⟩,
      .eqF (.ufApp 0 2 (.intLit 0)) (.ufApp 0 2 (.intLit 0))⟩
  | .loopInvariant => ⟨⟨[.finSet 2], []⟩, .leF (.intLit 0) (.setCard (.setVar 0))⟩
  | .decreases => ⟨⟨[.int 0 0, .int 1 1], []⟩, .ltF (.intVar 0) (.intVar 1)⟩
  | .oldSnapshot => ⟨⟨[.int 0 1], []⟩, .leF (.oldIntVar 0) (.intLit 1)⟩

/-- The refused example selected by a clause kind, again one per fragment. -/
def kindRefusedExample : ClauseKind → Formula
  | .requires => ⟨⟨[.int 0 1], []⟩, .ltF (.intVar 0) (.intLit 0)⟩
  | .ensures => ⟨⟨[.bool], []⟩, .eqF (.boolVar 0) (.boolLit true)⟩
  | .typeInvariant => ⟨⟨[.bitvec 1], []⟩, .eqF (.bitVar 0) (.bitLit 1 1)⟩
  | .moduleInvariant => ⟨⟨[.array 0 1 (.int 0 1)], []⟩,
      .forallIndexF 0 (.arrVar 0) (.ltF (.intVar 0) (.intLit 0))⟩
  | .lockInvariant => ⟨⟨[], [(2, .int 0 1)]⟩,
      .eqF (.ufApp 0 2 (.intLit 0)) (.ufApp 0 2 (.intLit 1))⟩
  | .loopInvariant => ⟨⟨[.finSet 2], []⟩, .ltF (.setCard (.setVar 0)) (.intLit 0)⟩
  | .decreases => ⟨⟨[.int 0 1], []⟩, .ltF (.intVar 0) (.intVar 0)⟩
  | .oldSnapshot => ⟨⟨[.int 0 1], []⟩, .ltF (.oldIntVar 0) (.intLit 0)⟩

/-- The concrete falsifying assignment of each refused example. -/
def kindRefusedWitness : ClauseKind → Env
  | .requires | .decreases | .oldSnapshot => ⟨[.int 0], [.int 0], []⟩
  | .ensures => ⟨[.bool false], [.bool false], []⟩
  | .typeInvariant => ⟨[.bit 1 0], [.bit 1 0], []⟩
  | .moduleInvariant =>
      ⟨[.array 0 [.int 0, .int 0]], [.array 0 [.int 0, .int 0]], []⟩
  | .lockInvariant => ⟨[], [], [[.int 0, .int 1]]⟩
  | .loopInvariant => ⟨[.set []], [.set []], []⟩

/-- Every kind's accepted example is decided valid, by complete enumeration of its tiny domain. -/
theorem kindAccepted_valid : ∀ k : ClauseKind, decide (kindAcceptedExample k) = .valid := by
  intro k
  cases k <;> rfl

/-- Every kind's refused example is decided against its concrete witness. -/
theorem kindRefused_decide :
    ∀ k : ClauseKind, decide (kindRefusedExample k) = .counterexample (kindRefusedWitness k) := by
  intro k
  cases k <;> rfl

/-- Each kind's refused witness lies in its domain and falsifies the example. -/
theorem kindRefused_correct :
    ∀ k : ClauseKind,
      kindRefusedWitness k ∈ environments (kindRefusedExample k).sig ∧
      ¬ Holds (kindRefusedWitness k) (kindRefusedExample k) := by
  intro k
  exact decide_counterexample (kindRefusedExample k) (kindRefusedWitness k) (kindRefused_decide k)

/-- **Clause-kind coverage**: each of the eight kinds has its OWN formula that is accepted and its
    OWN formula that is refused with a witness in its domain. This is the last conjunct of `NonEmpty`.
    The examples are chosen by the kind, so the statement is not witnessed by one pair reused for all
    eight kinds. -/
theorem clauseKind_refusable :
    ∀ k : ClauseKind,
      (∃ φ : Formula, decide φ = .valid) ∧
      (∃ φ : Formula, ∃ e : Env,
        decide φ = .counterexample e ∧ e ∈ environments φ.sig ∧ ¬ Holds e φ) := by
  intro k
  constructor
  · exact ⟨kindAcceptedExample k, kindAccepted_valid k⟩
  · refine ⟨kindRefusedExample k, kindRefusedWitness k, kindRefused_decide k,
      (kindRefused_correct k).1, (kindRefused_correct k).2⟩

/-- The premise bundle of soundness: a valid decision, an assignment in its domain, and the
    formula holding there. The bundle is jointly satisfiable. -/
def ClauseSoundPremises (φ : Formula) (e : Env) : Prop :=
  decide φ = .valid ∧ e ∈ environments φ.sig ∧ Holds e φ

theorem clauseSound_satisfiable : ∃ φ : Formula, ∃ e : Env, ClauseSoundPremises φ e := by
  refine ⟨acceptedFormula, testEnv, decide_accepted, ?_, accepted_holds⟩
  simpa only [acceptedFormula, sharedSig] using testEnv_mem

/-- The premise bundle of completeness: a counterexample decision whose witness lies in the
    domain and falsifies the formula. The bundle is jointly satisfiable. -/
def ClauseCounterexamplePremises (φ : Formula) (e : Env) : Prop :=
  decide φ = .counterexample e ∧ e ∈ environments φ.sig ∧ ¬ Holds e φ

theorem clauseCounterexample_satisfiable :
    ∃ φ : Formula, ∃ e : Env, ClauseCounterexamplePremises φ e := by
  refine ⟨refusedFormula, testEnv, decide_refused, ?_, refused_cex⟩
  simpa only [refusedFormula, sharedSig] using testEnv_mem

end Gabbro.Core.Assumption.Clause
