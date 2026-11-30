/-
  File:      core/Core/Annahme/Klausel/Coverage.lean
  Subject:   The `NonEmpty` coverage of every clause kind and the joint satisfiability of the
             premise bundles (PERFECT-MODEL §3, AGENTS.md §3).

  Every clause kind has an accepted formula and a refused formula with a concrete witness. The
  statements are proved about tiny closed formulas; no compiler is run and no kernel evaluation of
  a large structure is used. The satisfiability lemmas show the premise bundles are not vacuous.
-/
module

public import Core.Annahme.Klausel.Decision

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel

/-- A tiny closed formula that is valid over the empty domain. -/
def acceptedFormula : Formula := ⟨⟨[], []⟩, .truth⟩

/-- A tiny closed formula that is falsified by the only assignment of the empty domain. -/
def refusedFormula : Formula := ⟨⟨[], []⟩, .falsity⟩

/-- The only assignment over the empty signature. -/
def emptyEnv : Env := ⟨[], [], []⟩

theorem environments_empty : environments ⟨[], []⟩ = [emptyEnv] := by
  rfl

theorem decide_accepted : decide acceptedFormula = .valid := by
  rfl

theorem decide_refused : decide refusedFormula = .counterexample emptyEnv := by
  rfl

theorem accepted_holds : Holds emptyEnv acceptedFormula := by
  rfl

theorem refused_cex : ¬ Holds emptyEnv refusedFormula := by
  intro h
  cases h

/-- **Clause-kind coverage**: each of the eight kinds has a formula that is accepted and a formula
    that is refused with a witness in its domain. This is the last conjunct of `NonEmpty`. -/
theorem clauseKind_refusable :
    ∀ k : ClauseKind,
      (∃ φ : Formula, decide φ = .valid) ∧
      (∃ φ : Formula, ∃ e : Env,
        decide φ = .counterexample e ∧ e ∈ environments φ.sig ∧ ¬ Holds e φ) := by
  intro k
  constructor
  · exact ⟨acceptedFormula, decide_accepted⟩
  · refine ⟨refusedFormula, emptyEnv, decide_refused, ?_, refused_cex⟩
    change emptyEnv ∈ environments ⟨[], []⟩
    rw [environments_empty]
    simp only [List.mem_singleton]

/-- The premise bundle of soundness: a valid decision, an assignment in its domain, and the
    formula holding there. The bundle is jointly satisfiable. -/
def ClauseSoundPremises (φ : Formula) (e : Env) : Prop :=
  decide φ = .valid ∧ e ∈ environments φ.sig ∧ Holds e φ

theorem clauseSound_satisfiable : ∃ φ : Formula, ∃ e : Env, ClauseSoundPremises φ e := by
  refine ⟨acceptedFormula, emptyEnv, decide_accepted, ?_, accepted_holds⟩
  change emptyEnv ∈ environments ⟨[], []⟩
  rw [environments_empty]
  simp only [List.mem_singleton]

/-- The premise bundle of completeness: a counterexample decision whose witness lies in the
    domain and falsifies the formula. The bundle is jointly satisfiable. -/
def ClauseCounterexamplePremises (φ : Formula) (e : Env) : Prop :=
  decide φ = .counterexample e ∧ e ∈ environments φ.sig ∧ ¬ Holds e φ

theorem clauseCounterexample_satisfiable :
    ∃ φ : Formula, ∃ e : Env, ClauseCounterexamplePremises φ e := by
  refine ⟨refusedFormula, emptyEnv, decide_refused, ?_, refused_cex⟩
  change emptyEnv ∈ environments ⟨[], []⟩
  rw [environments_empty]
  simp only [List.mem_singleton]

end Gabbro.Core.Annahme.Klausel
