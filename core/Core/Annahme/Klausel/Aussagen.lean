/-
  File:      core/Core/Annahme/Klausel/Aussagen.lean
  Subject:   The pinned proposition-valued obligations of the clause language.

  Every obligation is a `Prop` with an `Aussage` name, proved from the coverage and decision
  theorems. The corresponding hash pins are appended in `Core/Waechter/PinTable.lean`.
-/
module

public import Core.Annahme.Klausel.Coverage

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel

/-- Each clause kind can be written as a formula that is accepted and as one that is refused. -/
def ClauseSyntaxAussage : Prop :=
  ∀ k : ClauseKind,
    (∃ φ : Formula, decide φ = .valid) ∧
    (∃ φ : Formula, ∃ e : Env, decide φ = .counterexample e)

/-- A formula decided valid holds on every assignment in its domain. -/
def ClauseSoundAussage : Prop :=
  ∀ φ : Formula, ∀ e : Env,
    e ∈ environments φ.sig → decide φ = .valid → Holds e φ

/-- Every returned counterexample is in the domain and falsifies the formula. -/
def ClauseCompleteAussage : Prop :=
  ∀ φ : Formula, ∀ e : Env,
    decide φ = .counterexample e → e ∈ environments φ.sig ∧ ¬ Holds e φ

/-- Deciding a written clause always yields a decision. -/
def ClauseDecisionAussage : Prop :=
  ∀ k : ClauseKind, ∀ φ : Formula, ∃ d : ClauseDecision, d = clauseDecision k φ

/-- The soundness premise bundle is jointly satisfiable. -/
def ClauseSatisfiableAussage : Prop :=
  ∃ φ : Formula, ∃ e : Env, e ∈ environments φ.sig ∧ Holds e φ

theorem clauseSyntax : ClauseSyntaxAussage := by
  intro k
  rcases clauseKind_refusable k with ⟨⟨φ, hφ⟩, ⟨ψ, e, he, _, _⟩⟩
  exact ⟨⟨φ, hφ⟩, ⟨ψ, e, he⟩⟩

theorem clauseSound : ClauseSoundAussage := by
  intro φ e he hv
  exact decide_sound φ hv e he

theorem clauseComplete : ClauseCompleteAussage := by
  intro φ e h
  exact decide_counterexample φ e h

theorem clauseDecides : ClauseDecisionAussage := by
  intro k φ
  exact ⟨clauseDecision k φ, rfl⟩

theorem clauseSatisfiable : ClauseSatisfiableAussage := by
  refine ⟨acceptedFormula, emptyEnv, ?_, accepted_holds⟩
  change emptyEnv ∈ environments ⟨[], []⟩
  rw [environments_empty]
  simp only [List.mem_singleton]

end Gabbro.Core.Annahme.Klausel
