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

/-- Correctness and completeness of the decision for the finite domain: acceptance is exactly
    validity on the domain, every refusal witness lies in the domain and falsifies the formula, and
    a formula that is not valid on the domain is always refused. -/
def ClauseDecisionAussage : Prop :=
  ∀ k : ClauseKind, ∀ φ : Formula,
    (clauseDecision k φ = .accepted ↔ ∀ e ∈ environments φ.sig, Holds e φ) ∧
    (∀ e : Env, clauseDecision k φ = .refused ⟨k, e⟩ →
      e ∈ environments φ.sig ∧ ¬ Holds e φ) ∧
    (¬ (∀ e ∈ environments φ.sig, Holds e φ) →
      ∃ e : Env, clauseDecision k φ = .refused ⟨k, e⟩)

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
  constructor
  · constructor
    · intro haccept
      have hv : decide φ = .valid := by
        unfold clauseDecision at haccept
        cases hd : decide φ with
        | valid => rfl
        | counterexample e =>
            simp only [hd] at haccept
            cases haccept
      exact decide_sound φ hv
    · intro hall
      have hv : decide φ = .valid := by
        cases hd : decide φ with
        | valid => rfl
        | counterexample e =>
            have hcex := decide_counterexample φ e hd
            exact False.elim (hcex.2 (hall e hcex.1))
      unfold clauseDecision
      simp only [hv]
  · constructor
    · intro e href
      have hd : decide φ = .counterexample e := by
        unfold clauseDecision at href
        cases hdec : decide φ with
        | valid =>
            simp only [hdec] at href
            cases href
        | counterexample e0 =>
            simp only [hdec] at href
            cases href
            rfl
      exact decide_counterexample φ e hd
    · intro hnot
      have hnv : decide φ ≠ .valid := by
        intro hv
        apply hnot
        exact decide_sound φ hv
      obtain ⟨e, he⟩ := decide_not_valid_exists φ hnv
      refine ⟨e, ?_⟩
      unfold clauseDecision
      simp only [he]

theorem clauseSatisfiable : ClauseSatisfiableAussage := by
  refine ⟨acceptedFormula, testEnv, ?_, accepted_holds⟩
  simpa only [acceptedFormula, sharedSig] using testEnv_mem

end Gabbro.Core.Annahme.Klausel
