/-
  File:      core/Core/Assumption/Clause/Decision.lean
  Subject:   The complete decision procedure for one written clause, with its soundness and
             completeness theorems (PERFECT-MODEL §2.1).

  `decide` walks the complete finite domain of a formula and returns one falsifying assignment or
  `valid`. Soundness and completeness are proved from three elementary facts about `List.find?`;
  no witness is produced by running a compiler.
-/
module

public import Core.Assumption.Clause.Semantics

@[expose] public section

namespace Gabbro.Core.Assumption.Clause

/-- The Boolean predicate `decide` searches for: the assignment falsifies the formula. -/
def falsifies (φ : Formula) (e : Env) : Bool := !(holdsBool e φ.body)

/-- Decide a closed formula over its finite domain. -/
def decide (φ : Formula) : Decision :=
  match List.find? (falsifies φ) (environments φ.sig) with
  | none => .valid
  | some e => .counterexample e

/-- Decide one written clause: valid clauses are accepted, falsified clauses are refused with the
    clause kind and the concrete falsifying assignment. -/
def clauseDecision (kind : ClauseKind) (φ : Formula) : ClauseDecision :=
  match decide φ with
  | .valid => .accepted
  | .counterexample e => .refused ⟨kind, e⟩

theorem findNone_all {α : Type} (p : α → Bool) :
    ∀ l : List α, List.find? p l = none → ∀ a ∈ l, p a = false := by
  intro l
  induction l with
  | nil =>
      intro h a ha
      cases ha
  | cons x xs ih =>
      intro h a ha
      have hxf : p x = false := by
        cases hpx : p x with
        | false => rfl
        | true =>
            simp only [hpx, List.find?] at h
            cases h
      simp only [List.find?, hxf] at h
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hxf
      · exact ih h a ha

theorem findSome_mem {α : Type} (p : α → Bool) :
    ∀ l a, List.find? p l = some a → a ∈ l := by
  intro l
  induction l with
  | nil =>
      intro a h
      simp only [List.find?] at h
      cases h
  | cons x xs ih =>
      intro a h
      cases hpx : p x with
      | false =>
          simp only [List.find?, hpx] at h
          simp only [List.mem_cons]
          right
          exact ih a h
      | true =>
          simp only [List.find?, hpx] at h
          cases h
          simp only [List.mem_cons]
          left
          trivial

theorem findSome_prop {α : Type} (p : α → Bool) :
    ∀ l a, List.find? p l = some a → p a = true := by
  intro l
  induction l with
  | nil =>
      intro a h
      simp only [List.find?] at h
      cases h
  | cons x xs ih =>
      intro a h
      cases hpx : p x with
      | false =>
          simp only [List.find?, hpx] at h
          exact ih a h
      | true =>
          simp only [List.find?, hpx] at h
          cases h
          exact hpx

/-- **Soundness**: a formula decided valid holds on every assignment in its domain. -/
theorem decide_sound (φ : Formula) (h : decide φ = .valid) :
    ∀ env, env ∈ environments φ.sig → Holds env φ := by
  unfold decide at h
  generalize hf : List.find? (falsifies φ) (environments φ.sig) = fo at h
  cases fo with
  | none =>
      intro env henv
      have hp : falsifies φ env = false :=
        findNone_all (falsifies φ) (environments φ.sig) hf env henv
      unfold falsifies at hp
      cases hb : holdsBool env φ.body with
      | false =>
          simp only [hb, Bool.not_false] at hp
          cases hp
      | true => exact hb
  | some e =>
      cases h

/-- **Completeness, witness soundness**: a returned counterexample lies in the domain and
    falsifies the formula. -/
theorem decide_counterexample (φ : Formula) (e : Env) (h : decide φ = .counterexample e) :
    e ∈ environments φ.sig ∧ ¬ Holds e φ := by
  unfold decide at h
  generalize hf : List.find? (falsifies φ) (environments φ.sig) = fo at h
  cases fo with
  | none =>
      cases h
  | some e0 =>
      cases h
      constructor
      · exact findSome_mem (falsifies φ) (environments φ.sig) e hf
      · intro hh
        have hp : falsifies φ e = true :=
          findSome_prop (falsifies φ) (environments φ.sig) e hf
        unfold falsifies at hp
        unfold Holds at hh
        rw [hh] at hp
        simp only [Bool.not_true] at hp
        cases hp

/-- **Completeness, totality**: if the decision is not valid, a counterexample exists. -/
theorem decide_not_valid_exists (φ : Formula) (h : decide φ ≠ .valid) :
    ∃ e : Env, decide φ = .counterexample e := by
  cases hf : List.find? (falsifies φ) (environments φ.sig) with
  | none =>
      exfalso
      apply h
      unfold decide
      simp only [hf]
  | some e =>
      refine ⟨e, ?_⟩
      unfold decide
      simp only [hf]

end Gabbro.Core.Assumption.Clause
