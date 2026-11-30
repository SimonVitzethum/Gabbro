/-
  File:      core/Core/Annahme/Klausel/Vc/Explain.lean
  Subject:   Every VC refusal carries a concrete witness that really falsifies the reported kind.

  PERFECT-MODEL §3.2 requires a refusal to be explained, never bare: the witness is an assignment
  that falsifies a verification condition, and the condition has the clause kind printed in the
  refusal (`requires`, an invariant at entry or across a step, `decreases`, an index range, an
  `old` snapshot, …). This module states that explanation inside the decidable clause language.
  The witness itself is produced by the complete decision procedure; no compiler is run.
-/
module

public import Core.Annahme.Klausel.Vc.Accept

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Annahme.Klausel

/-- A witness explains one verification condition exactly when it falsifies that condition. The
    condition's kind (`vc.kind`) is the rule the witness violates; the reported kind of a refusal
    is required to match it below. -/
def ExplainsVc (vc : VC) (e : Env) : Prop := ¬ Holds e vc.formula

/-- A refusal is explained when a condition of precisely the reported clause kind is falsified by
    precisely the reported assignment. This is `Explains E (C.reason E)` restricted to VC
    refusals; the other refusal kinds are outside this slice. -/
def ExplainsRefusal (vcs : VCList) (w : Refusal) : Prop :=
  ∃ vc ∈ vcs, vc.kind = w.kind ∧ ExplainsVc vc w.witness

/-- Every VC refusal record is explained in the packaged form used by the model statement. -/
def ExplainsRefusalAussage : Prop :=
  ∀ (vcs : VCList) (w : Refusal),
    acceptVcs vcs = .refused w → ExplainsRefusal vcs w

/-- Every VC refusal is explained by a condition of the same kind and the same witness. -/
def AcceptVcsExplainsAussage : Prop :=
  ∀ (vcs : VCList) (kind : ClauseKind) (e : Env),
    acceptVcs vcs = .refused ⟨kind, e⟩ →
      ∃ vc ∈ vcs, vc.kind = kind ∧ ExplainsVc vc e

/-- The witness of a counterexample decision of a condition falsifies that condition. This is the
    witness-soundness part of the clause decision procedure, restated for conditions. -/
def CounterexampleSoundAussage : Prop :=
  ∀ (vc : VC) (e : Env),
    decide vc.formula = .counterexample e → ExplainsVc vc e

/-- An invalid condition always has a concrete reported witness that explains it. -/
def CounterexampleCompleteAussage : Prop :=
  ∀ (vc : VC), decide vc.formula ≠ .valid →
    ∃ e : Env, decide vc.formula = .counterexample e ∧ ExplainsVc vc e

/-- Every VC refusal is explained, with the reported kind and the reported witness. -/
theorem acceptVcs_explains : AcceptVcsExplainsAussage := by
  intro vcs kind e h
  rcases refused_has_counterexample vcs ⟨kind, e⟩ h with
    ⟨vc, mem, hkind, cex, dom, bad⟩
  exact ⟨vc, mem, hkind.symm, bad⟩

/-- The packaged statement, in terms of the full refusal record. -/
theorem explainsRefusal_of_refused : ExplainsRefusalAussage := by
  intro vcs w h
  cases w with
  | mk kind e =>
      simpa only [ExplainsRefusal] using acceptVcs_explains vcs kind e h

/-- The witness of a reported counterexample really falsifies the condition. -/
theorem counterexample_sound : CounterexampleSoundAussage := by
  intro vc e h
  exact (Gabbro.Core.Annahme.Klausel.decide_counterexample vc.formula e h).2

/-- An invalid condition is always reported with such a witness. -/
theorem counterexample_reported : CounterexampleCompleteAussage := by
  intro vc h
  rcases Gabbro.Core.Annahme.Klausel.decide_not_valid_exists vc.formula h with ⟨e, cex⟩
  exact ⟨e, cex, counterexample_sound vc e cex⟩

/-- The premise bundles above are not vacuous: a loop whose invariant is written in the wrong
    direction is refused with a witness of the reported kind that passes the explanation test. -/
theorem explainsVc_erfuellbar :
    ∃ vcs : VCList, ∃ w : Refusal,
      acceptVcs vcs = .refused w ∧ ExplainsRefusal vcs w := by
  refine ⟨loopWithFalseInvariant, ⟨.loopInvariant, falseInvariantWitness⟩, loop_refused, ?_⟩
  exact explainsRefusal_of_refused loopWithFalseInvariant
    ⟨.loopInvariant, falseInvariantWitness⟩ loop_refused

/-- The accepted side of the same premise bundle is also inhabited. -/
theorem explainsVc_accepted_erfuellbar :
    ∃ vcs : VCList, acceptVcs vcs = .accepted := by
  exact ⟨loopWithInvariant, loop_accepted⟩

end Gabbro.Core.Annahme.Klausel.Vc
