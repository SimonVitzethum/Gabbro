/-
  File:      core/Core/Annahme/Klausel/Vc/ExplainLocal.lean
  Subject:   A refused clause function is not Local, and the same witness shows why.

  PERFECT-MODEL §3.2 defines `Local` as the decidable rules of the language; for a function whose
  rules are written as clauses, that means every generated condition holds over its whole finite
  domain. This module gives that clause-level reading of `Local`, proves a refusal contradicts it
  with the very witness carried by the refusal, and connects it to the already pinned validity
  predicate `VCsValid`.
-/
module

public import Core.Annahme.Klausel.Vc.Explain

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Annahme.Klausel

/-- The clause-language part of the model's `Local`: every generated condition holds on every
    assignment of its finite domain. -/
def ClauseFunctionLocal (vcs : VCList) : Prop :=
  ∀ vc ∈ vcs, ∀ e ∈ environments vc.formula.sig, Holds e vc.formula

/-- A refusal contradicts `Local`, and the reported witness is the concrete reason: a condition of
    the reported kind that the witness falsifies. -/
def RefusedNotLocalAussage : Prop :=
  ∀ (vcs : VCList) (w : Refusal),
    acceptVcs vcs = .refused w →
      ¬ ClauseFunctionLocal vcs ∧ ExplainsRefusal vcs w

/-- `Local` for a clause function is exactly validity of all its verification conditions. -/
theorem clauseFunctionLocal_iff_vcsValid (vcs : VCList) :
    ClauseFunctionLocal vcs ↔ VCsValid vcs := by
  constructor
  · intro hl vc mem
    by_contra hnot
    rcases Gabbro.Core.Annahme.Klausel.decide_not_valid_exists vc.formula hnot with ⟨e, cex⟩
    have facts := Gabbro.Core.Annahme.Klausel.decide_counterexample vc.formula e cex
    exact facts.2 (hl vc mem e facts.1)
  · intro hv vc mem e he
    exact Gabbro.Core.Annahme.Klausel.decide_sound vc.formula (hv vc mem) e he

/-- A refused function is not `Local`; the refusal's witness falsifies a condition of the same
    clause kind, so the violation is concrete and not a bare refusal. -/
theorem refused_not_local : RefusedNotLocalAussage := by
  intro vcs w h
  constructor
  · intro hl
    rcases refused_has_counterexample vcs w h with ⟨vc, mem, hkind, cex, dom, bad⟩
    exact bad (hl vc mem w.witness dom)
  · exact explainsRefusal_of_refused vcs w h

/-- The refused premise bundle is jointly satisfiable: the wrong-direction loop is refused, is not
    `Local`, and its witness passes the explanation test. -/
theorem refusedNotLocal_erfuellbar :
    ∃ vcs : VCList, ∃ w : Refusal,
      acceptVcs vcs = .refused w ∧ ¬ ClauseFunctionLocal vcs ∧ ExplainsRefusal vcs w := by
  refine ⟨loopWithFalseInvariant, ⟨.loopInvariant, falseInvariantWitness⟩, loop_refused, ?_⟩
  exact refused_not_local loopWithFalseInvariant
    ⟨.loopInvariant, falseInvariantWitness⟩ loop_refused

/-- The accepted premise bundle is jointly satisfiable: the well-directed loop is `Local`. -/
theorem clauseFunctionLocal_erfuellbar :
    ∃ vcs : VCList, ClauseFunctionLocal vcs := by
  refine ⟨loopWithInvariant, ?_⟩
  rw [clauseFunctionLocal_iff_vcsValid]
  exact (accepted_iff_vcs_valid loopWithInvariant).mp loop_accepted

end Gabbro.Core.Annahme.Klausel.Vc
