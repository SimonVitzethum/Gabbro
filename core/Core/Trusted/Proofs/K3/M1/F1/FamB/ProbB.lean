module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.RunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The vacuous probabilistic legs over machine B for a family program (assignment K3-W1b):
  a family program declares no random question, ending, termination, expectation, privacy
  or guessing bound, so its probabilistic guarantees over B are vacuous. Determinism over
  B is vacuous for the programs that do not declare it; `p_det` declares it and is proved
  in `DetB.lean`.
-/

/-- The probabilistic guarantees over B of a family program are vacuous: it declares no
    bound. -/
theorem f1_probGuaranteesB {M : CodeModel} {p : String}
    (hrandom : ∀ q, (M.decl p).random q = []) (hends : (M.decl p).ends = [])
    (hterm : ∀ c, (M.decl p).terminates c = false)
    (hexp : ∀ c, (M.decl p).expected c = none)
    (hpriv : ∀ q, (M.decl p).privacy q = none)
    (hguess : ∀ q, (M.decl p).guess q = none) {h : Hw} (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated h.freshRandom ℓ
      (M.initDom p) := by
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [hrandom q] at hws
    subst hws
    exact (hne rfl).elim
  · intro A _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c n p r hmem
      rw [hends] at hmem
      cases hmem
    · intro c ht
      rw [hterm c] at ht
      cases ht
    · intro c b hexp'
      rw [hexp c] at hexp'
      cases hexp'
    · intro q p r A' hpriv'
      rw [hpriv q] at hpriv'
      cases hpriv'
    · intro q p r b hguess'
      rw [hguess q] at hguess'
      cases hguess'

/-- Determinism over B for a program that declares none is vacuous. -/
theorem f1_deterministicB_of_false {M : CodeModel} {p : String} {h : Hw}
    (hdetf : (M.decl p).deterministic = false) :
    (M.decl p).deterministic = true →
      DeterministicRuns (M.execsB p h) (M.decl p).outside := by
  intro hdet
  rw [hdetf] at hdet
  cases hdet

end Gabbro.Core.Goal.M1.FamB
