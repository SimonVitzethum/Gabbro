module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.ProbEndsB
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The probabilistic guarantees over B of `p_ends` (assignment K3-W8, continuation
  r4): the random weights are positive, the ending bound `1/2` over the first
  draw is `ProbEndsB`, and the termination, expectation, privacy and guessing
  conjuncts are vacuous since `p_ends` declares none of them.
-/

/-- The probabilistic guarantees over B of `p_ends`. -/
theorem k3m1_pEnds_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_ends h) (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_ends h) (M.decl p_ends) h.outsideTouches h.wall h.isolated h.freshRandom ℓ
      (M.initDom p_ends) := by
  have hrand0 : (M.decl p_ends).random 0 = [1, 1] := pEnds_random.1
  refine ⟨?_, fun A hvalid honce => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q ws hws hne
    by_cases hq : q = 0
    · subst hq
      rw [hrand0] at hws
      subst hws
      simp only [List.sum_cons, List.sum_nil]
      omega
    · have hrq : (M.decl p_ends).random q = [] := pEnds_random.2 q hq
      rw [hrq] at hws
      exact absurd hws.symm hne
  · intro c n p r hmem k
    have hends : (M.decl p_ends).ends = [(0, 100, 1, 2)] := pEnds_decl.1
    rw [hends] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hmem
    have h17 : h.freshRandom = true := hrows.1 17 (by
      rw [pEnds_rowsOf hE]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [h17] at hvalid honce
    rw [h17, Gabbro.Core.Goal.M1.ProbFresh.probBF_true]
    exact le_trans (k3m1_pEnds_endsBoundB hE hrows hvalid (honce rfl) k) (by norm_num)
  · intro c ht
    have hterm : (M.decl p_ends).terminates c = false :=
      pEnds_declB.2.2.2.2.2.2.2.2.1 c
    rw [hterm] at ht
    cases ht
  · intro c b hb
    have hexp : (M.decl p_ends).expected c = none :=
      pEnds_declB.2.2.2.2.2.2.2.2.2.1 c
    rw [hexp] at hb
    cases hb
  · intro q p r A' hpriv
    have hnone : (M.decl p_ends).privacy q = none :=
      pEnds_declB.2.2.2.2.2.2.2.2.2.2.1 q
    rw [hnone] at hpriv
    cases hpriv
  · intro q p r b hguess
    have hguess' : (M.decl p_ends).guess q = none :=
      pEnds_declB.2.2.2.2.2.2.2.2.2.2.2.1 q
    rw [hguess'] at hguess
    cases hguess

end Gabbro.Core.Goal.M1.ProbB
