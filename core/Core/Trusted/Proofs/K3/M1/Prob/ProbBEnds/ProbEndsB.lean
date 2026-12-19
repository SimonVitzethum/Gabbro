module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.PotentialEndsB
public import Core.Trusted.Proofs.K3.M1.Prob.ProbBLegs2.StepEndsB
public import Core.Trusted.Proofs.K3.M1.Prob.ProbBLegs2.StepSomeEndsB
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.ProbTerm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The ending bound of `p_ends` over B (assignment K3-W8, continuation r4): the
  probability of taking `100` steps without ending is at most `1/2`, by the
  supermartingale `endsVal` of `PotentialEndsB.lean`. Before the first answer to
  question `0` the potential is `1/2`; a crash-free execution that has not ended
  and carries no nonzero answer has at most five ticks and is progress enabled,
  so it is not counted as taking steps without end; a nonzero answer puts the
  thread in the sending loop, where the count is at most `1`. The first draw is
  fair, and `OncePerAsk` with at most one ask gives at most one answer, so the
  potential only falls in expectation at the draw and never rises otherwise.
-/

/-- The ending bound of `p_ends` over B. -/
theorem k3m1_pEnds_endsBoundB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) {A : AdversaryB}
    (hvalid : A.ValidF true (M.execsB p_ends h) (M.decl p_ends) (M.initDom p_ends))
    (honce : A.OncePerAskF true (M.decl p_ends) (M.initDom p_ends)) (k : Nat) :
    probB (M.decl p_ends) (M.initDom p_ends) A
      (fun hh => StepsWithoutEndB (M.execsB p_ends h) (M.decl p_ends).outside
        (M.initDom p_ends) 0 100 (beforeHwB hh)) k ≤ 1 / 2 := by
  classical
  have hrand0 : (M.decl p_ends).random 0 = [1, 1] := pEnds_random.1
  have hΦnn : ∀ hh, ReachedBF true (M.decl p_ends) (M.initDom p_ends) A hh →
      0 ≤ endsVal (lastExec (M.initDom p_ends) (beforeHwB hh)) :=
    fun hh _ => endsVal_nonneg _
  have hyE : ∀ {hh : List Execution}, ReachedBF true (M.decl p_ends) (M.initDom p_ends) A hh →
      M.execsB p_ends h (lastExec (M.initDom p_ends) (beforeHwB hh)) ∧
      (∀ i, (lastExec (M.initDom p_ends) (beforeHwB hh)).event i ≠ some .crash) := by
    intro hh hr
    by_cases hne : beforeHwB hh = []
    · have hyEq : lastExec (M.initDom p_ends) (beforeHwB hh) =
          Execution.ofList [] (M.initDom p_ends) none := by
        rw [hne]
        rfl
      rw [hyEq]
      refine ⟨pEnds_execsB_empty hE hrows, fun i hi => ?_⟩
      cases hi
    · have hmem1 : lastExec (M.initDom p_ends) (beforeHwB hh) ∈ beforeHwB hh :=
        lastExec_mem hne
      have hmem : lastExec (M.initDom p_ends) (beforeHwB hh) ∈ hh :=
        List.takeWhile_subset _ hmem1
      exact ⟨reached_mem_execs hvalid hr hmem, mem_beforeHwB_crashfree hmem1⟩
  have h0 : ∀ hh, ReachedBF true (M.decl p_ends) (M.initDom p_ends) A hh →
      (if StepsWithoutEndB (M.execsB p_ends h) (M.decl p_ends).outside
          (M.initDom p_ends) 0 100 (beforeHwB hh) then (1 : ℚ) else 0) ≤
        endsVal (lastExec (M.initDom p_ends) (beforeHwB hh)) := by
    intro hh hr
    by_cases hSteps : StepsWithoutEndB (M.execsB p_ends h) (M.decl p_ends).outside
        (M.initDom p_ends) 0 100 (beforeHwB hh)
    · rw [if_pos hSteps]
      obtain ⟨hyE', hycf⟩ := hyE hr
      have hnotend : ∀ i, (lastExec (M.initDom p_ends) (beforeHwB hh)).event i ≠
          some (.endCtx 0) := hSteps.2
      have hnotendExists : ¬ ∃ i, (lastExec (M.initDom p_ends) (beforeHwB hh)).event i =
          some (.endCtx 0) := fun ⟨i, hi⟩ => hnotend i hi
      rcases ((pEnds_b_class hE hrows hyE').2.1 hycf) with hacts | hbad
      · exfalso
        rcases hSteps.1 with h100 | ⟨i, c₀, hs, hi⟩ | hnoPE
        · omega
        · have hform := (pEnds_b_class hE hrows hyE').1 i _ hi
          rcases hform with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
            ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
            ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
        · exact hnoPE (pEnds_progressEnabledB hE hrows hyE' hycf hnotend)
      · rw [endsVal_of_bad hnotendExists hbad]
    · rw [if_neg hSteps]
      exact endsVal_nonneg _
  have hstep : ∀ hh, ReachedBF true (M.decl p_ends) (M.initDom p_ends) A hh →
      (rndB (M.decl p_ends) (M.initDom p_ends) hh (A hh) = none →
        endsVal (lastExec (M.initDom p_ends) (beforeHwB (hh ++ [A hh]))) ≤
          endsVal (lastExec (M.initDom p_ends) (beforeHwB hh))) ∧
      (∀ ws, rndB (M.decl p_ends) (M.initDom p_ends) hh (A hh) = some ws →
        ((List.range ws.length).map fun d =>
          ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
            endsVal (lastExec (M.initDom p_ends)
              (beforeHwB (hh ++ [fillB (M.initDom p_ends) hh (A hh) d])))).sum ≤
          endsVal (lastExec (M.initDom p_ends) (beforeHwB hh))) :=
    fun hh hr => ⟨endsVal_step_none hE hrows hvalid honce hh hr,
      endsVal_step_some hE hrows hvalid honce hh hr⟩
  have hexp := expOfG_le_of_potential (rnd := rndB (M.decl p_ends) (M.initDom p_ends))
    (fill := fillB (M.initDom p_ends)) (A := A)
    (f := fun hh => if StepsWithoutEndB (M.execsB p_ends h) (M.decl p_ends).outside
      (M.initDom p_ends) 0 100 (beforeHwB hh) then (1 : ℚ) else 0)
    (Φ := fun hh => endsVal (lastExec (M.initDom p_ends) (beforeHwB hh)))
    hΦnn h0 hstep k [] ReachedG.nil
  have hinit : endsVal (lastExec (M.initDom p_ends) (beforeHwB ([] : List Execution))) = 1 / 2 := by
    have hnone : ∀ i, (lastExec (M.initDom p_ends)
        (beforeHwB ([] : List Execution))).event i = none := fun i => rfl
    refine endsVal_of_none ?_ ?_ ?_
    · rintro ⟨i, hi⟩
      rw [hnone i] at hi
      cases hi
    · rintro ⟨j, m, hj, -, -⟩
      rw [hnone j] at hj
      cases hj
    · rintro ⟨j, m, hj, -⟩
      rw [hnone j] at hj
      cases hj
  show expOfG (rndB (M.decl p_ends) (M.initDom p_ends)) (fillB (M.initDom p_ends)) A
    (fun hh => if StepsWithoutEndB (M.execsB p_ends h) (M.decl p_ends).outside
      (M.initDom p_ends) 0 100 (beforeHwB hh) then (1 : ℚ) else 0) k [] ≤ 1 / 2
  rwa [hinit] at hexp

end Gabbro.Core.Goal.M1.ProbB
