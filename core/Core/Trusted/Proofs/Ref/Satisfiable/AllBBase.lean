module

public import Core.Trusted.Proofs.Ref.Satisfiable.Lock
public import Core.Trusted.Proofs.Ref.Satisfiable.Crash
public import Core.Trusted.Proofs.Ref.Satisfiable.Cells
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Ref.Satisfiable.AllA

/-
  The clock-jump and device-reset witness runs with their bundles, split out of `AllB` for size.
-/

@[expose] public section

namespace Gabbro.Core.Ref


def clockRun : Run := [.clockJump 0 0]

theorem clockRun_requiredOrdered : RequiredOrdered clockRun := by
  intro i c p hi
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
  interval_cases i <;> cases hi

theorem clockRun_leakFree : LeakFree (State.empty fun _ => 0) clockRun := by
  refine leakFree_of_all ?_
  unfold clockRun
  repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
  all_goals first
    | exact True.intro | exact releasesDeclared_of_quiet rfl
    | (simp only [leakFreeAtAll, leakFreeAt]
       refine ⟨?_, ?_⟩
       · intro l r hl
         cases hl
       · intro l
         rfl)

theorem clockRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) clockRun := by
  have hctx : ∀ r ∈ clockRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) clockRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals first | exact True.intro | exact releasesDeclared_of_quiet rfl
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ a b _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
  refine ⟨⟨?_, ?_, clockRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl), budgetsMet_none, ⟨?_, clockRun_requiredOrdered⟩, ?_,
      crashImages_of_noCrash (noCrash_of_all rfl), ?_, boundsMet_trivial, ?_, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, protocolsKept_none, ?_⟩
  all_goals (try refine leakFree_of_all ?_)
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals first
    | exact True.intro | exact releasesDeclared_of_quiet rfl
    | rfl
    | exact ⟨rfl, List.Mem.head _⟩
    | exact List.Mem.head _
    | exact Or.inr rfl
    | exact Nat.zero_le _
    | (intro _ h; cases h; done)
    | (intro h; cases h; done)

def resetRun : Run := [.resetDev 0]

theorem resetRun_requiredOrdered : RequiredOrdered resetRun := by
  intro i c p hi
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
  interval_cases i <;> cases hi

theorem resetRun_leakFree : LeakFree (State.empty fun _ => 0) resetRun := by
  refine leakFree_of_all ?_
  unfold resetRun
  repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
  all_goals first
    | exact True.intro | exact releasesDeclared_of_quiet rfl
    | (simp only [leakFreeAtAll, leakFreeAt]
       refine ⟨?_, ?_⟩
       · intro l r hl
         cases hl
       · intro l
         rfl)

theorem resetRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) resetRun := by
  have hctx : ∀ r ∈ resetRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) resetRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals first | exact True.intro | exact releasesDeclared_of_quiet rfl
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ a b _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
  refine ⟨⟨?_, ?_, resetRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl), budgetsMet_none, ⟨?_, resetRun_requiredOrdered⟩, ?_,
      crashImages_of_noCrash (noCrash_of_all rfl), ?_, boundsMet_trivial, ?_, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, protocolsKept_none, ?_⟩
  all_goals (try refine leakFree_of_all ?_)
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals first
    | exact True.intro | exact releasesDeclared_of_quiet rfl
    | rfl
    | exact ⟨rfl, List.Mem.head _⟩
    | exact List.Mem.head _
    | exact Or.inr rfl
    | exact Nat.zero_le _
    | (intro _ h; cases h; done)
    | (intro h; cases h; done)
    | (intro _ _ _ h; cases h)

end Gabbro.Core.Ref
