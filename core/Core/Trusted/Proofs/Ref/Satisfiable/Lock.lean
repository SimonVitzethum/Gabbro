module

public import Core.Trusted.Proofs.Ref.Satisfiable.Base
import Mathlib.Tactic.IntervalCases

/-
  Locks with ranks, hold limits and budgets can be kept together: a context takes two locks in rank order,
  lets time pass while it holds both, releases them, and takes the first again at the rank it keeps; with a
  hold limit and a budget of two on every lock and domain, the run keeps every guarantee of A.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Two nested locks waited for and taken in rank and ticket order, time passing while both are held,
    both released, and the first one waited for and taken again at its rank. -/
def lockRun : Run :=
  [.lockWait 0 1, .lockAcquire 0 1 1, .lockWait 0 2, .lockAcquire 0 2 2, .tick 0 2 false, .lockRelease 0 2,
   .lockRelease 0 1, .lockWait 0 1, .lockAcquire 0 1 1, .lockRelease 0 1]

/-- A hold limit and a budget of two everywhere. -/
def lockDecl : Decl := { trivialDecl with holdLimit := fun _ => some 2, budget := fun _ => some 2 }

theorem lockRun_exclusive : LockExclusiveRun lockRun := by
  intro i j c c' l r r' hij hi hj
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    first
    | omega
    | (cases hi; done)
    | (cases hj; done)
    | (cases hi; cases hj; done)
    | (cases hi; cases hj; exact Or.inl ⟨6, by omega, by omega, rfl⟩)

theorem lockRun_discipline : LockDiscipline (State.empty fun _ => 0) lockRun := by
  refine allSteps_step rfl (allSteps_step ?_ (allSteps_step rfl (allSteps_step ?_
    (allSteps_step True.intro (allSteps_step (Exists.intro 2 rfl) (allSteps_step (Exists.intro 1 rfl)
    (allSteps_step rfl (allSteps_step ?_ (allSteps_step (Exists.intro 1 rfl) (allSteps_done _))))))))))
  all_goals
    refine And.intro (fun l' r' h => ?_) (And.intro rfl (And.intro (fun r h => ?_) rfl)) <;>
      simp only [Step.apply, State.empty, State.charge, upd, Option.map_some, Option.map_none] at h <;> (repeat' split at h) <;>
      (try simp only [Option.map_some, Option.map_none, eq_self_iff_true, and_true, and_false,
        not_true_eq_false, reduceCtorEq] at *) <;>
      first
      | omega
      | (cases h <;> omega)
      | (rename_i hh; cases hh)
      | contradiction

/-- The lock run keeps every guarantee of A. -/
theorem lockRun_erfuellbar : ABundle lockDecl hwZero (State.empty fun _ => 0) lockRun := by
  have hctx : ∀ r ∈ lockRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) lockRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
        (allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
        (allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
        (allSteps_step True.intro (allSteps_done _))))))))))
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 10 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [lockRun] at hi <;> cases hi
    · intro i j _ _ dest _ a b _ _ hi
      have hlt : i < 10 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [lockRun] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 10 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [lockRun] at hi <;> cases hi
  refine ⟨⟨?_, ?_, ?_, ?_, hcrypto, ?_, ?_, lockRun_discipline, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl),
      budgetsMet_of_total (fun _ => rfl) (fun _ _ h => by cases h; exact Nat.le_refl _)
        (fun snap hmem => by simp only [lockRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hmem), ⟨?_, requiredOrdered_of_all rfl⟩, ?_,
      crashImages_of_noCrash (noCrash_of_all rfl), ?_,
      boundsMet_of_total (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by cases h; exact Nat.le_refl _) rfl
        (fun snap hmem => by simp only [lockRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hmem), ?_, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockRun_exclusive, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    protocolsKept_none, ?_⟩
  all_goals (try refine leakFree_of_all ?_)
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals (first | exact True.intro | exact releasesDeclared_of_quiet rfl | intro _hcoh)
  all_goals (try refine leakFree_of_all ?_)
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals first | exact True.intro | exact releasesDeclared_of_quiet rfl

end Gabbro.Core.Ref
