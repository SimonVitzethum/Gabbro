/-
  File:      Core/Ast/Expression/ParallelAussagen.lean
  Subject:   The pinned statements of the deterministic parallel block forms. Every statement is a
             `...Aussage`; the joint `ParallelBlockAussage` is the pin root, so its dependency closure
             covers every statement of this model. Each form has a proved satisfiability lemma with a
             concrete admitted instance; no compiler run and no witness program is evaluated.
-/
module

public import Mathlib.Data.List.Nodup
public import Core.Ast.Expression.ParallelReduce

@[expose] public section

namespace Gabbro.Core.Ast.Parallel

open Gabbro.Core.Katalog

/-- An affine index expression is injective in the loop index exactly when its stride is positive,
    which is the fact the checker decides. -/
def ParallelIndexInjectiveAussage : Prop :=
  ∀ expr : ParallelIndexExpr, 0 < expr.scale →
    Function.Injective (fun i => parallelIndexValue expr i)

theorem parallelIndexInjective : ParallelIndexInjectiveAussage := by
  intro expr positive i j equal
  dsimp only [parallelIndexValue] at equal
  have scaled : expr.scale * i = expr.scale * j := Nat.add_right_cancel equal
  exact Nat.eq_of_mul_eq_mul_left positive scaled

/-- Every pair of distinct branches admitted by the checker writes disjoint intervals. -/
def ParallelWriteDisjointAussage : Prop :=
  ∀ (regions : List Strecke) (bound : Nat) (sites : List ParallelWrite),
    parallelWritesSafe regions bound sites →
    ∀ first second, first ∈ sites → second ∈ sites → first.branch ≠ second.branch →
      match parallelBranchSpan regions first bound, parallelBranchSpan regions second bound with
      | some a, some b => Strecke.getrennt a b
      | _, _ => False

theorem parallelWriteDisjoint : ParallelWriteDisjointAussage := by
  intro regions bound sites
  induction sites with
  | nil =>
      intro safe first second firstMem
      cases firstMem
  | cons site rest ih =>
      intro safe first second firstMem secondMem different
      simp only [parallelWritesSafe] at safe
      rcases safe with ⟨width, stride, boundOk, pairs, restSafe⟩
      simp only [List.mem_cons] at firstMem secondMem
      rcases firstMem with rfl | firstRest
      · rcases secondMem with rfl | secondRest
        · exact (different rfl).elim
        · have swapped : second.branch ≠ first.branch := by
            intro equal
            exact different equal.symm
          exact pairs second secondRest swapped
      · rcases secondMem with rfl | secondRest
        · have found := pairs first firstRest different
          cases hfirst : parallelBranchSpan regions first bound with
          | none =>
              cases hsecond : parallelBranchSpan regions second bound with
              | none => simp only [hfirst, hsecond] at found
              | some _ => simp only [hfirst, hsecond] at found
          | some r₁ =>
              cases hsecond : parallelBranchSpan regions second bound with
              | none => simp only [hsecond] at found
              | some r₂ =>
                  simp only [hfirst, hsecond] at found ⊢
                  exact Strecke.getrennt_symm found
        · exact ih restSafe first second firstRest secondRest different

/-- The decision reports an admitted rule as admitted and a failed rule as a refusal. -/
def ParallelDecisionAussage : Prop :=
  (∀ facts : ParallelBlockFacts, (safe : parallelBlockSafe facts) →
    (ParallelDecision.admitted (facts := facts) safe).isRefused = false) ∧
  (∀ facts : ParallelBlockFacts, (notSafe : ¬ parallelBlockSafe facts) →
    (ParallelDecision.refused (facts := facts) notSafe).isRefused = true)

theorem parallelDecision : ParallelDecisionAussage := by
  constructor
  · intro facts safe
    rfl
  · intro facts notSafe
    rfl

/-- A parallel write instance with a positive stride writes one distinct cell per index. -/
def parWitnessRegion : Strecke := ⟨0, 256⟩
def parWitnessWriteA : ParallelWrite := ⟨0, ⟨1, 0⟩, 0, 4⟩
def parWitnessWriteB : ParallelWrite := ⟨1, ⟨1, 16⟩, 0, 4⟩
def parAndWriteA : ParallelWrite := ⟨0, ⟨1, 0⟩, 0, 4⟩
def parAndWriteB : ParallelWrite := ⟨1, ⟨1, 8⟩, 0, 4⟩

theorem parWritesSafe :
    parallelWritesSafe [parWitnessRegion] 6 [parWitnessWriteA, parWitnessWriteB] := by
  simp only [parallelWritesSafe]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rfl
  · intro other member different
    have otherEq : other = parWitnessWriteB := by
      simpa only [List.mem_singleton] using member
    subst other
    simp only [parallelBranchSpan, parWitnessRegion, parWitnessWriteA, parWitnessWriteB,
      parallelIndexValue, List.getElem?_cons_zero, List.getElem?_nil,
      Strecke.getrennt, Nat.reduceAdd, Nat.reduceMul]
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · rfl
    · intro other member different
      cases member
    · trivial

theorem parAndWritesSafe :
    parallelWritesSafe [parWitnessRegion] 1 [parAndWriteA, parAndWriteB] := by
  simp only [parallelWritesSafe]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rfl
  · intro other member different
    have otherEq : other = parAndWriteB := by
      simpa only [List.mem_singleton] using member
    subst other
    simp only [parallelBranchSpan, parWitnessRegion, parAndWriteA, parAndWriteB,
      parallelIndexValue, List.getElem?_cons_zero, List.getElem?_nil,
      Strecke.getrennt, Nat.reduceAdd, Nat.reduceMul]
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · rfl
    · intro other member different
      cases member
    · trivial

def parWitnessFacts : ParallelBlockFacts :=
  ⟨[parWitnessWriteA, parWitnessWriteB], 6, [parWitnessRegion], false, false, none⟩
def parAndFacts : ParallelBlockFacts :=
  ⟨[parAndWriteA, parAndWriteB], 1, [parWitnessRegion], false, false, none⟩
def parReduceFacts : ParallelBlockFacts :=
  ⟨[parAndWriteA, parAndWriteB], 1, [parWitnessRegion], false, false, some ⟨true, true⟩⟩

theorem parWitnessFactsSafe : parallelBlockSafe parWitnessFacts := by
  unfold parallelBlockSafe
  dsimp only [parWitnessFacts]
  exact ⟨parWritesSafe, rfl, rfl, trivial⟩

theorem parAndFactsSafe : parallelBlockSafe parAndFacts := by
  unfold parallelBlockSafe
  dsimp only [parAndFacts]
  exact ⟨parAndWritesSafe, rfl, rfl, trivial⟩

theorem parReduceFactsSafe : parallelBlockSafe parReduceFacts := by
  unfold parallelBlockSafe
  dsimp only [parReduceFacts]
  exact ⟨parAndWritesSafe, rfl, rfl, rfl⟩

/-- `parallel for` has an admitted instance: two index-injective branch writes over the loop
    range, no atomic, no outside choice, admitted rather than warned about. -/
def ParallelForSatisfiableAussage : Prop :=
  ∃ (block : ParallelBlock) (facts : ParallelBlockFacts) (safe : parallelBlockSafe facts),
    block = .parallelFor 0 6 [parWitnessWriteA, parWitnessWriteB] ∧
    facts = parWitnessFacts ∧
    (ParallelDecision.admitted (facts := facts) safe).isRefused = false

theorem parallelFor_satisfiable : ParallelForSatisfiableAussage := by
  refine ⟨.parallelFor 0 6 [parWitnessWriteA, parWitnessWriteB], parWitnessFacts,
    parWitnessFactsSafe, rfl, rfl, rfl⟩

/-- `parallel and` has an admitted instance with two disjoint branch writes. -/
def ParallelAndSatisfiableAussage : Prop :=
  ∃ (block : ParallelBlock) (facts : ParallelBlockFacts) (safe : parallelBlockSafe facts),
    block = .parallelAnd [[parAndWriteA], [parAndWriteB]] ∧
    facts = parAndFacts ∧
    (ParallelDecision.admitted (facts := facts) safe).isRefused = false

theorem parallelAnd_satisfiable : ParallelAndSatisfiableAussage := by
  refine ⟨.parallelAnd [[parAndWriteA], [parAndWriteB]], parAndFacts,
    parAndFactsSafe, rfl, rfl, rfl⟩

/-- `reduce(op)` has an admitted instance with the associativity clause present. -/
def ReduceSatisfiableAussage : Prop :=
  ∃ (block : ParallelBlock) (facts : ParallelBlockFacts) (safe : parallelBlockSafe facts),
    block = .reduce [parAndWriteA, parAndWriteB] ⟨true, true⟩ ∧
    facts = parReduceFacts ∧
    (ParallelDecision.admitted (facts := facts) safe).isRefused = false

theorem reduce_satisfiable : ReduceSatisfiableAussage := by
  refine ⟨.reduce [parAndWriteA, parAndWriteB] ⟨true, true⟩, parReduceFacts,
    parReduceFactsSafe, rfl, rfl, rfl⟩

/-- Two concrete interleavings of one admitted `parallel for`: the same steps in the other order. -/
def parWitnessSteps : List ParallelStep := [⟨0, 0, 10⟩, ⟨1, 16, 20⟩]
def parWitnessStepsOther : List ParallelStep := [⟨1, 16, 20⟩, ⟨0, 0, 10⟩]

theorem parWitnessStepsUnique : parallelStepsUnique parWitnessSteps := by
  constructor
  · rw [parWitnessSteps]
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      simp only [List.mem_singleton, ParallelStep.mk.injEq, reduceCtorEq, false_and] at hmem
    · exact List.nodup_singleton _
  · intro w hw v hv hloc
    simp only [parWitnessSteps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      at hw hv
    rcases hw with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · simp only [ParallelStep.loc, reduceCtorEq] at hloc
    · simp only [ParallelStep.loc, reduceCtorEq] at hloc
    · rfl

theorem parWitnessStepsOtherUnique : parallelStepsUnique parWitnessStepsOther := by
  constructor
  · rw [parWitnessStepsOther]
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      simp only [List.mem_singleton, ParallelStep.mk.injEq, reduceCtorEq, false_and] at hmem
    · exact List.nodup_singleton _
  · intro w hw v hv hloc
    simp only [parWitnessStepsOther, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      at hw hv
    rcases hw with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · simp only [ParallelStep.loc, reduceCtorEq] at hloc
    · simp only [ParallelStep.loc, reduceCtorEq] at hloc
    · rfl

theorem parWitnessPerm : List.Perm parWitnessSteps parWitnessStepsOther := by
  simp only [parWitnessSteps, parWitnessStepsOther]
  exact List.Perm.swap _ _ []

/-- The two interleavings reach the same end state; the premises of `parallelModelDeterministic`
    hold jointly, so the determinism statement is not vacuous. -/
def ParallelInterleavingSatisfiableAussage : Prop :=
  ∃ (s : ParallelState) (answers₁ answers₂ : Nat → Nat),
    answers₁ = answers₂ ∧
    let l₁ := parWitnessSteps
    let l₂ := parWitnessStepsOther
    parallelStepsUnique l₁ ∧ parallelStepsUnique l₂ ∧ List.Perm l₁ l₂ ∧
    runParallelSteps s (fun _ => 0) l₁ = runParallelSteps s (fun _ => 0) l₂

theorem parallelInterleaving_satisfiable : ParallelInterleavingSatisfiableAussage := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, rfl, ?_, ?_, parWitnessPerm, ?_⟩
  · exact parWitnessStepsUnique
  · exact parWitnessStepsOtherUnique
  · exact parallelRunsConverge (fun _ => 0) (fun _ => 0) (fun _ => 0)
      parWitnessSteps parWitnessStepsOther parWitnessPerm
      parWitnessStepsUnique parWitnessStepsOtherUnique

/-- The joint statement of the deterministic parallel block model. It is the pin root. -/
def ParallelBlockAussage : Prop :=
  ParallelIndexInjectiveAussage ∧ ParallelWriteDisjointAussage ∧ ParallelDecisionAussage ∧
  ParallelDiamondAussage ∧ ParallelRunsConvergeAussage ∧ ParallelFrameAussage ∧
  ParallelAnswerNeverHaltsAussage ∧ ParallelDeterminismAussage ∧ ReduceFixedOrderAussage ∧
  ReduceOrderIndependentAussage ∧ ReduceRefusalAussage ∧ ParallelForSatisfiableAussage ∧
  ParallelAndSatisfiableAussage ∧ ReduceSatisfiableAussage ∧
  ParallelInterleavingSatisfiableAussage

theorem parallelBlock_aussage : ParallelBlockAussage := by
  refine ⟨parallelIndexInjective, parallelWriteDisjoint, parallelDecision, parallelDiamond,
    parallelRunsConverge, parallelFrame, parallelAnswerNeverHalts, parallelModelDeterministic,
    reduceFixedOrder, reduceOrderIndependent, reduceRefusal, parallelFor_satisfiable,
    parallelAnd_satisfiable, reduce_satisfiable, parallelInterleaving_satisfiable⟩

end Gabbro.Core.Ast.Parallel
