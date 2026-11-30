/-
  File:      Core/Ast/Expression/ParallelMeaning.lean
  Subject:   Meaning of a deterministic parallel block: the branches run under EVERY interleaving.

  A run is a list of write steps; an interleaving is a permutation of that list that respects each
  branch's own order. The file proves the diamond lemma (steps writing disjoint places commute) and
  the convergence theorem (every interleaving from one start reaches the same end state). The
  outside-answer check always continues on its `else` channel: it never halts.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Core.Ast.Expression.ParallelSyntax

@[expose] public section

namespace Gabbro.Core.Ast.Parallel

/-- The state a parallel block writes: a cell map. Reads of cells no branch writes see the start
    state for the whole block, which is why only the write steps decide the end state. -/
abbrev ParallelState := Nat → Nat

/-- One write step of one branch: the branch, the cell and the value written. -/
structure ParallelStep where
  branch : Nat
  loc : Nat
  val : Nat
  deriving DecidableEq, Repr

/-- Apply one write step. -/
def applyParallelStep (s : ParallelState) (w : ParallelStep) : ParallelState :=
  fun l => if l == w.loc then w.val else s l

/-- Execute an interleaving with the block's outer answers. The block makes no outside choice:
    the answers travel with the run but are never read by a write step. -/
def runParallelSteps (s : ParallelState) (answers : Nat → Nat) : List ParallelStep → ParallelState
  | [] => s
  | w :: ws => runParallelSteps (applyParallelStep s w) answers ws

/-- The end state of a write-only block does not depend on the outer answers. -/
theorem parallel_answers_irrelevant (s : ParallelState) (answers₁ answers₂ : Nat → Nat)
    (ws : List ParallelStep) :
    runParallelSteps s answers₁ ws = runParallelSteps s answers₂ ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
      simp only [runParallelSteps]
      exact ih (applyParallelStep s w)

/-- Disjoint writes: no step repeated, and no two distinct steps write the same cell. -/
def parallelStepsUnique (ws : List ParallelStep) : Prop :=
  ws.Nodup ∧ ∀ w ∈ ws, ∀ v ∈ ws, w.loc = v.loc → w = v

/-- The value at a cell after an interleaving depends only on the unique step that writes it. -/
noncomputable def parallelEndValue (s : ParallelState) (ws : List ParallelStep) (loc : Nat) : Nat :=
  match ws.find? (fun w => w.loc == loc) with
  | some w => w.val
  | none => s loc

/-- `find?` for a predicate with at most one matching element is invariant under permutation. -/
theorem parallelFindPerm {α : Type} (p : α → Bool)
    {l₁ l₂ : List α} (hperm : List.Perm l₁ l₂)
    (huniq : ∀ a ∈ l₁, ∀ b ∈ l₁, p a = true → p b = true → a = b) :
    l₁.find? p = l₂.find? p := by
  cases hfind : l₁.find? p with
  | none =>
      have hnone : ∀ a ∈ l₁, ¬ p a = true := by
        intro a ha hp
        exact (List.find?_eq_none.mp hfind) a ha hp
      have hnone₂ : ∀ a ∈ l₂, ¬ p a = true := by
        intro a ha hp
        exact hnone a (hperm.symm.mem_iff.mp ha) hp
      exact (List.find?_eq_none.mpr hnone₂).symm
  | some a =>
      have haMem : a ∈ l₁ := List.mem_of_find?_eq_some hfind
      have haProp : p a = true := by simpa using List.find?_some hfind
      cases hfind₂ : l₂.find? p with
      | none =>
          have hn : ¬ p a = true := (List.find?_eq_none.mp hfind₂) a (hperm.mem_iff.mp haMem)
          exact (hn haProp).elim
      | some b =>
          have hbMem : b ∈ l₂ := List.mem_of_find?_eq_some hfind₂
          have hbProp : p b = true := by simpa using List.find?_some hfind₂
          have hbMem₁ : b ∈ l₁ := hperm.symm.mem_iff.mp hbMem
          have hba : b = a := huniq b hbMem₁ a haMem hbProp haProp
          subst b
          rfl

/-- Executing a disjoint interleaving equals the closed end state. -/
theorem parallelRunEnd (s : ParallelState) (answers : Nat → Nat) (ws : List ParallelStep)
    (unique : parallelStepsUnique ws) :
    runParallelSteps s answers ws = parallelEndValue s ws := by
  funext loc
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
      have uniqTail : parallelStepsUnique ws := by
        rcases unique with ⟨nodup, hloc⟩
        refine ⟨(List.nodup_cons.mp nodup).2, ?_⟩
        intro a ha b hb eq
        exact hloc a (List.mem_cons_of_mem w ha) b (List.mem_cons_of_mem w hb) eq
      have hnotInTail : w ∉ ws := (List.nodup_cons.mp unique.1).1
      by_cases hloc : w.loc = loc
      · have noneTail : ∀ v ∈ ws, v.loc ≠ loc := by
          intro v hv hvl
          have wEqV : w = v := unique.2 w List.mem_cons_self v (List.mem_cons_of_mem w hv) (by rw [hloc, hvl])
          exact hnotInTail (by simpa [wEqV] using hv)
        have hfindTail : ws.find? (fun v : ParallelStep => v.loc == loc) = none := by
          rw [List.find?_eq_none]
          intro v hv
          simpa using noneTail v hv
        have hpos : (w.loc == loc) = true := by
          simpa only [beq_iff_eq] using hloc
        have hfindCons : (w :: ws).find? (fun v : ParallelStep => v.loc == loc) = some w := by
          simpa only [List.find?_cons, hpos]
        have hlocSym : loc = w.loc := hloc.symm
        rw [runParallelSteps, ih (applyParallelStep s w) uniqTail]
        unfold parallelEndValue
        rw [hfindTail, hfindCons]
        simp only [applyParallelStep, beq_iff_eq, hlocSym, if_pos]
      · have hbool : (w.loc == loc) = false := by
          cases hbeq : (w.loc == loc) with
          | false => rfl
          | true =>
              have : w.loc = loc := beq_iff_eq.mp hbeq
              exact (hloc this).elim
        have hloc' : loc ≠ w.loc := by intro eq; exact hloc eq.symm
        rw [runParallelSteps, ih (applyParallelStep s w) uniqTail]
        simp only [parallelEndValue, List.find?_cons, hbool, if_false,
          applyParallelStep, beq_iff_eq, hloc', if_neg]

/-- The diamond lemma: two steps writing distinct cells commute, so a step of one branch can be
    swapped past a step of another without changing the state. -/
def ParallelDiamondAussage : Prop :=
  ∀ (a b : ParallelStep) (s : ParallelState), a.loc ≠ b.loc →
    applyParallelStep (applyParallelStep s a) b =
      applyParallelStep (applyParallelStep s b) a

theorem parallelDiamond : ParallelDiamondAussage := by
  intro a b s h
  funext l
  by_cases hla : l = a.loc
  · subst l
    have hba : b.loc ≠ a.loc := by intro eq; exact h eq.symm
    simp only [applyParallelStep, beq_iff_eq, h, hba, if_false, if_pos]
  · by_cases hlb : l = b.loc
    · subst l
      have hba : b.loc ≠ a.loc := by intro eq; exact h eq.symm
      simp only [applyParallelStep, beq_iff_eq, h, hba, if_false, if_pos]
    · simp only [applyParallelStep, beq_iff_eq, hla, hlb, if_false]

/-- Two disjoint interleavings of the same steps reach the same end state. -/
def ParallelRunsConvergeAussage : Prop :=
  ∀ (s : ParallelState) (answers₁ answers₂ : Nat → Nat) (l₁ l₂ : List ParallelStep),
    List.Perm l₁ l₂ → parallelStepsUnique l₁ → parallelStepsUnique l₂ →
    runParallelSteps s answers₁ l₁ = runParallelSteps s answers₂ l₂

theorem parallelRunsConverge : ParallelRunsConvergeAussage := by
  intro s answers₁ answers₂ l₁ l₂ hperm unique₁ unique₂
  rw [parallel_answers_irrelevant s answers₁ answers₂ l₁]
  rw [parallelRunEnd s answers₂ l₁ unique₁, parallelRunEnd s answers₂ l₂ unique₂]
  funext loc
  have huniqPred : ∀ a ∈ l₁, ∀ b ∈ l₁,
      (fun w : ParallelStep => w.loc == loc) a = true →
      (fun w : ParallelStep => w.loc == loc) b = true → a = b := by
    intro a ha b hb hapa hbpb
    have aEq : a.loc = loc := by simpa using hapa
    have bEq : b.loc = loc := by simpa using hbpb
    exact unique₁.2 a ha b hb (by rw [aEq, bEq])
  have hfind := parallelFindPerm (fun w : ParallelStep => w.loc == loc) hperm huniqPred
  simpa only [parallelEndValue, hfind]

/-- A cell no step writes keeps its start value: the frame theorem of a parallel block. -/
def ParallelFrameAussage : Prop :=
  ∀ (s : ParallelState) (answers : Nat → Nat) (ws : List ParallelStep) (loc : Nat),
    (∀ w ∈ ws, w.loc ≠ loc) → runParallelSteps s answers ws loc = s loc

theorem parallelFrame : ParallelFrameAussage := by
  intro s answers ws loc hnone
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
      rw [runParallelSteps]
      have hwloc : w.loc ≠ loc := hnone w List.mem_cons_self
      have hlocw : loc ≠ w.loc := by intro eq; exact hwloc eq.symm
      have happly : (applyParallelStep s w) loc = s loc := by
        simp only [applyParallelStep, beq_iff_eq, hlocw, if_false]
      rw [← happly]
      apply ih
      intro v hv hvl
      exact hnone v (List.mem_cons_of_mem w hv) hvl

/-- An outside answer check is a total step: it always has a next state, on its `else` channel
    when the answer fails its check. It never halts the program. -/
inductive ParallelOutcome where
  | done : ParallelState → ParallelOutcome
  | answerElse : ParallelState → ParallelOutcome

def ParallelOutcome.next : ParallelOutcome → ParallelState
  | .done s => s
  | .answerElse s => s

def parallelAnswerStep (answers : Nat → Nat) (s : ParallelState) (q : Nat) : ParallelOutcome :=
  if answers q = 0 then .answerElse s else .done s

/-- The outside-answer check is total and state-preserving, and the outcome taken is determined
    by the answer: the else channel exactly when the answer is zero, the done channel otherwise.
    This characterises the check by what it does, not by an existential witness equal to its own
    definition. -/
def ParallelAnswerNeverHaltsAussage : Prop :=
  ∀ (answers : Nat → Nat) (s : ParallelState) (q : Nat),
    (parallelAnswerStep answers s q = .answerElse s ↔ answers q = 0) ∧
    (parallelAnswerStep answers s q = .done s ↔ answers q ≠ 0) ∧
    (parallelAnswerStep answers s q).next = s

theorem parallelAnswerNeverHalts : ParallelAnswerNeverHaltsAussage := by
  intro answers s q
  by_cases h : answers q = 0
  · have step : parallelAnswerStep answers s q = .answerElse s := by
      simp only [parallelAnswerStep, h, if_pos]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro _; exact h
      · intro _; exact step
    · constructor
      · intro eq
        rw [step] at eq
        cases eq
      · intro ne; exact (ne h).elim
    · rw [step]; rfl
  · have step : parallelAnswerStep answers s q = .done s := by
      simp only [parallelAnswerStep, h, if_neg, if_false]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro eq
        rw [step] at eq
        cases eq
      · intro zero; exact (h zero).elim
    · constructor
      · intro _; exact h
      · intro _; exact step
    · rw [step]; rfl

/-- Convergence of the toy cell-map model: two write interleavings with the same outside answers
    reach the same end state. This is a statement about `ParallelState = Nat → Nat`; it is not a
    statement about the deployed `Impl`/`I` machine and is not registered in `CheckConfig`. The
    connection from the machine to these runs is the remaining integration step. -/
def ParallelDeterminismAussage : Prop :=
  ∀ (s : ParallelState) (answers₁ answers₂ : Nat → Nat), answers₁ = answers₂ →
    ∀ (steps₁ steps₂ : List ParallelStep), List.Perm steps₁ steps₂ →
      parallelStepsUnique steps₁ → parallelStepsUnique steps₂ →
      runParallelSteps s answers₁ steps₁ = runParallelSteps s answers₂ steps₂

theorem parallelModelDeterministic : ParallelDeterminismAussage := by
  intro s answers₁ answers₂ sameAnswers steps₁ steps₂ hperm unique₁ unique₂
  subst answers₂
  exact parallelRunsConverge s answers₁ answers₁ steps₁ steps₂ hperm unique₁ unique₂

end Gabbro.Core.Ast.Parallel
