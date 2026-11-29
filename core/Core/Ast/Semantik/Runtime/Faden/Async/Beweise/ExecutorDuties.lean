module

public import Core.Ast.Declaration.AsyncExecutorLibrary

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine I Katalog

/-- The simulation duty and the per-instruction refinement duty of the commit
    rules are carried by the checked fragment. They hold for every unit,
    independently of which instructions a unit declares as commit points. -/
theorem AsyncExecutorUnit.commitRules_refinement (u : AsyncExecutorUnit capacity) :
    I.SimPflichten u.sourceMachine ∧
      ∀ b ∈ u.commitInstructions, I.RegelSimulation u.sourceMachine b := by
  refine ⟨u.sourceSimulation, ?_⟩
  intro b membership
  exact b.simulation u.program u.platform

/-- A decoded commit comes from a real context step at the cut, and that step
    has a head form. For the commit-rule duty this leaves exactly one
    obligation: the head form must belong to the declared commit instructions. -/
theorem AsyncExecutorUnit.decoded_commit_context (u : AsyncExecutorUnit capacity)
    (run : I.Lauf u.sourceMachine) (tick : Nat) {entry}
    (seen : u.readCommit (run.zeit.spur tick) = some entry) :
    ∃ context choice spur form,
      run.zeit.spur tick = some (.kontext context choice, spur) ∧
      u.sourceMachine.system.kopf (run.zeit.zustand tick) context = some form := by
  cases event : run.zeit.spur tick with
  | none =>
    simp only [AsyncExecutorUnit.readCommit, event] at seen
    cases seen
  | some tagged =>
    rcases tagged with ⟨choice, spur⟩
    cases choice with
    | kontext context wahl =>
      cases tickStep : run.zeit.takt tick with
      | wartet label eq pause =>
        rw [event] at label
        cases label
      | schritt label step =>
        have same := Option.some.inj (label.symm.trans event)
        cases same
        cases step with
        | kontext keinAbsturz bereit regel aus =>
          obtain ⟨form, head⟩ := System.ISchritt.kopf regel
          exact ⟨context, wahl, spur, form, rfl, head⟩
    | antwort a =>
      simp only [AsyncExecutorUnit.readCommit, event] at seen
      cases seen
    | interrupt id =>
      simp only [AsyncExecutorUnit.readCommit, event] at seen
      cases seen
    | absturz | iommu _ _ =>
      simp only [AsyncExecutorUnit.readCommit, event] at seen
      cases seen

/-- The commit-rule duty is the general refinement part together with two
    structural duties on the unit: its declared commit points are actual code,
    and every head form at a decoded commit is one of them. Neither structural
    duty follows from the checked fragment alone. -/
theorem AsyncExecutorUnit.commitRules_of (u : AsyncExecutorUnit capacity)
    (code : ∀ b ∈ u.commitInstructions, b ∈ u.program.code)
    (headAtCommit : ∀ (run : I.Lauf u.sourceMachine), I.Laeufe u.sourceMachine run →
      ∀ tick entry context choice spur form,
        run.zeit.spur tick = some (.kontext context choice, spur) →
        u.sourceMachine.system.kopf (run.zeit.zustand tick) context = some form →
        u.readCommit (run.zeit.spur tick) = some entry →
        form ∈ u.commitInstructions) :
    AsyncExecutorCommitRulesAussage u := by
  refine ⟨u.sourceSimulation, ?_, ?_⟩
  · intro b member
    exact ⟨code b member, b.simulation u.program u.platform⟩
  · intro run valid tick entry seen
    obtain ⟨context, choice, spur, form, cut, head⟩ :=
      AsyncExecutorUnit.decoded_commit_context u run tick seen
    exact ⟨context, choice, spur, form, cut, head,
      headAtCommit run valid tick entry context choice spur form cut head seen⟩

/-- A pause cut leaves the whole state, hence the interpreted executor, unchanged.
    This is the only epoch-step clause that follows from the bare run semantics. -/
theorem AsyncExecutorUnit.epochSteps_pause (u : AsyncExecutorUnit capacity)
    (run : I.Lauf u.sourceMachine) (tick : Nat)
    (idle : run.zeit.spur tick = none) :
    u.localState (run.zeit.zustand (tick + 1)) =
      u.localState (run.zeit.zustand tick) := by
  rw [(Zeitlauf.wartet idle).1]

end Gabbro.Core.Ast.Semantik
