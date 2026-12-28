module

public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Lang.M0a.Proofs.Crew.Beside

/-
  The conjunct of the goal on sequential consistency: every execution of B of a program has a run of A in which each
  context that is not outside does the same (`Ran.serial`, `goal_scOnlyB`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal Gabbro.Core.AB

/-- An execution of B from the start of the text has a run of A from there in which every context of the program does
    the same. -/
theorem Ran.serial {x : Execution} {hw : Hw} {p : Prog} (hp : p.Ok) (hs : Selected p.text hw)
    (R : Ran p hw (TCtl.init (elaborateText p.text)) x) :
    ∃ es u, ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw)
      (codeInit (elaborateText p.text) (domainsOfText p.text)) es u ∧ SameThreadsInside (Decl.ofText p.text).outside x
        (Execution.ofList (readRun (State.empty (domainsOfText p.text) none) [] (emitted CEv.emit es))
          (domainsOfText p.text) none) := by
  obtain ⟨_, _, W⟩ := R.watch hp hs
  exact W.exec.serialInit W.several

section Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
include ha he

/-- Sequential consistency for accepted texts: each execution of B has a run of A in which every context that is not
    outside does the same. -/
theorem goal_scOnlyB : ∀ p h, M.accepts p → M.rowsHold p h → Code.ScOnly (M.code p) → Code.ClockFree (M.code p) →
    ∀ x, M.execsB p h x → WithinEnvelopeB (M.decl p) x →
      ∃ y, M.execsA p h y ∧ SameThreadsInside (M.decl p).outside x y := by
  intro t h hac hr _ _ x hx _
  obtain ⟨p, hp, rfl, hs, R⟩ := ran_init M ha he hac hr hx
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, (he _).1]
    rfl
  obtain ⟨es, u, h1, h2⟩ := R.serial hp hs
  refine ⟨_, ⟨es, u, ?_, rfl⟩, ?_⟩
  · show ReachesBy (CStep (M.code p.text) _ h) (codeInit (M.code p.text) _ (durableOfText p.text)) es u
    rw [hcode, hp.headed.durable]
    exact h1
  · show SameThreadsInside _ x (Execution.ofList (readRun (State.empty _ (durableOfText p.text)) [] _) _
      (durableOfText p.text))
    rw [hp.headed.durable]
    exact h2

end Goal

end Gabbro.Core.Lang.M0a
