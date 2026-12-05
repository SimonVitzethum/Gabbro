module

public import Core.Trusted.Proofs.AB.Run.Sim
public import Core.Trusted.Proofs.AB.Read.Timing

/-
  The timing of the reading follows A's timing: at every point of a run of A, the states of the timing cells
  B reads before the next event are A's, and so is the timeline of the ticks before it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- At point `τ` of the run, the reading has A's timing in `u`. -/
def TimeInv (dom : Ctx → Domain) (run : Run) (τ : Nat) (u : CSys) : Prop :=
  (∀ cell, (readX dom run).uarchAt τ cell = u.uarch cell) ∧ (readX dom run).timelineBefore τ = u.timeline

theorem timeInv_init (code : Code) (dom : Ctx → Domain) (run : Run) : TimeInv dom run 0 (codeInit code dom) :=
  ⟨fun _ => rfl, rfl⟩

/-- The event at `τ` of the reading is the reading of step `τ`. -/
theorem readX_at {dom : Ctx → Domain} {run : Run} {τ : Nat} {r : Step} (hτl : τ < run.length) (hrun : run[τ] = r) :
    (readX dom run).event τ = some (readStep ((State.empty dom).after (run.take τ))
      (readRun (State.empty dom) [] (run.take τ)) r) := by
  show (readRun (State.empty dom) [] run)[τ]? = _
  rw [readRun_get _ run τ hτl, hrun]

theorem timeInv_untimed {dom : Ctx → Domain} {run : Run} {τ : Nat} {u u' : CSys} {r : Step} (hτl : τ < run.length)
    (hrun : run[τ] = r) (hr : r.isTime = false) (hua : u'.uarch = u.uarch) (htl : u'.timeline = u.timeline)
    (h : TimeInv dom run τ u) : TimeInv dom run (τ + 1) u' := by
  have he := readX_at (dom := dom) hτl hrun
  obtain ⟨hs, ht⟩ := readStep_untimed (s := (State.empty dom).after (run.take τ))
    (evs := readRun (State.empty dom) [] (run.take τ)) hr
  refine ⟨fun cell => ?_, ?_⟩
  · rw [uarchAt_succ_none he hs, hua]
    exact h.1 cell
  · rw [timelineBefore_succ_none he ht, htl]
    exact h.2

theorem timeInv_tick {dom : Ctx → Domain} {run : Run} {τ : Nat} {u u' : CSys} {c : Ctx} {d : Nat}
    (hτl : τ < run.length) (hrun : run[τ] = .tick c d) (hua : u'.uarch = u.uarch)
    (htl : u'.timeline = u.timeline ++ [(c, d)]) (h : TimeInv dom run τ u) : TimeInv dom run (τ + 1) u' := by
  have he : (readX dom run).event τ = some (.tick c d) := readX_at hτl hrun
  refine ⟨fun cell => ?_, ?_⟩
  · rw [uarchAt_succ_none he rfl, hua]
    exact h.1 cell
  · rw [timelineBefore_succ_tick he, htl, h.2]

theorem timeInv_set {dom : Ctx → Domain} {run : Run} {τ : Nat} {u u' : CSys} {r : Step} {cl w : Nat}
    (hτl : τ < run.length) (hrun : run[τ] = r)
    (hs : (readStep ((State.empty dom).after (run.take τ)) (readRun (State.empty dom) [] (run.take τ)) r).setsCell =
      some (cl, w))
    (ht : (readStep ((State.empty dom).after (run.take τ)) (readRun (State.empty dom) [] (run.take τ)) r).tickOf = none)
    (hua : u'.uarch = upd u.uarch cl w) (htl : u'.timeline = u.timeline)
    (h : TimeInv dom run τ u) : TimeInv dom run (τ + 1) u' := by
  have he := readX_at (dom := dom) hτl hrun
  refine ⟨fun cell => ?_, ?_⟩
  · rw [uarchAt_succ_some he hs, hua]
    unfold upd
    by_cases hc : cell = cl
    · subst hc
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun h' => hc h'.symm), if_neg hc]
      exact h.1 cell
  · rw [timelineBefore_succ_none he ht, htl]
    exact h.2

end Gabbro.Core.AB
