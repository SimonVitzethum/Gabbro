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

/-- The domain A charges the tick at step `k` of the run to: its context's domain there. -/
def tickDom (dom : Ctx → Domain) (run : Run) (k : Nat) : Nat :=
  match run[k]? with
  | some (.tick c _) => ((State.empty dom).after (run.take k)).dom c
  | _ => 0

theorem apply_elapsed_tick (s : State) (c : Ctx) (dur d : Nat) :
    (Step.apply s (.tick c dur)).elapsed d = s.elapsed d + (if s.dom c = d then dur else 0) := by
  show (upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur)) d = _
  unfold upd
  by_cases h : s.dom c = d
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg (fun e => h e.symm), if_neg h, Nat.add_zero]

theorem apply_elapsed_notick (s : State) (r : Step) (h : ∀ c dur, r ≠ .tick c dur) :
    (r.apply s).elapsed = s.elapsed := by
  cases r <;> first | rfl | exact absurd rfl (h _ _)

theorem readStep_tickOf {s : State} {evs : List Ev} {r : Step} (h : ∀ c dur, r ≠ .tick c dur) :
    (readStep s evs r).tickOf = none := by
  cases r <;> first | rfl | exact absurd rfl (h _ _)

theorem elapsedWith_succ (x : Execution) (f : Nat → Nat) (dm j : Nat) :
    x.elapsedWith f dm (j + 1) =
      x.elapsedWith f dm j + ((x.event j).bind Ev.tickOf).elim 0 fun p => if f j = dm then p.2 else 0 := by
  unfold Execution.elapsedWith
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- The time B charges a domain in the reading, each tick to the domain A charges it to, is A's elapsed
    time of the domain. -/
theorem elapsed_read (dom : Ctx → Domain) (run : Run) :
    ∀ τ, τ ≤ run.length → ∀ d, (readX dom run).elapsedWith (tickDom dom run) d τ =
      ((State.empty dom).after (run.take τ)).elapsed d := by
  intro τ
  induction τ with
  | zero => intro _ _; rfl
  | succ τ ih =>
    intro hτ d
    have hl : τ < run.length := by omega
    rw [elapsedWith_succ, ih (by omega) d, after_succ _ run hl]
    have hget : run[τ]? = some run[τ] := List.getElem?_eq_getElem hl
    cases hr : run[τ] with
    | tick c dur =>
      rw [readX_at hl hr, apply_elapsed_tick]
      have htd : tickDom dom run τ = ((State.empty dom).after (run.take τ)).dom c := by
        unfold tickDom
        rw [hget, hr]
      show _ + (if tickDom dom run τ = d then dur else 0) = _
      rw [htd]
    | _ =>
      rw [readX_at hl hr, Option.bind_some, readStep_tickOf (fun _ _ h => by cases h),
        apply_elapsed_notick _ _ (fun _ _ h => by cases h)]
      rfl

end Gabbro.Core.AB
