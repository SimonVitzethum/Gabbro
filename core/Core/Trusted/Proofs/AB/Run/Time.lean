module

public import Core.Trusted.Proofs.AB.Run.Sim
public import Core.Trusted.Proofs.AB.Read.Timing
public import Core.Trusted.Proofs.Code.ClockTicks
public import Core.Trusted.Proofs.Code.Time

/-
  The timing of the reading follows A's timing: at every point of a run of A, the states of the timing cells
  B reads before the next event are A's, and so are the timeline before it, the number of the start and the ticks
  the clocks go by.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- At point `τ` of the run, the reading has A's timing in `u`. -/
def TimeInv (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (ua : Nat → Nat) (run : Run) (τ : Nat) (u : CSys) : Prop :=
  (∀ cell, (readX dom dR ua run).uarchAt τ cell = u.uarch cell) ∧ (readX dom dR ua run).timelineBefore τ = u.wallTimeline

theorem timeInv_init (dom : Ctx → Domain) (run : Run) (s : State) (ctl : Ctx → Ctl) :
    TimeInv dom dR ua run 0 ⟨s, ctl, ua, []⟩ := ⟨fun _ => rfl, rfl⟩

/-- The event at `τ` of the reading is the reading of step `τ`. -/
theorem readX_at {dom : Ctx → Domain} {run : Run} {τ : Nat} {r : Step} (hτl : τ < run.length) (hrun : run[τ] = r) :
    (readX dom dR ua run).event τ = some (readStep ((State.empty dom dR).after (run.take τ))
      (readRun (State.empty dom dR) [] (run.take τ)) r) := by
  show (readRun (State.empty dom dR) [] run)[τ]? = _
  rw [readRun_get _ run τ hτl, hrun]

theorem timeInv_untimed {dom : Ctx → Domain} {run : Run} {τ : Nat} {u u' : CSys} {r : Step} (hτl : τ < run.length)
    (hrun : run[τ] = r) (hr : r.isTime = false) (hua : u'.uarch = u.uarch) (htl : u'.timeline = u.timeline)
    (h : TimeInv dom dR ua run τ u) : TimeInv dom dR ua run (τ + 1) u' := by
  have he := readX_at (ua := ua) (dR := dR) (dom := dom) hτl hrun
  obtain ⟨hs, ht⟩ := readStep_untimed (s := (State.empty dom dR).after (run.take τ))
    (evs := readRun (State.empty dom dR) [] (run.take τ)) hr
  refine ⟨fun cell => ?_, ?_⟩
  · rw [uarchAt_succ_none he hs, hua]
    exact h.1 cell
  · have hc : ∀ c d, readStep ((State.empty dom dR).after (run.take τ))
        (readRun (State.empty dom dR) [] (run.take τ)) r ≠ .clockJump c d := by
      intro c d hEq
      cases r with
      | clockJump => cases hr
      | _ => cases hEq
    rw [timelineBefore_succ_none he ht hc]
    show (readX dom dR ua run).timelineBefore τ = u'.timeline.map fun p => (p.1, p.2.2)
    rw [htl]
    exact h.2

theorem timeInv_tick {dom : Ctx → Domain} {run : Run} {τ : Nat} {u u' : CSys} {c : Ctx} {dm d : Nat} {rd : Bool}
    (hτl : τ < run.length) (hrun : run[τ] = .tick c d rd) (hua : u'.uarch = u.uarch)
    (htl : u'.timeline = u.timeline ++ [(c, dm, d)]) (h : TimeInv dom dR ua run τ u) : TimeInv dom dR ua run (τ + 1) u' := by
  have he : (readX dom dR ua run).event τ = some (.tick c d rd) := readX_at hτl hrun
  refine ⟨fun cell => ?_, ?_⟩
  · rw [uarchAt_succ_none he rfl, hua]
    exact h.1 cell
  · rw [timelineBefore_succ_tick he, h.2]
    simp only [CSys.wallTimeline, htl, List.map_append, List.map_cons, List.map_nil]

theorem timeInv_set {dom : Ctx → Domain} {run : Run} {τ : Nat} {u u' : CSys} {r : Step} {cl w : Nat}
    (hτl : τ < run.length) (hrun : run[τ] = r)
    (hs : (readStep ((State.empty dom dR).after (run.take τ)) (readRun (State.empty dom dR) [] (run.take τ)) r).setsCell =
      some (cl, w))
    (ht : (readStep ((State.empty dom dR).after (run.take τ)) (readRun (State.empty dom dR) [] (run.take τ)) r).tickOf = none)
    (hua : u'.uarch = upd u.uarch cl w) (htl : u'.timeline = u.timeline)
    (h : TimeInv dom dR ua run τ u) : TimeInv dom dR ua run (τ + 1) u' := by
  have he := readX_at (ua := ua) (dR := dR) (dom := dom) hτl hrun
  refine ⟨fun cell => ?_, ?_⟩
  · rw [uarchAt_succ_some he hs, hua]
    unfold upd
    by_cases hc : cell = cl
    · subst hc
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun h' => hc h'.symm), if_neg hc]
      exact h.1 cell
  · have hc : ∀ c d, readStep ((State.empty dom dR).after (run.take τ))
        (readRun (State.empty dom dR) [] (run.take τ)) r ≠ .clockJump c d := by
      intro c d hEq
      rw [hEq] at hs
      cases hs
    rw [timelineBefore_succ_none he ht hc]
    show (readX dom dR ua run).timelineBefore τ = u'.timeline.map fun p => (p.1, p.2.2)
    rw [htl]
    exact h.2

theorem timeInv_spec {dom : Ctx → Domain} {run : Run} {τ : Nat} {u u' : CSys} {c pc n cell w dm ds : Nat}
    {sc : List TChoice} (hτl : τ < run.length) (hrun : run[τ] = .spec c pc n cell w sc ds)
    (hua : u'.uarch = upd u.uarch cell w) (htl : u'.timeline = u.timeline ++ [(c, dm, ds)])
    (h : TimeInv dom dR ua run τ u) : TimeInv dom dR ua run (τ + 1) u' := by
  have he : (readX dom dR ua run).event τ = some (.spec c pc n cell w sc ds) := readX_at hτl hrun
  refine ⟨fun cell' => ?_, ?_⟩
  · rw [uarchAt_succ_some he rfl, hua]
    unfold upd
    by_cases hc : cell' = cell
    · subst hc
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun h' => hc h'.symm), if_neg hc]
      exact h.1 cell'
  · rw [timelineBefore_succ_spec he, h.2]
    simp only [CSys.wallTimeline, htl, List.map_append, List.map_cons, List.map_nil]

theorem timeInv_clockJump {dom : Ctx → Domain} {run : Run} {τ : Nat} {u u' : CSys} {c : Ctx} {d : Nat}
    (hτl : τ < run.length) (hrun : run[τ] = .clockJump c d)
    (hua : u'.uarch = u.uarch) (htl : u'.timeline = u.timeline ++ [(c, u.ref.dom c, d)])
    (h : TimeInv dom dR ua run τ u) : TimeInv dom dR ua run (τ + 1) u' := by
  have he : (readX dom dR ua run).event τ = some (.clockJump c d) := readX_at hτl hrun
  refine ⟨fun cell => ?_, ?_⟩
  · rw [uarchAt_succ_none he rfl, hua]
    exact h.1 cell
  · rw [timelineBefore_succ_clockJump he, h.2]
    simp only [CSys.wallTimeline, htl, List.map_append, List.map_cons, List.map_nil]

/-- The domain A charges the tick at step `k` of the run to: its context's domain there. -/
def tickDom (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) (k : Nat) : Nat :=
  match run[k]? with
  | some (.tick c _ _) => ((State.empty dom dR).after (run.take k)).dom c
  | some (.spec c _ _ _ _ _ _) => ((State.empty dom dR).after (run.take k)).dom c
  | _ => 0

theorem apply_archElapsed_tick (s : State) (c : Ctx) (dur d : Nat) (rd : Bool) :
    (Step.apply s (.tick c dur rd)).archElapsed d =
      s.archElapsed d + (if s.dom c = d then dur else 0) := by
  show (upd s.archElapsed (s.dom c) (s.archElapsed (s.dom c) + dur)) d = _
  unfold upd
  by_cases h : s.dom c = d
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg (fun e => h e.symm), if_neg h, Nat.add_zero]

theorem apply_archElapsed_notick (s : State) (r : Step) (h : ∀ c dur rd, r ≠ .tick c dur rd)
    (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (r.apply s).archElapsed = s.archElapsed := by
  cases r <;> first | rfl | exact absurd rfl (h _ _ _) | exact absurd rfl (hr _)

theorem readStep_tickOf {s : State} {evs : List Ev} {r : Step} (h : ∀ c dur rd, r ≠ .tick c dur rd)
    (hspec : ∀ c pc n cell w sc ds, r ≠ .spec c pc n cell w sc ds) :
    (readStep s evs r).tickOf = none := by
  cases r <;> first | rfl | exact absurd rfl (h _ _ _) | exact absurd rfl (hspec _ _ _ _ _ _ _)

theorem apply_ticks_notick (s : State) (r : Step) (h : ∀ c dur rd, r ≠ .tick c dur rd)
    (hspec : ∀ c pc n cell w sc ds, r ≠ .spec c pc n cell w sc ds) (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm) :
    (r.apply s).ticks = s.ticks := by
  cases r <;> first | rfl | exact absurd rfl (h _ _ _) | exact absurd rfl (hspec _ _ _ _ _ _ _) |
    exact absurd rfl h1 | exact absurd rfl h2

/-- One more step whose clock entry is `(c, dm, d)`: the ticks both sides keep grow alike. -/
theorem ticks_push {q : Domain → Bool} {B : List (Ctx × Nat)} {A : List (Ctx × Domain × Nat)} {c dm d : Nat}
    (h : B = (A.filter fun p => q p.2.1).map fun p => (p.1, p.2.2)) :
    B ++ ((some (c, d)).filter fun _ => q dm).toList =
      ((A ++ [(c, dm, d)]).filter fun p => q p.2.1).map fun p => (p.1, p.2.2) := by
  rw [List.filter_append, List.map_append, ← h]
  congr 1
  cases hq : q dm with
  | true =>
    have h1 : ([(c, dm, d)].filter fun p => q p.2.1) = [(c, dm, d)] := List.filter_cons_of_pos hq
    rw [h1]
    rfl
  | false =>
    have h1 : ([(c, dm, d)].filter fun p => q p.2.1) = [] :=
      List.filter_cons_of_neg fun h2 => Bool.false_ne_true (hq.symm.trans h2)
    rw [h1]
    rfl

/-- At every point of the run the reading is in A's start, and the ticks before it with no crash in between, kept by
    the domain A charges them to, are A's. -/
theorem ticks_read (dom : Ctx → Domain) (run : Run) (q : Domain → Bool) : ∀ τ, τ ≤ run.length →
    (readX dom dR ua run).startNo τ = ((State.empty dom dR).after (run.take τ)).starts ∧
    (readX dom dR ua run).ticksBy (fun p k => q (((State.empty dom dR).after (run.take k)).dom p.1)) τ =
      (((State.empty dom dR).after (run.take τ)).ticks.filter fun p => q p.2.1).map fun p => (p.1, p.2.2) := by
  intro τ
  induction τ with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ τ ih =>
    intro hτ
    have hl : τ < run.length := hτ
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_lt hl)
    have he := readX_at (ua := ua) (dR := dR) (dom := dom) hl rfl
    rw [after_succ _ run hl]
    by_cases h1 : run[τ] = .crash
    · rw [h1] at he ⊢
      have hc : (readX dom dR ua run).crashAt τ = true := crashAt_iff.mpr (Or.inl he)
      rw [startNo_succ, ticksBy_succ_crash hc, hc, ih1]
      exact ⟨rfl, rfl⟩
    by_cases h2 : run[τ] = .crashWarm
    · rw [h2] at he ⊢
      have hc : (readX dom dR ua run).crashAt τ = true := crashAt_iff.mpr (Or.inr he)
      rw [startNo_succ, ticksBy_succ_crash hc, hc, ih1]
      exact ⟨rfl, rfl⟩
    have hc : (readX dom dR ua run).crashAt τ = false := by
      rw [show (readX dom dR ua run).crashAt τ = _ from congrArg (fun o => Option.any _ o) he]
      cases hr : run[τ] <;> first | rfl | exact absurd hr h1 | exact absurd hr h2
    rw [startNo_succ, ticksBy_succ hc, hc, ih1, starts_apply _ _ h1 h2,
      show (readX dom dR ua run).tickAt τ = _ from congrArg (fun o => Option.bind o Ev.tickOf) he]
    refine ⟨rfl, ?_⟩
    cases hr : run[τ] with
    | tick c d _ => exact ticks_push ih2
    | spec c _ _ _ _ _ d => exact ticks_push ih2
    | _ =>
      rw [← hr, Option.bind_some, readStep_tickOf (by rw [hr]; exact nofun) (by rw [hr]; exact nofun),
        apply_ticks_notick _ _ (by rw [hr]; exact nofun) (by rw [hr]; exact nofun) h1 h2, ih2]
      exact List.append_nil _

end Gabbro.Core.AB
