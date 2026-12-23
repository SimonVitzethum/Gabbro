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

/-- A naming of domains right at the ticks and at the transient runs is right at every event that charges time. -/
theorem tickOf_domainAt {x : Execution} {f : Nat → Nat} {n : Nat}
    (hF : ∀ k c' d rd, k < n → x.event k = some (.tick c' d rd) → x.DomainAt c' k (f k))
    (hFspec : ∀ k c' pc n' cell w ds sc, k < n → x.event k = some (.spec c' pc n' cell w sc ds) →
      x.DomainAt c' k (f k)) :
    ∀ k e p, k < n → x.event k = some e → e.tickOf = some p → x.DomainAt p.1 k (f k) := by
  intro k e p hk he hp
  cases e with
  | tick c' d rd => cases hp; exact hF k _ _ _ hk he
  | spec c' pc n' cell w sc ds => cases hp; exact hFspec k _ _ _ _ _ _ _ hk he
  | _ => cases hp

theorem apply_elapsed_tick (s : State) (c : Ctx) (dur d : Nat) (rd : Bool) :
    (Step.apply s (.tick c dur rd)).elapsed d = s.elapsed d + (if s.dom c = d then dur else 0) := by
  show (upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur)) d = _
  unfold upd
  by_cases h : s.dom c = d
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg (fun e => h e.symm), if_neg h, Nat.add_zero]

theorem apply_elapsed_spec (s : State) (c pc n cell w ds : Nat) (sc : List TChoice) (d : Nat) :
    (Step.apply s (.spec c pc n cell w sc ds)).elapsed d = s.elapsed d + (if s.dom c = d then ds else 0) := by
  show (upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + ds)) d = _
  unfold upd
  by_cases h : s.dom c = d
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg (fun e => h e.symm), if_neg h, Nat.add_zero]

theorem apply_elapsed_notick (s : State) (r : Step) (h : ∀ c dur rd, r ≠ .tick c dur rd)
    (hspec : ∀ c pc n cell w sc ds, r ≠ .spec c pc n cell w sc ds)
    (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (r.apply s).elapsed = s.elapsed := by
  cases r <;> first | rfl | exact absurd rfl (h _ _ _) | exact absurd rfl (hspec _ _ _ _ _ _ _) |
    exact absurd rfl (hr _)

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
    (hspec : ∀ c pc n cell w sc ds, r ≠ .spec c pc n cell w sc ds)
    (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (readStep s evs r).tickOf = none := by
  cases r <;> first | rfl | exact absurd rfl (h _ _ _) | exact absurd rfl (hspec _ _ _ _ _ _ _) |
    exact absurd rfl (hr _)

theorem elapsedWith_succ (x : Execution) (f : Nat → Nat) (dm j : Nat) :
    x.elapsedWith f dm (j + 1) =
      x.elapsedWith f dm j + ((x.event j).bind Ev.tickOf).elim 0 fun p => if f j = dm then p.2 else 0 := by
  unfold Execution.elapsedWith
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- The time B charges a domain in the reading, each tick to the domain A charges it to, is A's elapsed
    time of the domain. -/
theorem elapsed_read (dom : Ctx → Domain) (run : Run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ τ, τ ≤ run.length → ∀ d, (readX dom dR ua run).elapsedWith (tickDom dom dR run) d τ =
      ((State.empty dom dR).after (run.take τ)).elapsed d := by
  intro τ
  induction τ with
  | zero => intro _ _; rfl
  | succ τ ih =>
    intro hτ d
    have hl : τ < run.length := by omega
    rw [elapsedWith_succ, ih (by omega) d, after_succ _ run hl]
    have hget : run[τ]? = some run[τ] := List.getElem?_eq_getElem hl
    cases hr : run[τ] with
    | tick c dur _rd =>
      rw [readX_at hl hr, apply_elapsed_tick]
      have htd : tickDom dom dR run τ = ((State.empty dom dR).after (run.take τ)).dom c := by
        unfold tickDom
        rw [hget, hr]
      show _ + (if tickDom dom dR run τ = d then dur else 0) = _
      rw [htd]
    | spec c pc n cell w sc ds =>
      rw [readX_at hl hr, apply_elapsed_spec]
      have htd : tickDom dom dR run τ = ((State.empty dom dR).after (run.take τ)).dom c := by
        unfold tickDom
        rw [hget, hr]
      show _ + (if tickDom dom dR run τ = d then ds else 0) = _
      rw [htd]
    | _ =>
      have hresτ : ∀ snap : Snap, run[τ] ≠ .restore snap :=
        fun snap heq => hres snap (by rw [← heq]; exact List.getElem_mem hl)
      have htick : (readStep ((State.empty dom dR).after (run.take τ))
          (readRun (State.empty dom dR) [] (run.take τ)) run[τ]).tickOf = none :=
        readStep_tickOf (fun _ _ _ h => by rw [hr] at h; cases h) (fun _ _ _ _ _ _ _ h => by rw [hr] at h; cases h) hresτ
      have hnel : (Step.apply ((State.empty dom dR).after (run.take τ)) run[τ]).elapsed =
          ((State.empty dom dR).after (run.take τ)).elapsed :=
        apply_elapsed_notick _ _ (fun _ _ _ h => by rw [hr] at h; cases h) (fun _ _ _ _ _ _ _ h => by rw [hr] at h; cases h)
          hresτ
      rw [readX_at hl hr, ← hr, Option.bind_some, htick, hnel]
      rfl

end Gabbro.Core.AB
