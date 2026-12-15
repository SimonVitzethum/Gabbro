module

public import Core.Trusted.Proofs.K3.M1.ProbB.PrefixTermB
public import Core.Trusted.Proofs.K3.PG.CtrlRelB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Appending the next events to a finished thread of `p_term` over B (assignment K3-W8,
  continuation): from a control standing at an instruction owing nothing, owing its tick,
  or owing its touch, the events of one instruction step (the ask, or a silent instruction's
  tick and touch, preceded by an answer for the take, or the end) extend the thread in the
  execution built by appending to the event list, with durations and touches read off the
  timing-cell state the appended list has reached (the state an unticked owed instruction
  names is the freedom `CtrlRel` records). Adapted from `Proofs/K3/PG/DoneB.lean`.
-/

/-- Every context of `p_term` starts in domain `0`. -/
theorem pTerm_initDom_zero {M : CodeModel} : ∀ c, (M.initDom p_term) c = 0 := by
  intro c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd, _⟩ :=
    pTerm_declB
  exact hd c

/-- Context `0` is in domain `0` at every index of an execution built by appending built
    events to a classified list. -/
theorem domainAt_append_term {M : CodeModel} {L tail : List Ev}
    (hL : ∀ e ∈ L, termBEventForm e) (htail : ∀ e ∈ tail, termTailForm e) (i : Nat) :
    (Execution.ofList (L ++ tail) (M.initDom p_term) none).DomainAt 0 i 0 := by
  have hforms : ∀ e ∈ L ++ tail, termBEventForm e :=
    fun e he => (List.mem_append.mp he).elim (hL e) (fun he' => termTailForm_term (htail e he'))
  have h0 := pTerm_initDom_zero (M := M) 0
  have h := domainAt_ofList_term (dom0 := M.initDom p_term) (dur := none)
    (fun i e hi => hforms e (List.mem_of_getElem? hi)) i
  rwa [h0] at h

/-- From a control owing the touch of its last instruction, its touch alone extends the
    thread by one event. -/
theorem thread_append_touch_term {M : CodeModel} {L : List Ev}
    (hL : ∀ e ∈ L, termBEventForm e) {t : TCtl} {p : Pending}
    (hown : t.owed = some p) (htk : p.ticked = true) {hw : Hw} :
    ∃ touchEv,
      Thread (Execution.ofList (L ++ [touchEv]) (M.initDom p_term) none) (M.code p_term) hw 0 t
          (idxList L.length [touchEv]) ∧
        touchEv = .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch) ∧
        termTailForm touchEv := by
  refine ⟨.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch), ?_, rfl,
    Or.inr (Or.inr (Or.inl ⟨p.cell, _, rfl⟩))⟩
  have huarch : (Execution.ofList (L ++ [.touch 0 p.cell
        (hw.touch (cellFold p.cell L) p.ins p.touch)]) (M.initDom p_term)
      none).uarchAt L.length p.cell = cellFold p.cell L := uarchAt_append_take_term
  have hder : Thread (Execution.ofList (L ++ [.touch 0 p.cell
        (hw.touch (cellFold p.cell L) p.ins p.touch)]) (M.initDom p_term) none)
      (M.code p_term) hw 0 t
      ((L.length, .touch 0 p.cell (hw.touch ((Execution.ofList (L ++ [.touch 0 p.cell
          (hw.touch (cellFold p.cell L) p.ins p.touch)]) (M.initDom p_term)
        none).uarchAt L.length p.cell) p.ins p.touch)) :: idxList (L.length + 1) []) :=
    Thread.touch hown htk (Thread.done _)
  have hevEq : ((L.length, .touch 0 p.cell (hw.touch ((Execution.ofList (L ++ [.touch 0 p.cell
          (hw.touch (cellFold p.cell L) p.ins p.touch)]) (M.initDom p_term)
        none).uarchAt L.length p.cell) p.ins p.touch)) ::
        idxList (L.length + 1) []) =
      idxList L.length [.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)] := by
    show ((L.length, .touch 0 p.cell (hw.touch ((Execution.ofList (L ++ [.touch 0 p.cell
          (hw.touch (cellFold p.cell L) p.ins p.touch)]) (M.initDom p_term)
        none).uarchAt L.length p.cell) p.ins p.touch)) ::
        idxList (L.length + 1) []) =
      ((L.length, .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)) ::
        idxList (L.length + 1) [])
    rw [huarch]
  rwa [hevEq] at hder

/-- From a control owing the tick of its last instruction, its tick and touch extend the
    thread by two events, at the timing-cell state the appended list has reached. -/
theorem thread_append_tick_touch_term {M : CodeModel} {L : List Ev}
    (hL : ∀ e ∈ L, termBEventForm e) {t : TCtl} {p : Pending}
    (hown : t.owed = some p) (htk : p.ticked = false) {hw : Hw} :
    ∃ (tu : TCtl) (tickEv touchEv : Ev),
      CtrlRel t tu ∧
      Thread (Execution.ofList (L ++ [tickEv, touchEv]) (M.initDom p_term) none)
          (M.code p_term) hw 0 tu (idxList L.length [tickEv, touchEv]) ∧
        tickEv = .tick 0 (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival ∧
        touchEv = .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch) ∧
        termTailForm tickEv ∧ termTailForm touchEv := by
  refine ⟨{t with owed := some {p with w := cellFold p.cell L}},
    .tick 0 (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
    .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch), ?_, ?_, rfl, rfl,
    Or.inr (Or.inl ⟨_, _, rfl⟩), Or.inr (Or.inr (Or.inl ⟨p.cell, _, rfl⟩))⟩
  · refine Or.inr ⟨p, {p with w := cellFold p.cell L}, hown, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro hcon
      rw [htk] at hcon
      cases hcon
  · have huarch0 : (Execution.ofList (L ++ [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view)
          p.ins.readsArrival, .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)])
        (M.initDom p_term) none).uarchAt L.length p.cell = cellFold p.cell L :=
      uarchAt_append_take_term
    have huarch1 : (Execution.ofList (L ++ [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view)
          p.ins.readsArrival, .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)])
        (M.initDom p_term) none).uarchAt (L.length + 1) p.cell = cellFold p.cell L := by
      have h1 := uarchAt_append_add_term (L := L)
        (tail := [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
          .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)])
        (dom0 := M.initDom p_term) (dur := none) 1 p.cell
      rw [h1]
      have htake : ([.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
            .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)] : List Ev).take 1 =
          [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival] := rfl
      rw [htake]
      exact cellFold_append_single_none rfl
    have hderTouch : Thread (Execution.ofList
          (L ++ [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
            .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)])
          (M.initDom p_term) none) (M.code p_term) hw 0
          {t with owed := some ⟨p.ins, p.view, p.touch, p.cell, cellFold p.cell L, true⟩}
          (((L.length + 1, .touch 0 p.cell (hw.touch
            ((Execution.ofList (L ++ [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view)
                p.ins.readsArrival,
              .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)])
              (M.initDom p_term) none).uarchAt (L.length + 1) p.cell) p.ins p.touch)) ::
            idxList (L.length + 2) []) :=
      Thread.touch (t := {t with owed := some ⟨p.ins, p.view, p.touch, p.cell, cellFold p.cell L, true⟩})
        (p := ⟨p.ins, p.view, p.touch, p.cell, cellFold p.cell L, true⟩) rfl rfl (Thread.done _)
    have hevEqTouch : (((L.length + 1, .touch 0 p.cell (hw.touch
            ((Execution.ofList (L ++ [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view)
                p.ins.readsArrival,
              .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)])
              (M.initDom p_term) none).uarchAt (L.length + 1) p.cell) p.ins p.touch)) ::
            idxList (L.length + 2) []) =
          idxList (L.length + 1)
            [.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)] := by
      show (((L.length + 1, .touch 0 p.cell (hw.touch
            ((Execution.ofList (L ++ [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view)
                p.ins.readsArrival,
              .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)])
              (M.initDom p_term) none).uarchAt (L.length + 1) p.cell) p.ins p.touch)) ::
            idxList (L.length + 2) []) =
          ((L.length + 1, .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)) ::
            idxList (L.length + 2) [])
      rw [huarch1]
    rw [hevEqTouch] at hderTouch
    have hderTick : Thread (Execution.ofList
          (L ++ [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
            .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)])
          (M.initDom p_term) none) (M.code p_term) hw 0
          {t with owed := some {p with w := cellFold p.cell L}}
          (((L.length, .tick 0 (hw.dur p.ins (cellFold p.cell L) p.view)
              p.ins.readsArrival)) ::
            idxList (L.length + 1)
              [.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)]) :=
      Thread.tick (t := {t with owed := some {p with w := cellFold p.cell L}})
        (p := {p with w := cellFold p.cell L}) rfl htk huarch0 hderTouch
    have hevEq : (((L.length, .tick 0 (hw.dur p.ins (cellFold p.cell L) p.view)
            p.ins.readsArrival)) ::
          idxList (L.length + 1)
            [.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)]) =
        idxList L.length [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
          .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)] := rfl
    rwa [hevEq] at hderTick

/-- From a control standing at the ask owing nothing, the ask event alone extends the
    thread by one event. -/
theorem thread_append_ask_term {M : CodeModel} {L : List Ev}
    (hL : ∀ e ∈ L, termBEventForm e) {t : TCtl}
    (hown : t.owed = none) (hinstr : (M.code p_term).instr t.pc = some (.ask 0))
    (hreg0 : (t.atJoin (M.code p_term).joinAt).reg 0 = 0) {hw : Hw} :
    Thread (Execution.ofList (L ++ [.ask 0 0]) (M.initDom p_term) none) (M.code p_term) hw 0 t
      (idxList L.length [.ask 0 0]) := by
  have hem : Emits (Execution.ofList (L ++ [.ask 0 0]) (M.initDom p_term) none) hw
      (fun ins' => hw.dur ins' 0 (t.view ins')) 0 L.length (t.atJoin (M.code p_term).joinAt)
      (.ask 0) (.ask 0 0) (t.atJoin (M.code p_term).joinAt).next := by
    have h := Emits.ask (x := Execution.ofList (L ++ [.ask 0 0]) (M.initDom p_term) none)
      (hw := hw) (dur := fun ins' => hw.dur ins' 0 (t.view ins')) (c := 0) (i := L.length)
      (t := t.atJoin (M.code p_term).joinAt) 0
    rwa [hreg0] at h
  have hforms : ∀ e ∈ [.ask 0 0], termTailForm e := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact Or.inl rfl
  exact Thread.emit 0 0 hown hinstr hem
    (domainAt_append_term (M := M) hL hforms L.length) (Thread.done _)

/-- From a control standing at the stop owing nothing, the end of the context alone
    extends the thread by one event. -/
theorem thread_append_stop_term {M : CodeModel} {L : List Ev}
    (hL : ∀ e ∈ L, termBEventForm e) {t : TCtl}
    (hown : t.owed = none) (hinstr : (M.code p_term).instr t.pc = some .stop) {hw : Hw} :
    Thread (Execution.ofList (L ++ [.endCtx 0]) (M.initDom p_term) none) (M.code p_term) hw 0 t
      (idxList L.length [.endCtx 0]) := by
  have hforms : ∀ e ∈ [.endCtx 0], termTailForm e := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have htail : StopTail (Execution.ofList (L ++ [.endCtx 0]) (M.initDom p_term) none) hw 0 0 t
      [] :=
    ⟨fun p hp => (List.not_mem_nil hp).elim, fun p hp => (List.not_mem_nil hp).elim,
      fun p hp => (List.not_mem_nil hp).elim⟩
  exact Thread.stop 0 hown hinstr
    (domainAt_append_term (M := M) hL hforms L.length) htail

/-- From a control owing nothing, a silent instruction's tick and touch extend the thread
    by two events. -/
theorem thread_append_silent_term {M : CodeModel} {L : List Ev}
    (hL : ∀ e ∈ L, termBEventForm e) {t t' : TCtl} {ins : Instr}
    (hown : t.owed = none) (hinstr : (M.code p_term).instr t.pc = some ins)
    {hw : Hw} (hsil : ∀ (z : Execution) (n : Nat),
      Silent z hw.hash 0 n (t.atJoin (M.code p_term).joinAt) ins t') :
    ∃ tickEv touchEv,
      Thread (Execution.ofList (L ++ [tickEv, touchEv]) (M.initDom p_term) none)
          (M.code p_term) hw 0 t (idxList L.length [tickEv, touchEv]) ∧
        tickEv = .tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins))
          ins.readsArrival ∧
        touchEv = .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins)) ∧
        termTailForm tickEv ∧ termTailForm touchEv := by
  refine ⟨.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins)) ins.readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) ins
      (t.touchOf t' ins)), ?_, rfl, rfl,
    Or.inr (Or.inl ⟨_, _, rfl⟩), Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))⟩
  have hforms : ∀ e ∈ [.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins))
        ins.readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))], termTailForm e := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  have huarch0 : (Execution.ofList (L ++ [.tick 0
        (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins)) ins.readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) ins
        (t.touchOf t' ins))]) (M.initDom p_term) none).uarchAt L.length (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := uarchAt_append_take_term
  have huarch1 : (Execution.ofList (L ++ [.tick 0
        (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins)) ins.readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) ins
        (t.touchOf t' ins))]) (M.initDom p_term) none).uarchAt (L.length + 1)
        (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (L := L)
      (tail := [.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins))
          ins.readsArrival, .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))])
      (dom0 := M.initDom p_term) (dur := none) 1 (hw.timingCell 0)
    rw [h1]
    have htake : ([.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins))
          ins.readsArrival, .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))] : List Ev).take 1 =
        [.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins)) ins.readsArrival] := rfl
    rw [htake]
    exact cellFold_append_single_none rfl
  refine Thread.silent 0 (cellFold (hw.timingCell 0) L) hown hinstr (hsil _ _)
    (domainAt_append_term (M := M) hL hforms _) ?_
  have hderTouch : Thread (Execution.ofList
        (L ++ [.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins))
            ins.readsArrival, .touch 0 (hw.timingCell 0)
            (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))])
        (M.initDom p_term) none) (M.code p_term) hw 0
        {t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩}
        (((L.length + 1, .touch 0 (hw.timingCell 0) (hw.touch
          ((Execution.ofList (L ++ [.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L)
              (t.view ins)) ins.readsArrival, .touch 0 (hw.timingCell 0)
              (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))])
            (M.initDom p_term) none).uarchAt (L.length + 1) (hw.timingCell 0)) ins
          (t.touchOf t' ins))) :: idxList (L.length + 2) []) :=
    Thread.touch (t := {t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩})
      (p := ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩) rfl rfl (Thread.done _)
  have hevEqTouch : (((L.length + 1, .touch 0 (hw.timingCell 0) (hw.touch
          ((Execution.ofList (L ++ [.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L)
              (t.view ins)) ins.readsArrival, .touch 0 (hw.timingCell 0)
              (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))])
            (M.initDom p_term) none).uarchAt (L.length + 1) (hw.timingCell 0)) ins
          (t.touchOf t' ins))) :: idxList (L.length + 2) []) =
        idxList (L.length + 1) [.touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))] := by
    show (((L.length + 1, .touch 0 (hw.timingCell 0) (hw.touch
          ((Execution.ofList (L ++ [.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L)
              (t.view ins)) ins.readsArrival, .touch 0 (hw.timingCell 0)
              (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))])
            (M.initDom p_term) none).uarchAt (L.length + 1) (hw.timingCell 0)) ins
          (t.touchOf t' ins))) :: idxList (L.length + 2) []) =
        ((L.length + 1, .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))) ::
          idxList (L.length + 2) [])
    rw [huarch1]
  rw [hevEqTouch] at hderTouch
  have hderTick : Thread (Execution.ofList
        (L ++ [.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins))
            ins.readsArrival, .touch 0 (hw.timingCell 0)
            (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))])
        (M.initDom p_term) none) (M.code p_term) hw 0
        {t' with owed := some {ins, t.view ins, t.touchOf t' ins, hw.timingCell 0,
          cellFold (hw.timingCell 0) L, false}}
        (((L.length, .tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins))
            ins.readsArrival)) ::
          idxList (L.length + 1) [.touch 0 (hw.timingCell 0)
            (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))]) :=
    Thread.tick (t := {t' with owed := some {ins, t.view ins, t.touchOf t' ins,
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false}})
      (p := {ins, t.view ins, t.touchOf t' ins, hw.timingCell 0,
        cellFold (hw.timingCell 0) L, false}) rfl rfl huarch0 hderTouch
  have hevEq : (((L.length, .tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins))
          ins.readsArrival)) ::
        idxList (L.length + 1) [.touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))]) =
      idxList L.length [.tick 0 (hw.dur ins (cellFold (hw.timingCell 0) L) (t.view ins))
        ins.readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) ins (t.touchOf t' ins))] := rfl
  rwa [hevEq] at hderTick

end Gabbro.Core.Goal.M1.ProbB
