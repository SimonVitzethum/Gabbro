module

public import Core.Trusted.Proofs.K3.PG.DoneB
public import Core.Trusted.Proofs.K3.PG.CtrlRelB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Appending the next events to a finished thread of `p0` (assignment K3-PG): from the control
  a thread of context `0` has reached, either the events to its next send (`sendMode = true`)
  or its next single event (`sendMode = false`) extend it in the execution built by appending
  to the event list. The appended tick of an instruction the thread still owes is charged to
  the timing-cell state the appended list has reached, whatever state the original pending
  named: only a tick already present in the thread fixes that state.
-/

/-- Appending to a finished thread of `p0`. -/
theorem thread_done_append {h : Hw} (hrows : M0.rowsHold p0 h) (hcpu : h.cpuFaults = false)
    {y : Execution} (hyE : M0.execsB p0 h y) (sendMode : Bool) {t : TCtl} (ht : BInvD h t) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧
      (∀ e ∈ tail, YEvForm e) ∧
      (sendMode = true → ∃ k : Nat, tail[k]? = some sendEvN) ∧
      (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
        (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (evList y ++ tail) (M0.initDom p0) none) (M0.code p0) h 0 tu
        (idxList (evList y).length tail) := by
  have hWF : y.WellFormed := hyE.1.1
  have hLforms : ∀ e ∈ evList y, BEventForm e := bform_evList hrows hyE
  have hdomZ : ∀ (tail : List Ev), (∀ e ∈ tail, YEvForm e) → ∀ i,
      (Execution.ofList (evList y ++ tail) (M0.initDom p0) none).DomainAt 0 i 0 :=
    fun tail ht i => domainAt_append_bform hLforms (fun e he => yEvForm_bform (ht e he)) i
  have hcell : ∀ p : Pending, t.owed = some p → p.cell = h.timingCell 0 :=
    fun p hp => (ht.2 p hp).1
  rcases bInvD_phase ht with ⟨-, hpc, h0⟩ | ⟨-, hpc, h0⟩ |
    ⟨p, h0, hins, htk, hpc, -⟩ | ⟨p, h0, hins, htk, hpc, -⟩ |
    ⟨p, h0, hins, htk, hpc, -⟩ | ⟨p, h0, hins, htk, hpc, -⟩
  · -- At the send, owing nothing.
    refine ⟨t, [sendEvN], Or.inl rfl, ?_, ?_, ?_, ?_,
      thread_append_send hLforms ht.1 h0 hpc⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inl rfl
    · intro _
      exact ⟨0, rfl⟩
    · intro _
      exact ⟨sendEvN, rfl, rfl, Or.inl acts_sendEvN_pg⟩
    · intro e he hcr
      subst hcr
      simp only [List.mem_singleton] at he
      simp only [sendEvN, reduceCtorEq] at he
  · -- At the jump, owing nothing.
    by_cases hm : sendMode = true
    · obtain ⟨tickJ, touchJ, hthJ, hTickJ, hTouchJ⟩ :=
        thread_append_jump (hw := h) hLforms ht.1 h0 hpc
      refine ⟨t, [tickJ, touchJ, sendEvN], Or.inl rfl, ?_, ?_, ?_, ?_, hthJ⟩
      · intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · rw [hTickJ]
          exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · rw [hTouchJ]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inl rfl
      · intro _
        exact ⟨2, rfl⟩
      · intro hfalse
        rw [hm] at hfalse
        cases hfalse
      · intro e he hcr
        subst hcr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rw [hTickJ, hTouchJ] at he
        simp only [sendEvN, reduceCtorEq] at he
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      have hformsJ : ∀ e ∈ [Ev.tick 0
          (h.dur (Instr.jump 0) (cellFold (h.timingCell 0) (evList y)) (t.view (Instr.jump 0)))
          (Instr.jump 0).readsArrival], YEvForm e := by
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      have hder : Thread (Execution.ofList (evList y ++ [Ev.tick 0
            (h.dur (Instr.jump 0) (cellFold (h.timingCell 0) (evList y)) (t.view (Instr.jump 0)))
            (Instr.jump 0).readsArrival]) (M0.initDom p0) none) (M0.code p0) h 0 t
          (idxList (evList y).length [Ev.tick 0
            (h.dur (Instr.jump 0) (cellFold (h.timingCell 0) (evList y)) (t.view (Instr.jump 0)))
            (Instr.jump 0).readsArrival]) :=
        by
          refine Thread.silent 0 (cellFold (h.timingCell 0) (evList y)) h0
            (instr_jump_of_pc_one hpc) (Silent.jump 0) (hdomZ _ hformsJ _) ?_
          refine Thread.tick (p := ⟨Instr.jump 0, t.view (Instr.jump 0),
            t.touchOf ((fun s : TCtl => {s with pc := 0}) (t.atJoin (M0.code p0).joinAt))
              (Instr.jump 0), h.timingCell 0, cellFold (h.timingCell 0) (evList y),
            false⟩) rfl rfl ?_ ?_
          · exact uarchAt_append_take
          · exact Thread.done _
      refine ⟨t, [Ev.tick 0
          (h.dur (Instr.jump 0) (cellFold (h.timingCell 0) (evList y)) (t.view (Instr.jump 0)))
          (Instr.jump 0).readsArrival], Or.inl rfl, hformsJ, ?_, ?_, ?_, hder⟩
      · intro htrue
        rw [hmfalse] at htrue
        cases htrue
      · intro _
        exact ⟨_, rfl, rfl, Or.inl (acts_tick_pg _ _)⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton] at he
        simp only [sendEvN, reduceCtorEq] at he
  · -- Owing the send's tick.
    have hcellp : p.cell = h.timingCell 0 := hcell p h0
    set tickS : Ev := .tick 0 (h.dur p.ins (cellFold p.cell (evList y)) p.view)
      p.ins.readsArrival with hTickSdef
    set touchS : Ev := .touch 0 p.cell (h.touch (cellFold p.cell (evList y))
      p.ins p.touch) with hTouchSdef
    have hCtrlRel : CtrlRel t
        {t with owed := some {p with w := cellFold p.cell (evList y)}} :=
      Or.inr ⟨p, {p with w := cellFold p.cell (evList y)}, h0, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun ht' => by rw [htk] at ht'; cases ht'⟩
    have hu1 : BInv {t with owed := none} := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := ht.1
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨rfl, Or.inr hpc⟩⟩
    have hL'' : ∀ e ∈ evList y ++ [tickS, touchS], BEventForm e := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact hLforms e h
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · rw [hTickSdef]
          exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · rw [hTouchSdef]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    by_cases hm : sendMode = true
    · obtain ⟨tickJ, touchJ, hthJ, hTickJ, hTouchJ⟩ :=
        thread_append_jump (hw := h) (L := evList y ++ [tickS, touchS]) hL'' hu1 rfl hpc
      have hList2 : (evList y ++ [tickS, touchS]) ++ [tickJ, touchJ, sendEvN] =
          evList y ++ [tickS, touchS, tickJ, touchJ, sendEvN] :=
        List.append_assoc _ _ _
      have hLen2 : List.length (evList y ++ [tickS, touchS]) = (evList y).length + 2 := by
        rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
      rw [hList2, hLen2] at hthJ
      have huarch1 : (Execution.ofList (evList y ++ [tickS, touchS, tickJ, touchJ, sendEvN])
            (M0.initDom p0) none).uarchAt ((evList y).length + 1) p.cell =
          cellFold p.cell (evList y) := by
        have h1 := uarchAt_append_add (L := evList y)
          (tail := [tickS, touchS, tickJ, touchJ, sendEvN]) 1 p.cell
        rw [h1]
        exact cellFold_append_single_none rfl
      have hderTouch : Thread (Execution.ofList
            (evList y ++ [tickS, touchS, tickJ, touchJ, sendEvN]) (M0.initDom p0) none)
          (M0.code p0) h 0
          {t with owed := some {p with w := cellFold p.cell (evList y), ticked := true}}
          (((evList y).length + 1, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [tickS, touchS, tickJ, touchJ, sendEvN])
              (M0.initDom p0) none).uarchAt ((evList y).length + 1) p.cell)
            p.ins p.touch)) ::
            idxList ((evList y).length + 2) [tickJ, touchJ, sendEvN]) :=
        Thread.touch (t := {t with owed := some {p with w := cellFold p.cell (evList y), ticked := true}})
          (p := {p with w := cellFold p.cell (evList y), ticked := true}) rfl rfl hthJ
      have hevEqTouch : (((evList y).length + 1, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [tickS, touchS, tickJ, touchJ, sendEvN])
              (M0.initDom p0) none).uarchAt ((evList y).length + 1) p.cell)
            p.ins p.touch)) ::
            idxList ((evList y).length + 2) [tickJ, touchJ, sendEvN]) =
          (((evList y).length + 1, touchS) ::
            idxList ((evList y).length + 2) [tickJ, touchJ, sendEvN]) := by
        rw [huarch1, hTouchSdef]
      rw [hevEqTouch] at hderTouch
      have huarch0 : (Execution.ofList (evList y ++ [tickS, touchS, tickJ, touchJ, sendEvN])
            (M0.initDom p0) none).uarchAt (evList y).length p.cell =
          cellFold p.cell (evList y) := uarchAt_append_take
      have hderTick : Thread (Execution.ofList
            (evList y ++ [tickS, touchS, tickJ, touchJ, sendEvN]) (M0.initDom p0) none)
          (M0.code p0) h 0 {t with owed := some {p with w := cellFold p.cell (evList y)}}
          (((evList y).length, tickS) :: ((evList y).length + 1, touchS) ::
            idxList ((evList y).length + 2) [tickJ, touchJ, sendEvN]) :=
        Thread.tick (t := {t with owed := some {p with w := cellFold p.cell (evList y)}})
          (p := {p with w := cellFold p.cell (evList y)}) rfl htk huarch0 hderTouch
      refine ⟨{t with owed := some {p with w := cellFold p.cell (evList y)}},
        [tickS, touchS, tickJ, touchJ, sendEvN], hCtrlRel, ?_, ?_, ?_, ?_, hderTick⟩
      · intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · rw [hTickSdef]
          exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · rw [hTouchSdef]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · rw [hTickJ]
          exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · rw [hTouchJ]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inl rfl
      · intro _
        exact ⟨4, rfl⟩
      · intro hfalse
        rw [hm] at hfalse
        cases hfalse
      · intro e he hcr
        subst hcr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rw [hTickSdef, hTouchSdef, hTickJ, hTouchJ] at he
        simp only [sendEvN, reduceCtorEq] at he
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      have huarch0 : (Execution.ofList (evList y ++ [tickS]) (M0.initDom p0) none).uarchAt
            (evList y).length p.cell = cellFold p.cell (evList y) := uarchAt_append_take
      have hderTick : Thread (Execution.ofList (evList y ++ [tickS]) (M0.initDom p0) none)
          (M0.code p0) h 0 {t with owed := some {p with w := cellFold p.cell (evList y)}}
          (idxList (evList y).length [tickS]) :=
        Thread.tick (t := {t with owed := some {p with w := cellFold p.cell (evList y)}})
          (p := {p with w := cellFold p.cell (evList y)}) rfl htk huarch0 (Thread.done _)
      refine ⟨{t with owed := some {p with w := cellFold p.cell (evList y)}}, [tickS],
        hCtrlRel, ?_, ?_, ?_, ?_, hderTick⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        rw [hTickSdef]
        exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · intro htrue
        rw [hmfalse] at htrue
        cases htrue
      · intro _
        refine ⟨tickS, rfl, ?_, Or.inl ?_⟩
        · rfl
        · rw [hTickSdef]
          exact acts_tick_pg _ _
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton] at he
        rw [hTickSdef] at he
        simp only [sendEvN, reduceCtorEq] at he
  · -- Owing the send's touch.
    set touchS : Ev := .touch 0 p.cell (h.touch (cellFold p.cell (evList y))
      p.ins p.touch) with hTouchSdef
    have hu1 : BInv {t with owed := none} := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := ht.1
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨rfl, Or.inr hpc⟩⟩
    by_cases hm : sendMode = true
    · have hL'' : ∀ e ∈ evList y ++ [touchS], BEventForm e := by
        intro e he
        rcases List.mem_append.mp he with hh | hh
        · exact hLforms e hh
        · simp only [List.mem_singleton] at hh
          subst hh
          rw [hTouchSdef]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      obtain ⟨tickJ, touchJ, hthJ, hTickJ, hTouchJ⟩ :=
        thread_append_jump (hw := h) (L := evList y ++ [touchS]) hL'' hu1 rfl hpc
      have hList3 : (evList y ++ [touchS]) ++ [tickJ, touchJ, sendEvN] =
          evList y ++ [touchS, tickJ, touchJ, sendEvN] :=
        List.append_assoc _ _ _
      have hLen3 : List.length (evList y ++ [touchS]) = (evList y).length + 1 := by
        rw [List.length_append, List.length_singleton]
      rw [hList3, hLen3] at hthJ
      have huarch0 : (Execution.ofList (evList y ++ [touchS, tickJ, touchJ, sendEvN])
            (M0.initDom p0) none).uarchAt (evList y).length p.cell =
          cellFold p.cell (evList y) := uarchAt_append_take
      have hder : Thread (Execution.ofList (evList y ++ [touchS, tickJ, touchJ, sendEvN])
            (M0.initDom p0) none) (M0.code p0) h 0 t
          (((evList y).length, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [touchS, tickJ, touchJ, sendEvN])
              (M0.initDom p0) none).uarchAt (evList y).length p.cell)
            p.ins p.touch)) ::
            idxList ((evList y).length + 1) [tickJ, touchJ, sendEvN]) :=
        Thread.touch h0 htk hthJ
      have hevEq : (((evList y).length, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [touchS, tickJ, touchJ, sendEvN])
              (M0.initDom p0) none).uarchAt (evList y).length p.cell)
            p.ins p.touch)) ::
            idxList ((evList y).length + 1) [tickJ, touchJ, sendEvN]) =
          (((evList y).length, touchS) ::
            idxList ((evList y).length + 1) [tickJ, touchJ, sendEvN]) := by
        rw [huarch0, hTouchSdef]
      rw [hevEq] at hder
      refine ⟨t, [touchS, tickJ, touchJ, sendEvN], Or.inl rfl, ?_, ?_, ?_, ?_, hder⟩
      · intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · rw [hTouchSdef]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · rw [hTickJ]
          exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · rw [hTouchJ]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inl rfl
      · intro _
        exact ⟨3, rfl⟩
      · intro hfalse
        rw [hm] at hfalse
        cases hfalse
      · intro e he hcr
        subst hcr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rw [hTouchSdef, hTickJ, hTouchJ] at he
        simp only [sendEvN, reduceCtorEq] at he
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      have huarch0 : (Execution.ofList (evList y ++ [touchS]) (M0.initDom p0) none).uarchAt
            (evList y).length p.cell = cellFold p.cell (evList y) := uarchAt_append_take
      have hder : Thread (Execution.ofList (evList y ++ [touchS]) (M0.initDom p0) none)
          (M0.code p0) h 0 t
          (((evList y).length, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [touchS]) (M0.initDom p0) none).uarchAt
              (evList y).length p.cell) p.ins p.touch)) :: []) :=
        Thread.touch h0 htk (Thread.done _)
      have hevEq : (((evList y).length, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [touchS]) (M0.initDom p0) none).uarchAt
              (evList y).length p.cell) p.ins p.touch)) :: []) =
          idxList (evList y).length [touchS] := by
        show (((evList y).length, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [touchS]) (M0.initDom p0) none).uarchAt
              (evList y).length p.cell) p.ins p.touch)) :: []) =
          (((evList y).length, touchS) :: [])
        rw [huarch0, hTouchSdef]
      rw [hevEq] at hder
      refine ⟨t, [touchS], Or.inl rfl, ?_, ?_, ?_, ?_, hder⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        rw [hTouchSdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · intro htrue
        rw [hmfalse] at htrue
        cases htrue
      · intro _
        refine ⟨touchS, rfl, ?_, Or.inr ?_⟩
        · rfl
        · exact ⟨p.cell, h.touch (cellFold p.cell (evList y)) p.ins p.touch,
            by rw [hTouchSdef]⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton] at he
        rw [hTouchSdef] at he
        simp only [sendEvN, reduceCtorEq] at he
  · -- Owing the jump's tick.
    set tickJ2 : Ev := .tick 0 (h.dur p.ins (cellFold p.cell (evList y)) p.view)
      p.ins.readsArrival with hTickJ2def
    set touchJ2 : Ev := .touch 0 p.cell (h.touch (cellFold p.cell (evList y))
      p.ins p.touch) with hTouchJ2def
    have hCtrlRel : CtrlRel t
        {t with owed := some {p with w := cellFold p.cell (evList y)}} :=
      Or.inr ⟨p, {p with w := cellFold p.cell (evList y)}, h0, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun ht' => by rw [htk] at ht'; cases ht'⟩
    have hu1 : BInv {t with owed := none} := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := ht.1
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨rfl, Or.inl hpc⟩⟩
    have hL'' : ∀ e ∈ evList y ++ [tickJ2, touchJ2], BEventForm e := by
      intro e he
      rcases List.mem_append.mp he with hh | hh
      · exact hLforms e hh
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · rw [hTickJ2def]
          exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · rw [hTouchJ2def]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    by_cases hm : sendMode = true
    · have hH1 := thread_append_send (hw := h) (L := evList y ++ [tickJ2, touchJ2])
        hL'' hu1 rfl hpc
      have hList4 : (evList y ++ [tickJ2, touchJ2]) ++ [sendEvN] =
          evList y ++ [tickJ2, touchJ2, sendEvN] :=
        List.append_assoc _ _ _
      have hLen4 : List.length (evList y ++ [tickJ2, touchJ2]) = (evList y).length + 2 := by
        rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
      rw [hList4, hLen4] at hH1
      have huarch1 : (Execution.ofList (evList y ++ [tickJ2, touchJ2, sendEvN])
            (M0.initDom p0) none).uarchAt ((evList y).length + 1) p.cell =
          cellFold p.cell (evList y) := by
        have h1 := uarchAt_append_add (L := evList y)
          (tail := [tickJ2, touchJ2, sendEvN]) 1 p.cell
        rw [h1]
        exact cellFold_append_single_none rfl
      have hderTouch : Thread (Execution.ofList (evList y ++ [tickJ2, touchJ2, sendEvN])
            (M0.initDom p0) none) (M0.code p0) h 0
          {t with owed := some {p with w := cellFold p.cell (evList y), ticked := true}}
          (((evList y).length + 1, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [tickJ2, touchJ2, sendEvN])
              (M0.initDom p0) none).uarchAt ((evList y).length + 1) p.cell)
            p.ins p.touch)) ::
            idxList ((evList y).length + 2) [sendEvN]) :=
        Thread.touch (t := {t with owed := some {p with w := cellFold p.cell (evList y), ticked := true}})
          (p := {p with w := cellFold p.cell (evList y), ticked := true}) rfl rfl hH1
      have hevEqTouch : (((evList y).length + 1, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [tickJ2, touchJ2, sendEvN])
              (M0.initDom p0) none).uarchAt ((evList y).length + 1) p.cell)
            p.ins p.touch)) ::
            idxList ((evList y).length + 2) [sendEvN]) =
          (((evList y).length + 1, touchJ2) ::
            idxList ((evList y).length + 2) [sendEvN]) := by
        rw [huarch1, hTouchJ2def]
      rw [hevEqTouch] at hderTouch
      have huarch0 : (Execution.ofList (evList y ++ [tickJ2, touchJ2, sendEvN])
            (M0.initDom p0) none).uarchAt (evList y).length p.cell =
          cellFold p.cell (evList y) := uarchAt_append_take
      have hderTick : Thread (Execution.ofList (evList y ++ [tickJ2, touchJ2, sendEvN])
            (M0.initDom p0) none) (M0.code p0) h 0
          {t with owed := some {p with w := cellFold p.cell (evList y)}}
          (((evList y).length, tickJ2) :: ((evList y).length + 1, touchJ2) ::
            idxList ((evList y).length + 2) [sendEvN]) :=
        Thread.tick (t := {t with owed := some {p with w := cellFold p.cell (evList y)}})
          (p := {p with w := cellFold p.cell (evList y)}) rfl htk huarch0 hderTouch
      refine ⟨{t with owed := some {p with w := cellFold p.cell (evList y)}},
        [tickJ2, touchJ2, sendEvN], hCtrlRel, ?_, ?_, ?_, ?_, hderTick⟩
      · intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · rw [hTickJ2def]
          exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · rw [hTouchJ2def]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inl rfl
      · intro _
        exact ⟨2, rfl⟩
      · intro hfalse
        rw [hm] at hfalse
        cases hfalse
      · intro e he hcr
        subst hcr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rw [hTickJ2def, hTouchJ2def] at he
        simp only [sendEvN, reduceCtorEq] at he
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      have huarch0 : (Execution.ofList (evList y ++ [tickJ2]) (M0.initDom p0) none).uarchAt
            (evList y).length p.cell = cellFold p.cell (evList y) := uarchAt_append_take
      have hderTick : Thread (Execution.ofList (evList y ++ [tickJ2]) (M0.initDom p0) none)
          (M0.code p0) h 0 {t with owed := some {p with w := cellFold p.cell (evList y)}}
          (idxList (evList y).length [tickJ2]) :=
        Thread.tick (t := {t with owed := some {p with w := cellFold p.cell (evList y)}})
          (p := {p with w := cellFold p.cell (evList y)}) rfl htk huarch0 (Thread.done _)
      refine ⟨{t with owed := some {p with w := cellFold p.cell (evList y)}}, [tickJ2],
        hCtrlRel, ?_, ?_, ?_, ?_, hderTick⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        rw [hTickJ2def]
        exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · intro htrue
        rw [hmfalse] at htrue
        cases htrue
      · intro _
        refine ⟨tickJ2, rfl, ?_, Or.inl ?_⟩
        · rfl
        · rw [hTickJ2def]
          exact acts_tick_pg _ _
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton] at he
        rw [hTickJ2def] at he
        simp only [sendEvN, reduceCtorEq] at he
  · -- Owing the jump's touch.
    set touchJ2 : Ev := .touch 0 p.cell (h.touch (cellFold p.cell (evList y))
      p.ins p.touch) with hTouchJ2def
    by_cases hm : sendMode = true
    · obtain ⟨touchJ2', hthJ, hTouchJ2'⟩ :=
        thread_append_touch_jump (hw := h) hLforms ht.1 h0 htk hpc
      have hteq : touchJ2' = touchJ2 := by
        rw [hTouchJ2', hTouchJ2def, hins]
      subst hteq
      refine ⟨t, [touchJ2, sendEvN], Or.inl rfl, ?_, ?_, ?_, ?_, hthJ⟩
      · intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [hTouchJ2def]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inl rfl
      · intro _
        exact ⟨1, rfl⟩
      · intro hfalse
        rw [hm] at hfalse
        cases hfalse
      · intro e he hcr
        subst hcr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rw [hTouchJ2def] at he
        simp only [sendEvN, reduceCtorEq] at he
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      have huarch0 : (Execution.ofList (evList y ++ [touchJ2]) (M0.initDom p0) none).uarchAt
            (evList y).length p.cell = cellFold p.cell (evList y) := uarchAt_append_take
      have hder : Thread (Execution.ofList (evList y ++ [touchJ2]) (M0.initDom p0) none)
          (M0.code p0) h 0 t
          (((evList y).length, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [touchJ2]) (M0.initDom p0) none).uarchAt
              (evList y).length p.cell) p.ins p.touch)) :: []) :=
        Thread.touch h0 htk (Thread.done _)
      have hevEq : (((evList y).length, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [touchJ2]) (M0.initDom p0) none).uarchAt
              (evList y).length p.cell) p.ins p.touch)) :: []) =
          idxList (evList y).length [touchJ2] := by
        show (((evList y).length, .touch 0 p.cell (h.touch
            ((Execution.ofList (evList y ++ [touchJ2]) (M0.initDom p0) none).uarchAt
              (evList y).length p.cell) p.ins p.touch)) :: []) =
          (((evList y).length, touchJ2) :: [])
        rw [huarch0, hTouchJ2def]
      rw [hevEq] at hder
      refine ⟨t, [touchJ2], Or.inl rfl, ?_, ?_, ?_, ?_, hder⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        rw [hTouchJ2def]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · intro htrue
        rw [hmfalse] at htrue
        cases htrue
      · intro _
        refine ⟨touchJ2, rfl, ?_, Or.inr ?_⟩
        · rfl
        · exact ⟨p.cell, h.touch (cellFold p.cell (evList y)) p.ins p.touch,
            by rw [hTouchJ2def]⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton] at he
        rw [hTouchJ2def] at he
        simp only [sendEvN, reduceCtorEq] at he