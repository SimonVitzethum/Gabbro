module

public import Core.Trusted.Proofs.K3.M1.FamB5.DoneAppendF1B
public import Core.Trusted.Proofs.K3.M1.FamB5.DoneJumpF1B
public import Core.Trusted.Proofs.K3.PG.CtrlRelB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4

/-!
  Appending the next events to a finished thread at a family program (assignment K3-W1e):
  from the control a thread of context `0` has reached (kept in `f1BInv`), either the
  events to its next send (`sendMode = true`) or its next single event
  (`sendMode = false`) extend it in the execution built by appending to the event list.
  The appended tick of an instruction the thread still owes is charged to the timing
  cell state the appended list has reached. The `p0` originals are
  `Proofs/K3/PG/DoneAppendB.lean` and `DoneJumpB.lean`.
  -/

/-- Appending to a finished thread at a family program. -/
theorem f1_thread_done_append {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (Instr.jump head) else none)
    (hdom0 : (M.initDom p) 0 = 0) {h : Hw} {y : Execution}
    (hLforms : ∀ e ∈ evList y, f1BEventForm head lbl ch qlab e)
    (sendMode : Bool) {t : TCtl} (ht : f1BInv head lbl ch t) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧
      (∀ e ∈ tail, f1YEvForm lbl ch qlab e) ∧
      (sendMode = true → ∃ k : Nat, tail[k]? = some (f1SendEv lbl ch)) ∧
      (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
        (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom p) none) (M.code p) h 0 tu
        (idxList (evList y).length tail) := by
  have hdomZ : ∀ (tail : List Ev), (∀ e ∈ tail, f1YEvForm lbl ch qlab e) → ∀ i,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).DomainAt 0 i 0 :=
    fun tail ht' i => f1_domainAt_append hdom0 hLforms ht' i
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, howed⟩ := ht
  have ht' : f1BInv head lbl ch t := ⟨h1, h2, h3, h4, h5, h6, h7, h8, howed⟩
  rcases howed with ⟨h0, hpc | hpc⟩ | ⟨pd, h0, hins, htk, hpc⟩ |
    ⟨pd, h0, hins, htk, hpc⟩ | ⟨pd, h0, hins, htk, hpc⟩ | ⟨pd, h0, hins, htk, hpc⟩
  · -- At the send, owing nothing.
    refine ⟨t, [f1SendEv lbl ch], Or.inl rfl, ?_, ?_, ?_, ?_,
      f1_thread_append_send (M := M) (p := p) hInstrF hdom0 hLforms ht' h0 hpc⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inl rfl
    · intro _
      exact ⟨0, rfl⟩
    · intro _
      exact ⟨f1SendEv lbl ch, rfl, rfl, Or.inl rfl⟩
    · intro e he hcr
      subst hcr
      simp only [List.mem_singleton] at he
      simp only [f1SendEv, reduceCtorEq, or_false] at he
  · -- At the jump, owing nothing.
    by_cases hm : sendMode = true
    · obtain ⟨tickJ, touchJ, hthJ, hTickJ, hTouchJ⟩ :=
        f1_thread_append_jump (M := M) (p := p) hInstrF hdom0 hLforms ht' h0 hpc
      refine ⟨t, [tickJ, touchJ, f1SendEv lbl ch], Or.inl rfl, ?_, ?_, ?_, ?_, hthJ⟩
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
        simp only [f1SendEv, reduceCtorEq, or_false] at he
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      have hformsJ : ∀ e ∈ [Ev.tick 0
          (h.dur (Instr.jump head) (cellFold (h.timingCell 0) (evList y)) (t.view (Instr.jump head)))
          (Instr.jump head).readsArrival], f1YEvForm lbl ch qlab e := by
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      have hder : Thread (Execution.ofList (evList y ++ [Ev.tick 0
            (h.dur (Instr.jump head) (cellFold (h.timingCell 0) (evList y)) (t.view (Instr.jump head)))
            (Instr.jump head).readsArrival]) (M.initDom p) none) (M.code p) h 0 t
          (idxList (evList y).length [Ev.tick 0
            (h.dur (Instr.jump head) (cellFold (h.timingCell 0) (evList y)) (t.view (Instr.jump head)))
            (Instr.jump head).readsArrival]) := by
        refine Thread.silent 0 (cellFold (h.timingCell 0) (evList y)) h0
          (f1_instr_jump_of_pc hInstrF hpc) (Silent.jump head) (hdomZ _ hformsJ _) ?_
        refine Thread.tick (p := ⟨.jump head, t.view (Instr.jump head),
          t.touchOf {t.atJoin (M.code p).joinAt with pc := head} (Instr.jump head),
            h.timingCell 0, cellFold (h.timingCell 0) (evList y), false⟩) rfl rfl ?_
          (Thread.done _)
        exact f1_uarchAt_append_take
      refine ⟨t, [Ev.tick 0
          (h.dur (Instr.jump head) (cellFold (h.timingCell 0) (evList y)) (t.view (Instr.jump head)))
          (Instr.jump head).readsArrival], Or.inl rfl, hformsJ, ?_, ?_, ?_, hder⟩
      · intro htrue
        rw [hmfalse] at htrue
        cases htrue
      · intro _
        exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton] at he
        simp only [f1SendEv, reduceCtorEq, or_false] at he
  · -- Owing the send's tick.
    set tickS : Ev := .tick 0 (h.dur pd.ins (cellFold pd.cell (evList y)) pd.view)
      pd.ins.readsArrival with hTickSdef
    set touchS : Ev := .touch 0 pd.cell (h.touch (cellFold pd.cell (evList y))
      pd.ins pd.touch) with hTouchSdef
    have hCtrlRel : CtrlRel t
        {t with owed := some {pd with w := cellFold pd.cell (evList y)}} :=
      Or.inr ⟨pd, {pd with w := cellFold pd.cell (evList y)}, h0, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, fun ht' => by rw [htk] at ht'; cases ht'⟩
    have hu1 : f1BInv head lbl ch {t with owed := none} :=
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨rfl, Or.inr hpc⟩⟩
    have hL'' : ∀ e ∈ evList y ++ [tickS, touchS], f1BEventForm head lbl ch qlab e := by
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
        f1_thread_append_jump (M := M) (p := p) hInstrF hdom0
          (L := evList y ++ [tickS, touchS]) hL'' hu1 rfl hpc
      have hList2 : (evList y ++ [tickS, touchS]) ++ [tickJ, touchJ, f1SendEv lbl ch] =
          evList y ++ [tickS, touchS, tickJ, touchJ, f1SendEv lbl ch] :=
        List.append_assoc _ _ _
      have hLen2 : List.length (evList y ++ [tickS, touchS]) = (evList y).length + 2 := by
        rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
      rw [hList2, hLen2] at hthJ
      have huarch1 : (Execution.ofList (evList y ++ [tickS, touchS, tickJ, touchJ,
            f1SendEv lbl ch]) (M.initDom p) none).uarchAt ((evList y).length + 1) pd.cell =
          cellFold pd.cell (evList y) := by
        have h1' := f1_uarchAt_append_add (dom := M.initDom p) (L := evList y)
          (tail := [tickS, touchS, tickJ, touchJ, f1SendEv lbl ch]) 1 pd.cell
        rw [h1']
        exact cellFold_append_single_none rfl
      have hderTouch : Thread (Execution.ofList
            (evList y ++ [tickS, touchS, tickJ, touchJ, f1SendEv lbl ch]) (M.initDom p) none)
          (M.code p) h 0
          {t with owed := some {pd with w := cellFold pd.cell (evList y), ticked := true}}
          (((evList y).length + 1, .touch 0 pd.cell (h.touch
            ((Execution.ofList (evList y ++ [tickS, touchS, tickJ, touchJ, f1SendEv lbl ch])
              (M.initDom p) none).uarchAt ((evList y).length + 1) pd.cell)
            pd.ins pd.touch)) ::
            idxList ((evList y).length + 2) [tickJ, touchJ, f1SendEv lbl ch]) :=
        Thread.touch (t := {t with owed := some
            {pd with w := cellFold pd.cell (evList y), ticked := true}})
          (p := {pd with w := cellFold pd.cell (evList y), ticked := true}) rfl rfl hthJ
      have hevEqTouch : (((evList y).length + 1, .touch 0 pd.cell (h.touch
            ((Execution.ofList (evList y ++ [tickS, touchS, tickJ, touchJ, f1SendEv lbl ch])
              (M.initDom p) none).uarchAt ((evList y).length + 1) pd.cell)
            pd.ins pd.touch)) ::
            idxList ((evList y).length + 2) [tickJ, touchJ, f1SendEv lbl ch]) =
          (((evList y).length + 1, touchS) ::
            idxList ((evList y).length + 2) [tickJ, touchJ, f1SendEv lbl ch]) := by
        rw [huarch1, hTouchSdef]
      rw [hevEqTouch] at hderTouch
      have huarch0 : (Execution.ofList (evList y ++ [tickS, touchS, tickJ, touchJ,
            f1SendEv lbl ch]) (M.initDom p) none).uarchAt (evList y).length pd.cell =
          cellFold pd.cell (evList y) := f1_uarchAt_append_take
      have hderTick : Thread (Execution.ofList
            (evList y ++ [tickS, touchS, tickJ, touchJ, f1SendEv lbl ch]) (M.initDom p) none)
          (M.code p) h 0 {t with owed := some {pd with w := cellFold pd.cell (evList y)}}
          (((evList y).length, tickS) :: ((evList y).length + 1, touchS) ::
            idxList ((evList y).length + 2) [tickJ, touchJ, f1SendEv lbl ch]) :=
        Thread.tick (t := {t with owed := some {pd with w := cellFold pd.cell (evList y)}})
          (p := {pd with w := cellFold pd.cell (evList y)}) rfl htk huarch0 hderTouch
      refine ⟨{t with owed := some {pd with w := cellFold pd.cell (evList y)}},
        [tickS, touchS, tickJ, touchJ, f1SendEv lbl ch], hCtrlRel, ?_, ?_, ?_, ?_, hderTick⟩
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
        simp only [f1SendEv, reduceCtorEq, or_false] at he
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      have huarch0 : (Execution.ofList (evList y ++ [tickS]) (M.initDom p) none).uarchAt
            (evList y).length pd.cell = cellFold pd.cell (evList y) :=
        f1_uarchAt_append_take
      have hderTick : Thread (Execution.ofList (evList y ++ [tickS]) (M.initDom p) none)
          (M.code p) h 0 {t with owed := some {pd with w := cellFold pd.cell (evList y)}}
          (idxList (evList y).length [tickS]) :=
        Thread.tick (t := {t with owed := some {pd with w := cellFold pd.cell (evList y)}})
          (p := {pd with w := cellFold pd.cell (evList y)}) rfl htk huarch0 (Thread.done _)
      refine ⟨{t with owed := some {pd with w := cellFold pd.cell (evList y)}}, [tickS],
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
        simp only [f1SendEv, reduceCtorEq, or_false] at he
  · -- Owing the send's touch.
    set touchS : Ev := .touch 0 pd.cell (h.touch (cellFold pd.cell (evList y))
      pd.ins pd.touch) with hTouchSdef
    have hu1 : f1BInv head lbl ch {t with owed := none} :=
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨rfl, Or.inr hpc⟩⟩
    by_cases hm : sendMode = true
    · have hL'' : ∀ e ∈ evList y ++ [touchS], f1BEventForm head lbl ch qlab e := by
        intro e he
        rcases List.mem_append.mp he with hh | hh
        · exact hLforms e hh
        · simp only [List.mem_singleton] at hh
          subst hh
          rw [hTouchSdef]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      obtain ⟨tickJ, touchJ, hthJ, hTickJ, hTouchJ⟩ :=
        f1_thread_append_jump (M := M) (p := p) hInstrF hdom0
          (L := evList y ++ [touchS]) hL'' hu1 rfl hpc
      have hList3 : (evList y ++ [touchS]) ++ [tickJ, touchJ, f1SendEv lbl ch] =
          evList y ++ [touchS, tickJ, touchJ, f1SendEv lbl ch] :=
        List.append_assoc _ _ _
      have hLen3 : List.length (evList y ++ [touchS]) = (evList y).length + 1 := by
        rw [List.length_append, List.length_singleton]
      rw [hList3, hLen3] at hthJ
      have huarch0 : (Execution.ofList (evList y ++ [touchS, tickJ, touchJ, f1SendEv lbl ch])
            (M.initDom p) none).uarchAt (evList y).length pd.cell =
          cellFold pd.cell (evList y) := f1_uarchAt_append_take
      have hder : Thread (Execution.ofList (evList y ++ [touchS, tickJ, touchJ, f1SendEv lbl ch])
            (M.initDom p) none) (M.code p) h 0 t
          (((evList y).length, .touch 0 pd.cell (h.touch
            ((Execution.ofList (evList y ++ [touchS, tickJ, touchJ, f1SendEv lbl ch])
              (M.initDom p) none).uarchAt (evList y).length pd.cell)
            pd.ins pd.touch)) ::
            idxList ((evList y).length + 1) [tickJ, touchJ, f1SendEv lbl ch]) :=
        Thread.touch h0 htk hthJ
      have hevEq : (((evList y).length, .touch 0 pd.cell (h.touch
            ((Execution.ofList (evList y ++ [touchS, tickJ, touchJ, f1SendEv lbl ch])
              (M.initDom p) none).uarchAt (evList y).length pd.cell)
            pd.ins pd.touch)) ::
            idxList ((evList y).length + 1) [tickJ, touchJ, f1SendEv lbl ch]) =
          (((evList y).length, touchS) ::
            idxList ((evList y).length + 1) [tickJ, touchJ, f1SendEv lbl ch]) := by
        rw [huarch0, hTouchSdef]
      rw [hevEq] at hder
      refine ⟨t, [touchS, tickJ, touchJ, f1SendEv lbl ch], Or.inl rfl, ?_, ?_, ?_, ?_, hder⟩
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
        simp only [f1SendEv, reduceCtorEq, or_false] at he
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      have huarch0 : (Execution.ofList (evList y ++ [touchS]) (M.initDom p) none).uarchAt
            (evList y).length pd.cell = cellFold pd.cell (evList y) :=
        f1_uarchAt_append_take
      have hder : Thread (Execution.ofList (evList y ++ [touchS]) (M.initDom p) none)
          (M.code p) h 0 t
          (((evList y).length, .touch 0 pd.cell (h.touch
            ((Execution.ofList (evList y ++ [touchS]) (M.initDom p) none).uarchAt
              (evList y).length pd.cell) pd.ins pd.touch)) :: []) :=
        Thread.touch h0 htk (Thread.done _)
      have hevEq : (((evList y).length, .touch 0 pd.cell (h.touch
            ((Execution.ofList (evList y ++ [touchS]) (M.initDom p) none).uarchAt
              (evList y).length pd.cell) pd.ins pd.touch)) :: []) =
          idxList (evList y).length [touchS] := by
        show (((evList y).length, .touch 0 pd.cell (h.touch
            ((Execution.ofList (evList y ++ [touchS]) (M.initDom p) none).uarchAt
              (evList y).length pd.cell) pd.ins pd.touch)) :: []) =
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
        · exact ⟨pd.cell, h.touch (cellFold pd.cell (evList y)) pd.ins pd.touch,
            by rw [hTouchSdef]⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton] at he
        rw [hTouchSdef] at he
        simp only [f1SendEv, reduceCtorEq, or_false] at he
  · -- Owing the jump's tick.
    set tickJ2 : Ev := .tick 0 (h.dur pd.ins (cellFold pd.cell (evList y)) pd.view)
      pd.ins.readsArrival with hTickJ2def
    set touchJ2 : Ev := .touch 0 pd.cell (h.touch (cellFold pd.cell (evList y))
      pd.ins pd.touch) with hTouchJ2def
    have hCtrlRel : CtrlRel t
        {t with owed := some {pd with w := cellFold pd.cell (evList y)}} :=
      Or.inr ⟨pd, {pd with w := cellFold pd.cell (evList y)}, h0, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, fun ht' => by rw [htk] at ht'; cases ht'⟩
    have hu1 : f1BInv head lbl ch {t with owed := none} :=
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨rfl, Or.inl hpc⟩⟩
    have hL'' : ∀ e ∈ evList y ++ [tickJ2, touchJ2], f1BEventForm head lbl ch qlab e := by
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
    · have hH1 := f1_thread_append_send (M := M) (p := p) hInstrF hdom0
        (L := evList y ++ [tickJ2, touchJ2]) hL'' hu1 rfl hpc
      have hList4 : (evList y ++ [tickJ2, touchJ2]) ++ [f1SendEv lbl ch] =
          evList y ++ [tickJ2, touchJ2, f1SendEv lbl ch] :=
        List.append_assoc _ _ _
      have hLen4 : List.length (evList y ++ [tickJ2, touchJ2]) = (evList y).length + 2 := by
        rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
      rw [hList4, hLen4] at hH1
      have huarch1 : (Execution.ofList (evList y ++ [tickJ2, touchJ2, f1SendEv lbl ch])
            (M.initDom p) none).uarchAt ((evList y).length + 1) pd.cell =
          cellFold pd.cell (evList y) := by
        have h1' := f1_uarchAt_append_add (dom := M.initDom p) (L := evList y)
          (tail := [tickJ2, touchJ2, f1SendEv lbl ch]) 1 pd.cell
        rw [h1']
        exact cellFold_append_single_none rfl
      have hderTouch : Thread (Execution.ofList (evList y ++ [tickJ2, touchJ2, f1SendEv lbl ch])
            (M.initDom p) none) (M.code p) h 0
          {t with owed := some {pd with w := cellFold pd.cell (evList y), ticked := true}}
          (((evList y).length + 1, .touch 0 pd.cell (h.touch
            ((Execution.ofList (evList y ++ [tickJ2, touchJ2, f1SendEv lbl ch])
              (M.initDom p) none).uarchAt ((evList y).length + 1) pd.cell)
            pd.ins pd.touch)) ::
            idxList ((evList y).length + 2) [f1SendEv lbl ch]) :=
        Thread.touch (t := {t with owed := some
            {pd with w := cellFold pd.cell (evList y), ticked := true}})
          (p := {pd with w := cellFold pd.cell (evList y), ticked := true}) rfl rfl hH1
      have hevEqTouch : (((evList y).length + 1, .touch 0 pd.cell (h.touch
            ((Execution.ofList (evList y ++ [tickJ2, touchJ2, f1SendEv lbl ch])
              (M.initDom p) none).uarchAt ((evList y).length + 1) pd.cell)
            pd.ins pd.touch)) ::
            idxList ((evList y).length + 2) [f1SendEv lbl ch]) =
          (((evList y).length + 1, touchJ2) ::
            idxList ((evList y).length + 2) [f1SendEv lbl ch]) := by
        rw [huarch1, hTouchJ2def]
      rw [hevEqTouch] at hderTouch
      have huarch0 : (Execution.ofList (evList y ++ [tickJ2, touchJ2, f1SendEv lbl ch])
            (M.initDom p) none).uarchAt (evList y).length pd.cell =
          cellFold pd.cell (evList y) := f1_uarchAt_append_take
      have hderTick : Thread (Execution.ofList (evList y ++ [tickJ2, touchJ2, f1SendEv lbl ch])
            (M.initDom p) none) (M.code p) h 0
          {t with owed := some {pd with w := cellFold pd.cell (evList y)}}
          (((evList y).length, tickJ2) :: ((evList y).length + 1, touchJ2) ::
            idxList ((evList y).length + 2) [f1SendEv lbl ch]) :=
        Thread.tick (t := {t with owed := some {pd with w := cellFold pd.cell (evList y)}})
          (p := {pd with w := cellFold pd.cell (evList y)}) rfl htk huarch0 hderTouch
      refine ⟨{t with owed := some {pd with w := cellFold pd.cell (evList y)}},
        [tickJ2, touchJ2, f1SendEv lbl ch], hCtrlRel, ?_, ?_, ?_, ?_, hderTick⟩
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
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with h1' | h1' | h1'
        · rw [h1', hTickJ2def] at hcr
          simp only [reduceCtorEq] at hcr
        · rw [h1', hTouchJ2def] at hcr
          simp only [reduceCtorEq] at hcr
        · rw [h1'] at hcr
          simp only [f1SendEv, reduceCtorEq] at hcr
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      have huarch0 : (Execution.ofList (evList y ++ [tickJ2]) (M.initDom p) none).uarchAt
            (evList y).length pd.cell = cellFold pd.cell (evList y) :=
        f1_uarchAt_append_take
      have hderTick : Thread (Execution.ofList (evList y ++ [tickJ2]) (M.initDom p) none)
          (M.code p) h 0 {t with owed := some {pd with w := cellFold pd.cell (evList y)}}
          (idxList (evList y).length [tickJ2]) :=
        Thread.tick (t := {t with owed := some {pd with w := cellFold pd.cell (evList y)}})
          (p := {pd with w := cellFold pd.cell (evList y)}) rfl htk huarch0 (Thread.done _)
      refine ⟨{t with owed := some {pd with w := cellFold pd.cell (evList y)}}, [tickJ2],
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
        simp only [List.mem_singleton] at he
        subst he
        rw [hTickJ2def] at hcr
        simp only [reduceCtorEq] at hcr
  · exact f1_thread_done_append_jump_ticked hInstrF hdom0 hLforms sendMode ht' h0 hins htk hpc

end Gabbro.Core.Goal.M1.FamB5
