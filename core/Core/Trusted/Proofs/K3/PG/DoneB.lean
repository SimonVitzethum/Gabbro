module

public import Core.Trusted.Proofs.K3.PG.TransientTransferB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The appending constructions at the end of a thread of `p0` (assignment K3-PG): from a control
  standing at the send, at the jump, or owing the jump's touch, the events to the next send
  (its tick and touch and the send, as owed), with durations and touches read off the timing
  cell state the appended list reaches.
-/

/-- Taking `k` more events after a whole list. -/
theorem take_append_length_add (L T : List Ev) (k : Nat) :
    (L ++ T).take (L.length + k) = L ++ T.take k := by
  induction L generalizing k with
  | nil => simp only [List.length_nil, Nat.zero_add, List.nil_append]
  | cons a L ih =>
    simp only [List.cons_append, List.length_cons]
    rw [show L.length + 1 + k = (L.length + k) + 1 by omega, List.take_succ_cons, ih]

/-- The timing-cell state inside an appended tail. -/
theorem uarchAt_append_add {L tail : List Ev} (k cell : Nat) :
    (Execution.ofList (L ++ tail) (M0.initDom p0) none).uarchAt (L.length + k) cell =
      cellFold cell (L ++ tail.take k) := by
  rw [uarchAt_ofList_take, take_append_length_add]
  rfl

/-- Every index of an execution from classified and built events is in domain `0`. -/
theorem domainAt_append_bform {L tail : List Ev}
    (hL : ∀ e ∈ L, BEventForm e) (htail : ∀ e ∈ tail, BEventForm e) (i : Nat) :
    (Execution.ofList (L ++ tail) (M0.initDom p0) none).DomainAt 0 i 0 := by
  apply domainAt_p0_ofList _ i
  intro j e hj
  have hform : BEventForm e :=
    (List.mem_append.mp (List.mem_of_getElem? hj)).elim (hL e) (htail e)
  exact ⟨fun c d shp => bform_not_switch hform, fun c c' d => bform_not_spawn hform⟩

/-- The instruction at `0` for a control standing there. -/
theorem instr_send_of_pc_zero {u : TCtl} (hpc : u.pc = 3) :
    (M0.code p0).instr u.pc = some (.send 0 0 0 0 false none) := by
  rw [hpc, p0_code_instr]
  simp only [↓reduceIte]

/-- The instruction at `1` for a control standing there. -/
theorem instr_jump_of_pc_one {u : TCtl} (hpc : u.pc = 4) :
    (M0.code p0).instr u.pc = some (Instr.jump 3) := by
  rw [hpc, p0_code_instr]
  simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte]

/-- From a control standing at the send owing nothing, the send event alone extends the
    thread by one event. -/
theorem thread_append_send {L : List Ev} (hL : ∀ e ∈ L, BEventForm e) {u : TCtl}
    (hu : BInv u) (h0 : u.owed = none) (hpc : u.pc = 3) {hw : Hw} :
    Thread (Execution.ofList (L ++ [sendEvN]) (M0.initDom p0) none) (M0.code p0) hw 0 u
      (idxList L.length [sendEvN]) := by
  have hem := emits_send_binv (y := Execution.ofList (L ++ [sendEvN]) (M0.initDom p0) none)
    (h' := hw) hu 0 L.length
  refine Thread.emit 0 0 h0 (instr_send_of_pc_zero hpc) hem ?_ (Thread.done _)
  refine domainAt_append_bform hL ?_ _
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  exact yEvForm_bform (Or.inl rfl)

/-- From a control standing at the jump owing nothing, the jump's tick and touch and the next
    send extend the thread. -/
theorem thread_append_jump {L : List Ev} (hL : ∀ e ∈ L, BEventForm e) {u : TCtl}
    (hu : BInv u) (h0 : u.owed = none) (hpc : u.pc = 4) {hw : Hw} :
    ∃ tickEv touchEv,
      Thread (Execution.ofList (L ++ [tickEv, touchEv, sendEvN]) (M0.initDom p0) none)
          (M0.code p0) hw 0 u (idxList L.length [tickEv, touchEv, sendEvN]) ∧
        tickEv = .tick 0 (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
          (Instr.jump 3).readsArrival ∧
        touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
          (Instr.jump 3) (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))) := by
  refine ⟨.tick 0 (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
      (Instr.jump 3).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
      (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))), ?_, rfl, rfl⟩
  have hforms : ∀ e ∈ L ++ [.tick 0 (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump 3))) (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))), sendEvN],
      BEventForm e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · exact yEvForm_bform (Or.inl rfl)
  have hdom : ∀ i, (Execution.ofList (L ++ [.tick 0
        (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
        (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))), sendEvN])
      (M0.initDom p0) none).DomainAt 0 i 0 :=
    fun i => domainAt_append_bform (L := L) hL (fun e he => hforms e
      (List.mem_append_right _ he)) i
  refine Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 (instr_jump_of_pc_one hpc)
    (Silent.jump 3) (hdom _) ?_
  refine Thread.tick (p := ⟨Instr.jump 3, u.view (Instr.jump 3),
    u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3), hw.timingCell 0,
    cellFold (hw.timingCell 0) L, false⟩) ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · exact uarchAt_append_take
  have huarch1 : (Execution.ofList (L ++ [.tick 0
        (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
        (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))), sendEvN])
      (M0.initDom p0) none).uarchAt (L.length + 1) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add (L := L) (tail := [.tick 0
      (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
      (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))), sendEvN])
      1 (hw.timingCell 0)
    rw [h1]
    have htake : ([.tick 0 (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump 3))) (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))),
      sendEvN] : List Ev).take 1 =
        [.tick 0 (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
          (Instr.jump 3).readsArrival] := rfl
    rw [htake]
    exact cellFold_append_single_none rfl
  have hu1 : BInv { {u.atJoin (M0.code p0).joinAt with pc := 3} with owed := none } := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hu
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    simp only [TCtl.atJoin, h8, List.filter_nil]
  have hL' : ∀ e ∈ L ++ [.tick 0 (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump 3))) (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3)))], BEventForm e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hforms e (List.mem_append_left _ h)
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hforms _ (List.mem_append_right _ List.mem_cons_self)
      · exact hforms _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hH1 := thread_append_send (hw := hw) (L := L ++ [.tick 0
      (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
      (Instr.jump 3).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
      (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3)))]) hL' hu1 rfl rfl
  have hList : (L ++ [.tick 0 (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump 3))) (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3)))]) ++ [sendEvN] =
      L ++ [.tick 0 (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
        (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))), sendEvN] := by
    exact List.append_assoc _ _ _
  have hLen : List.length (L ++ [.tick 0 (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump 3))) (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3)))]) =
      L.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hH1
  have hder : Thread (Execution.ofList (L ++ [.tick 0
        (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
        (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))), sendEvN])
      (M0.initDom p0) none) (M0.code p0) hw 0 { {(u.atJoin (M0.code p0).joinAt) with pc := 3} with owed := some ⟨Instr.jump 3, u.view (Instr.jump 3), u.touchOf ((fun t : TCtl => {t with pc := 3}) (u.atJoin (M0.code p0).joinAt)) (Instr.jump 3), hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ }
      ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList (L ++ [.tick 0
        (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
        (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))), sendEvN])
      (M0.initDom p0) none).uarchAt (L.length + 1) (hw.timingCell 0)) (Instr.jump 3) (u.touchOf ((fun t : TCtl => {t with pc := 3}) (u.atJoin (M0.code p0).joinAt)) (Instr.jump 3))))) :: idxList (L.length + 2) [sendEvN]) :=
    Thread.touch (t := { {(u.atJoin (M0.code p0).joinAt) with pc := 3} with owed := some ⟨Instr.jump 3, u.view (Instr.jump 3), u.touchOf ((fun t : TCtl => {t with pc := 3}) (u.atJoin (M0.code p0).joinAt)) (Instr.jump 3), hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ }) (p := ⟨Instr.jump 3, u.view (Instr.jump 3), u.touchOf ((fun t : TCtl => {t with pc := 3}) (u.atJoin (M0.code p0).joinAt)) (Instr.jump 3), hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩) rfl rfl hH1
  have hevEq : ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList (L ++ [.tick 0
        (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
        (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))), sendEvN])
      (M0.initDom p0) none).uarchAt (L.length + 1) (hw.timingCell 0)) (Instr.jump 3) (u.touchOf ((fun t : TCtl => {t with pc := 3}) (u.atJoin (M0.code p0).joinAt)) (Instr.jump 3))))) :: idxList (L.length + 2) [sendEvN]) =
      idxList (L.length + 1) [.touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3) (u.touchOf ((fun t : TCtl => {t with pc := 3}) (u.atJoin (M0.code p0).joinAt)) (Instr.jump 3))), sendEvN] := by
    show ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList (L ++ [.tick 0
        (hw.dur (Instr.jump 3) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump 3)))
        (Instr.jump 3).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3)
        (u.touchOf {u.atJoin (M0.code p0).joinAt with pc := 3} (Instr.jump 3))), sendEvN])
      (M0.initDom p0) none).uarchAt (L.length + 1) (hw.timingCell 0)) (Instr.jump 3) (u.touchOf ((fun t : TCtl => {t with pc := 3}) (u.atJoin (M0.code p0).joinAt)) (Instr.jump 3))))) :: idxList (L.length + 2) [sendEvN]) =
      ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (Instr.jump 3) (u.touchOf ((fun t : TCtl => {t with pc := 3}) (u.atJoin (M0.code p0).joinAt)) (Instr.jump 3))))) :: idxList (L.length + 2) [sendEvN])
    rw [huarch1]
  rwa [hevEq] at hder

/-- From a control owing the jump's touch, its touch and the next send extend the thread. -/
theorem thread_append_touch_jump {L : List Ev} (hL : ∀ e ∈ L, BEventForm e) {u : TCtl}
    {p : Pending} (hu : BInv u) (h0 : u.owed = some p) (htk : p.ticked = true)
    (hpc : u.pc = 3) {hw : Hw} :
    ∃ touchEv,
      Thread (Execution.ofList (L ++ [touchEv, sendEvN]) (M0.initDom p0) none)
          (M0.code p0) hw 0 u (idxList L.length [touchEv, sendEvN]) ∧
        touchEv = .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch) := by
  refine ⟨.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch), ?_, rfl⟩
  have hforms : ∀ e ∈ L ++ [.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch),
      sendEvN], BEventForm e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · exact yEvForm_bform (Or.inl rfl)
  have huarch : (Execution.ofList (L ++ [.touch 0 p.cell
        (hw.touch (cellFold p.cell L) p.ins p.touch), sendEvN]) (M0.initDom p0)
      none).uarchAt L.length p.cell = cellFold p.cell L := uarchAt_append_take
  have hu1 : BInv {u with owed := none} := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hu
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨rfl, Or.inl hpc⟩⟩
  have hL' : ∀ e ∈ L ++ [.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)],
      BEventForm e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hforms e (List.mem_append_left _ h)
    · simp only [List.mem_singleton] at h
      subst h
      exact hforms _ (List.mem_append_right _ List.mem_cons_self)
  have hH1 := thread_append_send (hw := hw) (L := L ++ [.touch 0 p.cell
    (hw.touch (cellFold p.cell L) p.ins p.touch)]) hL' hu1 rfl hpc
  have hList : (L ++ [.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)]) ++
        [sendEvN] =
      L ++ [.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch), sendEvN] := by
    exact List.append_assoc _ _ _
  have hLen : List.length (L ++ [.touch 0 p.cell
      (hw.touch (cellFold p.cell L) p.ins p.touch)]) = L.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hH1
  have hder : Thread (Execution.ofList (L ++ [.touch 0 p.cell
        (hw.touch (cellFold p.cell L) p.ins p.touch), sendEvN]) (M0.initDom p0) none)
      (M0.code p0) hw 0 u
      ((L.length, .touch 0 p.cell (hw.touch ((Execution.ofList (L ++ [.touch 0 p.cell
          (hw.touch (cellFold p.cell L) p.ins p.touch), sendEvN]) (M0.initDom p0)
        none).uarchAt L.length p.cell) p.ins p.touch)) ::
        idxList (L.length + 1) [sendEvN]) :=
    Thread.touch h0 htk hH1
  have hevEq : ((L.length, .touch 0 p.cell (hw.touch ((Execution.ofList (L ++ [.touch 0 p.cell
          (hw.touch (cellFold p.cell L) p.ins p.touch), sendEvN]) (M0.initDom p0)
        none).uarchAt L.length p.cell) p.ins p.touch)) ::
        idxList (L.length + 1) [sendEvN]) =
      idxList L.length [.touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch),
        sendEvN] := by
    show ((L.length, .touch 0 p.cell (hw.touch ((Execution.ofList (L ++ [.touch 0 p.cell
          (hw.touch (cellFold p.cell L) p.ins p.touch), sendEvN]) (M0.initDom p0)
        none).uarchAt L.length p.cell) p.ins p.touch)) ::
        idxList (L.length + 1) [sendEvN]) =
      ((L.length, .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)) ::
        idxList (L.length + 1) [sendEvN])
    rw [huarch]
  rwa [hevEq] at hder

end Gabbro.Core.Goal
