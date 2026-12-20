module

public import Core.Trusted.Proofs.K3.M1.F1.FamB5.ProcFormsB
public import Core.Trusted.Proofs.K3.PG.DoneB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4

/-!
  Appending the next events to a finished thread at a family program (assignment K3-W1e):
  from a control standing at the send, at the jump, or owing the jump's touch, the
  events to the next send (its tick and touch and the send, as owed), with durations and
  touches read off the timing cell state the appended list reaches. The `p0` originals
  are in `Proofs/K3/PG/DoneB.lean`; here the head address, send label and channel are
  parameters and the invariant is `f1BInv`.
  -/

/-- The timing-cell state inside an appended tail, at a general domain map. -/
theorem f1_uarchAt_append_add {dom : Ctx → Nat} {L tail : List Ev} (k cell : Nat) :
    (Execution.ofList (L ++ tail) dom none).uarchAt (L.length + k) cell =
      cellFold cell (L ++ tail.take k) := by
  rw [uarchAt_ofList_take, take_append_length_add]
  rfl

/-- The instruction at the head for a control standing there. -/
theorem f1_instr_send_of_pc {M : CodeModel} {p : String} {head lbl ch : Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (Instr.jump head) else none)
    {u : TCtl} (hpc : u.pc = head) :
    (M.code p).instr u.pc = some (.send 0 0 lbl ch false none) := by
  have hh := hInstrF head
  simp only [↓reduceIte] at hh
  rw [hpc]
  exact hh

/-- The instruction just after the head for a control standing there. -/
theorem f1_instr_jump_of_pc {M : CodeModel} {p : String} {head lbl ch : Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (Instr.jump head) else none)
    {u : TCtl} (hpc : u.pc = head + 1) :
    (M.code p).instr u.pc = some (Instr.jump head) := by
  have hh := hInstrF (head + 1)
  simp only [show ¬ (head + 1 = head) by omega, ↓reduceIte] at hh
  rw [hpc]
  exact hh

/-- From a control standing at the send owing nothing, the send event alone extends the
    thread by one event. -/
theorem f1_thread_append_send {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (Instr.jump head) else none)
    (hdom0 : (M.initDom p) 0 = 0) {L : List Ev}
    (hL : ∀ e ∈ L, f1BEventForm head lbl ch qlab e) {u : TCtl}
    (hu : f1BInv head lbl ch u) (h0 : u.owed = none) (hpc : u.pc = head) {hw : Hw} :
    Thread (Execution.ofList (L ++ [f1SendEv lbl ch]) (M.initDom p) none) (M.code p) hw 0 u
      (idxList L.length [f1SendEv lbl ch]) := by
  have hem := f1_emits_send (C := M.code p) (y :=
    Execution.ofList (L ++ [f1SendEv lbl ch]) (M.initDom p) none) (h' := hw) hu 0 L.length
  refine Thread.emit 0 0 h0 (f1_instr_send_of_pc hInstrF hpc) hem ?_ (Thread.done _)
  refine f1_domainAt_append hdom0 hL ?_ _
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  exact Or.inl rfl

/-- From a control standing at the jump owing nothing, the jump's tick and touch and the
    next send extend the thread. -/
theorem f1_thread_append_jump {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (Instr.jump head) else none)
    (hdom0 : (M.initDom p) 0 = 0) {L : List Ev}
    (hL : ∀ e ∈ L, f1BEventForm head lbl ch qlab e) {u : TCtl}
    (hu : f1BInv head lbl ch u) (h0 : u.owed = none) (hpc : u.pc = head + 1) {hw : Hw} :
    ∃ tickEv touchEv,
      Thread (Execution.ofList (L ++ [tickEv, touchEv, f1SendEv lbl ch]) (M.initDom p) none)
          (M.code p) hw 0 u (idxList L.length [tickEv, touchEv, f1SendEv lbl ch]) ∧
        tickEv = .tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
          (u.view (Instr.jump head))) (Instr.jump head).readsArrival ∧
        touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
          (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))) := by
  refine ⟨.tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump head))) (Instr.jump head).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
      (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
    ?_, rfl, rfl⟩
  have hforms : ∀ e ∈ L ++ [.tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump head))) (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
      f1SendEv lbl ch], f1BEventForm head lbl ch qlab e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · exact f1Y_to_f1B (head := head) (Or.inl rfl)
  have hdom : ∀ i, (Execution.ofList (L ++ [.tick 0
        (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump head)))
        (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
      f1SendEv lbl ch]) (M.initDom p) none).DomainAt 0 i 0 :=
    fun i => f1_domainAt_ofList hdom0 (fun j e hj =>
      ⟨fun c d shp => f1B_not_switch (hforms e (List.mem_of_getElem? hj)),
        fun c c' d => f1B_not_spawn (hforms e (List.mem_of_getElem? hj))⟩) i
  refine Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 (f1_instr_jump_of_pc hInstrF hpc)
    (Silent.jump head) (hdom _) ?_
  refine Thread.tick (p := ⟨.jump head, u.view (Instr.jump head),
    u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head), hw.timingCell 0,
    cellFold (hw.timingCell 0) L, false⟩) ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · exact f1_uarchAt_append_take
  have huarch1 : (Execution.ofList (L ++ [.tick 0
        (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump head)))
        (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
      f1SendEv lbl ch]) (M.initDom p) none).uarchAt (L.length + 1) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h1 := f1_uarchAt_append_add (dom := M.initDom p) (L := L) (tail := [.tick 0
      (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump head)))
      (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
      f1SendEv lbl ch]) 1 (hw.timingCell 0)
    rw [h1]
    have htake : ([.tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump head))) (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
      f1SendEv lbl ch] : List Ev).take 1 =
        [.tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
          (u.view (Instr.jump head))) (Instr.jump head).readsArrival] := rfl
    rw [htake]
    exact cellFold_append_single_none rfl
  have hu1 : f1BInv head lbl ch { {u.atJoin (M.code p).joinAt with pc := head} with
      owed := none } := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hu
    exact ⟨h1, h2, h3, h4, h5, h6, h7, by
      simp only [TCtl.atJoin, h8, List.filter_nil], Or.inl ⟨rfl, Or.inl rfl⟩⟩
  have hL' : ∀ e ∈ L ++ [.tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump head))) (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head)))],
      f1BEventForm head lbl ch qlab e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hforms e (List.mem_append_left _ h)
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hforms _ (List.mem_append_right _ List.mem_cons_self)
      · exact hforms _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hH1 := f1_thread_append_send (M := M) (p := p) (hw := hw) hInstrF hdom0 (L := L ++ [.tick 0
      (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump head)))
      (Instr.jump head).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
      (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head)))])
    hL' hu1 rfl rfl
  have hList : (L ++ [.tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump head))) (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head)))]) ++
      [f1SendEv lbl ch] =
      L ++ [.tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump head))) (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
      f1SendEv lbl ch] := List.append_assoc _ _ _
  have hLen : List.length (L ++ [.tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump head))) (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head)))]) =
      L.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hH1
  have hder : Thread (Execution.ofList (L ++ [.tick 0
        (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump head)))
        (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
      f1SendEv lbl ch]) (M.initDom p) none) (M.code p) hw 0
      { {u.atJoin (M.code p).joinAt with pc := head} with owed := some ⟨.jump head, u.view (Instr.jump head),
          u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ }
      ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList (L ++ [.tick 0
        (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L) (u.view (Instr.jump head)))
        (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
      f1SendEv lbl ch]) (M.initDom p) none).uarchAt (L.length + 1) (hw.timingCell 0))
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head}
          (Instr.jump head))))) :: idxList (L.length + 2) [f1SendEv lbl ch]) :=
    Thread.touch (t := { {u.atJoin (M.code p).joinAt with pc := head} with owed := some ⟨.jump head,
        u.view (Instr.jump head),
          u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ })
      (p := ⟨.jump head, u.view (Instr.jump head),
        u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩) rfl rfl hH1
  have hevEq : ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList
        (L ++ [.tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
          (u.view (Instr.jump head))) (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
      f1SendEv lbl ch]) (M.initDom p) none).uarchAt (L.length + 1) (hw.timingCell 0))
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head}
          (Instr.jump head))))) :: idxList (L.length + 2) [f1SendEv lbl ch]) =
      idxList (L.length + 1) [.touch 0 (hw.timingCell 0) (hw.touch
        (cellFold (hw.timingCell 0) L) (Instr.jump head)
        (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
        f1SendEv lbl ch] := by
    show ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList
        (L ++ [.tick 0 (hw.dur (Instr.jump head) (cellFold (hw.timingCell 0) L)
          (u.view (Instr.jump head))) (Instr.jump head).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head} (Instr.jump head))),
      f1SendEv lbl ch]) (M.initDom p) none).uarchAt (L.length + 1) (hw.timingCell 0))
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head}
          (Instr.jump head))))) :: idxList (L.length + 2) [f1SendEv lbl ch]) =
      ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump head) (u.touchOf {u.atJoin (M.code p).joinAt with pc := head}
          (Instr.jump head))))) :: idxList (L.length + 2) [f1SendEv lbl ch])
    rw [huarch1]
  rwa [hevEq] at hder

/-- From a control owing the jump's touch, its touch and the next send extend the thread. -/
theorem f1_thread_append_touch_jump {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (Instr.jump head) else none)
    (hdom0 : (M.initDom p) 0 = 0) {L : List Ev}
    (hL : ∀ e ∈ L, f1BEventForm head lbl ch qlab e) {u : TCtl}
    {pd : Pending} (hu : f1BInv head lbl ch u) (h0 : u.owed = some pd)
    (htk : pd.ticked = true) (hpc : u.pc = head) {hw : Hw} :
    ∃ touchEv,
      Thread (Execution.ofList (L ++ [touchEv, f1SendEv lbl ch]) (M.initDom p) none)
          (M.code p) hw 0 u (idxList L.length [touchEv, f1SendEv lbl ch]) ∧
        touchEv = .touch 0 pd.cell (hw.touch (cellFold pd.cell L) pd.ins pd.touch) := by
  refine ⟨.touch 0 pd.cell (hw.touch (cellFold pd.cell L) pd.ins pd.touch), ?_, rfl⟩
  have hforms : ∀ e ∈ L ++ [.touch 0 pd.cell (hw.touch (cellFold pd.cell L) pd.ins pd.touch),
      f1SendEv lbl ch], f1BEventForm head lbl ch qlab e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact f1Y_to_f1B (head := head) (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · exact f1Y_to_f1B (head := head) (Or.inl rfl)
  have huarch : (Execution.ofList (L ++ [.touch 0 pd.cell
        (hw.touch (cellFold pd.cell L) pd.ins pd.touch), f1SendEv lbl ch]) (M.initDom p)
      none).uarchAt L.length pd.cell = cellFold pd.cell L := f1_uarchAt_append_take
  have hu1 : f1BInv head lbl ch { u with owed := none } := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hu
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨rfl, Or.inl hpc⟩⟩
  have hL' : ∀ e ∈ L ++ [.touch 0 pd.cell (hw.touch (cellFold pd.cell L) pd.ins pd.touch)],
      f1BEventForm head lbl ch qlab e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hforms e (List.mem_append_left _ h)
    · simp only [List.mem_singleton] at h
      subst h
      exact hforms _ (List.mem_append_right _ List.mem_cons_self)
  have hH1 := f1_thread_append_send (M := M) (p := p) (hw := hw) hInstrF hdom0 (L := L ++ [.touch 0 pd.cell
    (hw.touch (cellFold pd.cell L) pd.ins pd.touch)]) hL' hu1 rfl hpc
  have hList : (L ++ [.touch 0 pd.cell (hw.touch (cellFold pd.cell L) pd.ins pd.touch)]) ++
        [f1SendEv lbl ch] =
      L ++ [.touch 0 pd.cell (hw.touch (cellFold pd.cell L) pd.ins pd.touch),
        f1SendEv lbl ch] := List.append_assoc _ _ _
  have hLen : List.length (L ++ [.touch 0 pd.cell
      (hw.touch (cellFold pd.cell L) pd.ins pd.touch)]) = L.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  rw [hList, hLen] at hH1
  have hder : Thread (Execution.ofList (L ++ [.touch 0 pd.cell
        (hw.touch (cellFold pd.cell L) pd.ins pd.touch), f1SendEv lbl ch]) (M.initDom p) none)
      (M.code p) hw 0 u
      ((L.length, .touch 0 pd.cell (hw.touch ((Execution.ofList (L ++ [.touch 0 pd.cell
        (hw.touch (cellFold pd.cell L) pd.ins pd.touch), f1SendEv lbl ch]) (M.initDom p)
        none).uarchAt L.length pd.cell) pd.ins pd.touch)) ::
        idxList (L.length + 1) [f1SendEv lbl ch]) :=
    Thread.touch h0 htk hH1
  have hevEq : ((L.length, .touch 0 pd.cell (hw.touch ((Execution.ofList (L ++ [.touch 0 pd.cell
        (hw.touch (cellFold pd.cell L) pd.ins pd.touch), f1SendEv lbl ch]) (M.initDom p)
        none).uarchAt L.length pd.cell) pd.ins pd.touch)) ::
        idxList (L.length + 1) [f1SendEv lbl ch]) =
      idxList L.length [.touch 0 pd.cell (hw.touch (cellFold pd.cell L) pd.ins pd.touch),
        f1SendEv lbl ch] := by
    show ((L.length, .touch 0 pd.cell (hw.touch ((Execution.ofList (L ++ [.touch 0 pd.cell
        (hw.touch (cellFold pd.cell L) pd.ins pd.touch), f1SendEv lbl ch]) (M.initDom p)
        none).uarchAt L.length pd.cell) pd.ins pd.touch)) ::
        idxList (L.length + 1) [f1SendEv lbl ch]) =
      ((L.length, .touch 0 pd.cell (hw.touch (cellFold pd.cell L) pd.ins pd.touch)) ::
        idxList (L.length + 1) [f1SendEv lbl ch])
    rw [huarch]
  rwa [hevEq] at hder

end Gabbro.Core.Goal.M1.FamB5
