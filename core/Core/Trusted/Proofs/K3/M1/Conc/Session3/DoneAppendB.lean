module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.InvSuccB
public import Core.Trusted.Proofs.K3.PG.DoneB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Appending the next events to a finished thread of the session body over
  machine B (assignment K3-W5b r2, tasks 1–2; the `DoneAppendF1B` pattern of
  W1e): from a control standing at the send, at the payload read, or at the
  take, the events to the next send (as owed), with durations and touches read
  off the timing-cell state the appended list reaches.
-/

/-- The timing-cell state inside an appended tail, at a general domain map. -/
theorem sess_uarchAt_append_add {dom : Ctx → Nat} {L tail : List Ev} (k cell : Nat) :
    (Execution.ofList (L ++ tail) dom none).uarchAt (L.length + k) cell =
      cellFold cell (L ++ tail.take k) := by
  rw [uarchAt_ofList_take, take_append_length_add]
  rfl

/-- From a control standing at the send owing nothing, the send event alone
    extends the thread by one event. -/
theorem sess_thread_append_send {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} {L : List Ev} (hL : ∀ e ∈ L, SessBEventForm e) {u : TCtl}
    (hu : SessBInv u) (h0 : u.owed = none) (hpc : u.pc = 4) :
    Thread (Execution.ofList
        (L ++ [.send 0 ⟨0, 0, (u.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none])
        (M.initDom txt) none) (M.code txt) hw 0 u
      (idxList L.length [.send 0 ⟨0, 0, (u.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none]) := by
  have hem := sess_emits_send (C := M.code txt) (y := Execution.ofList
      (L ++ [.send 0 ⟨0, 0, (u.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none])
      (M.initDom txt) none) (h' := hw) hu 0 L.length
  refine Thread.emit 0 0 h0 ?_ hem ?_ (Thread.done _)
  · rw [hpc]
    exact F.instrSend
  · exact sess_domainAt_append (F.domainsF 0) hL (fun e he => by
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inl ⟨_, rfl, hu.2.1⟩)) _

/-- From a control standing at the payload read owing nothing, its tick and
    touch and the next send extend the thread. -/
theorem sess_thread_append_msg {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} {L : List Ev} (hL : ∀ e ∈ L, SessBEventForm e) {u : TCtl}
    (hu : SessBInv u) (h0 : u.owed = none) (hpc : u.pc = 3) :
    ∃ (t' : TCtl) (tickEv touchEv : Ev) (vv : Nat),
      t' = ((u.atJoin (M.code txt).joinAt).put 2
        (((u.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.payload)
        (joinLabel (joinLabel (((u.atJoin (M.code txt).joinAt).msg 1).elim 0
          fun p => p.2.label) ((u.atJoin (M.code txt).joinAt).msgLab 1))
          ((u.atJoin (M.code txt).joinAt).ctlLab))).next ∧
      tickEv = .tick 0 (hw.dur (Instr.msgPayload 2 1) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.msgPayload 2 1))) (Instr.msgPayload 2 1).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.msgPayload 2 1) (u.touchOf t' (Instr.msgPayload 2 1))) ∧
      vv < 2 ^ 64 ∧
      Thread (Execution.ofList
          (L ++ [tickEv, touchEv, .send 0 ⟨0, 0, vv⟩ 0 false none])
          (M.initDom txt) none) (M.code txt) hw 0 u
        (idxList L.length [tickEv, touchEv, .send 0 ⟨0, 0, vv⟩ 0 false none]) := by
  set t' : TCtl := ((u.atJoin (M.code txt).joinAt).put 2
    (((u.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.payload)
    (joinLabel (joinLabel (((u.atJoin (M.code txt).joinAt).msg 1).elim 0
      fun p => p.2.label) ((u.atJoin (M.code txt).joinAt).msgLab 1))
      ((u.atJoin (M.code txt).joinAt).ctlLab))).next with ht'def
  set tickEv : Ev := .tick 0 (hw.dur (Instr.msgPayload 2 1) (cellFold (hw.timingCell 0) L)
    (u.view (Instr.msgPayload 2 1))) (Instr.msgPayload 2 1).readsArrival with htickdef
  set touchEv : Ev := .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
    (Instr.msgPayload 2 1) (u.touchOf t' (Instr.msgPayload 2 1))) with htouchdef
  set u1 : TCtl := { t' with owed := none } with hu1def
  have hs : Silent (Execution.ofList (L ++ [tickEv, touchEv,
        .send 0 ⟨0, 0, (u1.atJoin
          (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none)
      hw.hash 0 (nextIndex (Execution.ofList (L ++ [tickEv, touchEv,
        .send 0 ⟨0, 0, (u1.atJoin
          (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none)
        (idxList (L.length + 1) [touchEv,
          .send 0 ⟨0, 0, (u1.atJoin
            (M.code txt).joinAt).reg 2⟩ 0 false none]))
      (u.atJoin (M.code txt).joinAt) (Instr.msgPayload 2 1) t' :=
    Silent.msgPayload 2 1
  have ht'' := sessBInv_silent_msgPayload hu hpc hs (dm := 0)
    (w := cellFold (hw.timingCell 0) L)
  have htick : SessBInv { t' with owed := some ⟨Instr.msgPayload 2 1, u.view (Instr.msgPayload 2 1),
      u.touchOf t' (Instr.msgPayload 2 1), hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ } :=
    sessBInv_tick ht'' rfl rfl
  have htouch0 := sessBInv_touch htick rfl rfl
  have htouch : SessBInv u1 := htouch0
  have hpc1 : u1.pc = 4 := by
    show u.pc + 1 = 4
    rw [hpc]
  have hL' : ∀ e ∈ L ++ [tickEv, touchEv], SessBEventForm e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouchdef]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  have hcont := sess_thread_append_send (hw := hw) F hL' htouch rfl hpc1
  have hList : (L ++ [tickEv, touchEv]) ++
      [.send 0 ⟨0, 0, (u1.atJoin
        (M.code txt).joinAt).reg 2⟩ 0 false none] =
      L ++ [tickEv, touchEv,
        .send 0 ⟨0, 0, (u1.atJoin
          (M.code txt).joinAt).reg 2⟩ 0 false none] :=
    List.append_assoc _ _ _
  have hLen : (L ++ [tickEv, touchEv]).length = L.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hcont
  have huarch1 : (Execution.ofList (L ++ [tickEv, touchEv,
        .send 0 ⟨0, 0, (u1.atJoin
          (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none).uarchAt
        (L.length + 1) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h1' := sess_uarchAt_append_add (dom := M.initDom txt) (L := L)
      (tail := [tickEv, touchEv,
        .send 0 ⟨0, 0, (u1.atJoin
          (M.code txt).joinAt).reg 2⟩ 0 false none]) 1 (hw.timingCell 0)
    rw [h1']
    exact cellFold_append_single_none rfl
  have hderTouch : Thread (Execution.ofList (L ++ [tickEv, touchEv,
        .send 0 ⟨0, 0, (u1.atJoin
          (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none)
      (M.code txt) hw 0
      { t' with owed := some ⟨Instr.msgPayload 2 1, u.view (Instr.msgPayload 2 1),
        u.touchOf t' (Instr.msgPayload 2 1), hw.timingCell 0, cellFold (hw.timingCell 0) L,
        true⟩ }
      (((L.length + 1), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [tickEv, touchEv,
          .send 0 ⟨0, 0, (u1.atJoin
            (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none).uarchAt
          (L.length + 1) (hw.timingCell 0)) (Instr.msgPayload 2 1)
          (u.touchOf t' (Instr.msgPayload 2 1)))) ::
        idxList (L.length + 2)
          [.send 0 ⟨0, 0, (u1.atJoin
            (M.code txt).joinAt).reg 2⟩ 0 false none]) :=
    Thread.touch (t := { t' with owed := some ⟨Instr.msgPayload 2 1,
      u.view (Instr.msgPayload 2 1), u.touchOf t' (Instr.msgPayload 2 1), hw.timingCell 0,
      cellFold (hw.timingCell 0) L, true⟩ })
      (p := ⟨Instr.msgPayload 2 1, u.view (Instr.msgPayload 2 1),
        u.touchOf t' (Instr.msgPayload 2 1), hw.timingCell 0,
        cellFold (hw.timingCell 0) L, true⟩) rfl rfl hcont
  have hevEqTouch : (((L.length + 1), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [tickEv, touchEv,
          .send 0 ⟨0, 0, (u1.atJoin
            (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none).uarchAt
          (L.length + 1) (hw.timingCell 0)) (Instr.msgPayload 2 1)
          (u.touchOf t' (Instr.msgPayload 2 1)))) ::
        idxList (L.length + 2)
          [.send 0 ⟨0, 0, (u1.atJoin
            (M.code txt).joinAt).reg 2⟩ 0 false none]) =
      (((L.length + 1), touchEv) ::
        idxList (L.length + 2)
          [.send 0 ⟨0, 0, (u1.atJoin
            (M.code txt).joinAt).reg 2⟩ 0 false none]) := by
    rw [huarch1, htouchdef]
  rw [hevEqTouch] at hderTouch
  have huarch0 : (Execution.ofList (L ++ [tickEv, touchEv,
        .send 0 ⟨0, 0, (u1.atJoin
          (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none).uarchAt
        L.length (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L :=
    sess_uarchAt_append_take
  have hderTick : Thread (Execution.ofList (L ++ [tickEv, touchEv,
        .send 0 ⟨0, 0, (u1.atJoin
          (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none)
      (M.code txt) hw 0
      { t' with owed := some ⟨Instr.msgPayload 2 1, u.view (Instr.msgPayload 2 1),
        u.touchOf t' (Instr.msgPayload 2 1), hw.timingCell 0, cellFold (hw.timingCell 0) L,
        false⟩ }
      (((L.length), tickEv) :: ((L.length + 1), touchEv) ::
        idxList (L.length + 2)
          [.send 0 ⟨0, 0, (u1.atJoin
            (M.code txt).joinAt).reg 2⟩ 0 false none]) :=
    Thread.tick (t := { t' with owed := some ⟨Instr.msgPayload 2 1,
      u.view (Instr.msgPayload 2 1), u.touchOf t' (Instr.msgPayload 2 1), hw.timingCell 0,
      cellFold (hw.timingCell 0) L, false⟩ })
      (p := ⟨Instr.msgPayload 2 1, u.view (Instr.msgPayload 2 1),
        u.touchOf t' (Instr.msgPayload 2 1), hw.timingCell 0,
        cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch0 hderTouch
  refine ⟨t', tickEv, touchEv,
    (u1.atJoin (M.code txt).joinAt).reg 2,
    rfl, rfl, rfl, htouch.2.1, ?_⟩
  refine Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 ?_ hs ?_ hderTick
  · rw [hpc]
    exact F.instrMsg
  · exact sess_domainAt_append (F.domainsF 0) hL (fun e he => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouchdef]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · exact Or.inr (Or.inl ⟨_, rfl, htouch.2.1⟩)) _

end Gabbro.Core.Goal.M1.Session
