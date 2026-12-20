module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.Done.DoneAppendB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Appending a take of the session body over machine B to the next send
  (assignment K3-W5b r2, tasks 1–2): from a control standing at the take owing
  nothing, an appended answer, the take's tick and touch, the payload read's
  tick and touch and the send extend the thread.
-/

/-- From a control standing at the take owing nothing, an appended answer of
    payload `vv`, the take's tick and touch, the payload read's tick and touch
    and the next send extend the thread. -/
theorem sess_thread_append_takeRecv {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} {L : List Ev} (hL : ∀ e ∈ L, SessBEventForm base e) {u : TCtl}
    (hu : SessBInv base u) (h0 : u.owed = none) (hpc : u.pc = base + 1) {vv : Nat}
    (hvv : vv < 2 ^ 64) :
    ∃ (t' : TCtl) (tickEv touchEv tick2Ev touch2Ev : Ev) (vv2 : Nat),
      t' = { u.atJoin (M.code txt).joinAt with
        msg := fun r => if r = 1 then some (L.length, ⟨0, 0, vv⟩)
          else (u.atJoin (M.code txt).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel (joinLabel ((u.atJoin (M.code txt).joinAt).lab 0) 0)
            ((u.atJoin (M.code txt).joinAt).ctlLab)
          else (u.atJoin (M.code txt).joinAt).msgLab r,
        pc := (u.atJoin (M.code txt).joinAt).pc + 1 } ∧
      tickEv = .tick 0 (hw.dur (Instr.take 1 0) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.take 1 0))) (Instr.take 1 0).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.take 1 0) (u.touchOf t' (Instr.take 1 0))) ∧
      vv2 < 2 ^ 64 ∧
      (∀ e ∈ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none], SessYEvForm e) ∧
      Thread (Execution.ofList
          (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
            .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
        (M.code txt) hw 0 u
        (idxList L.length [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) := by
  set t' : TCtl := { u.atJoin (M.code txt).joinAt with
    msg := fun r => if r = 1 then some (L.length, ⟨0, 0, vv⟩)
      else (u.atJoin (M.code txt).joinAt).msg r,
    msgLab := fun r => if r = 1 then
      joinLabel (joinLabel ((u.atJoin (M.code txt).joinAt).lab 0) 0)
        ((u.atJoin (M.code txt).joinAt).ctlLab)
      else (u.atJoin (M.code txt).joinAt).msgLab r,
    pc := (u.atJoin (M.code txt).joinAt).pc + 1 } with ht'def
  set u1 : TCtl := { t' with owed := none } with hu1def
  set tickEv : Ev := .tick 0 (hw.dur (Instr.take 1 0) (cellFold (hw.timingCell 0) L)
    (u.view (Instr.take 1 0))) (Instr.take 1 0).readsArrival with htickdef
  set touchEv : Ev := .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
    (Instr.take 1 0) (u.touchOf t' (Instr.take 1 0))) with htouchdef
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, -⟩ := hu
  have hctl' : (u.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  have hctlLab := sessBInv_ctlLab (C := M.code txt) (t := u) hctl
  have hlab0' : (u.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
  have hreg0 : (u.atJoin (M.code txt).joinAt).reg 0 = 0 :=
    hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
  have hu1 : SessBInv base u1 := by
    refine ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
      Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ?_))⟩⟩
    · intro r
      by_cases hr1 : r = 1
      · subst hr1
        show joinLabel (joinLabel ((u.atJoin (M.code txt).joinAt).lab 0) 0)
          ((u.atJoin (M.code txt).joinAt).ctlLab) = 0
        rw [hlab0', hctlLab]
        simp only [joinLabel_zero_zero]
      · simp only [hu1def, ht'def, hr1, ↓reduceIte]
        exact hmsgLab r
    · intro r hr
      simp only [hu1def, ht'def, hr, ↓reduceIte]
      exact hmsg r hr
    · intro pp mm h
      have h2 : some (L.length, (⟨0, 0, vv⟩ : Message)) = some (pp, mm) := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨rfl, rfl, hvv⟩
    · show u.pc + 1 = base + 2
      rw [hpc]
  have hpc1 : u1.pc = base + 2 := by
    show u.pc + 1 = base + 2
    rw [hpc]
  have hL' : ∀ e ∈ L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv], SessBEventForm base e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, 0, vv⟩, rfl, rfl, hvv⟩))))
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouchdef]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  obtain ⟨t2', tick2Ev, touch2Ev, vv2, -, htick2eq, htouch2eq, hvv2, hcont0⟩ :=
    sess_thread_append_msg (hw := hw) F hL' hu1 rfl hpc1
  have hList : (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv]) ++
      [tick2Ev, touch2Ev, .send 0 ⟨0, 0, vv2⟩ 0 false none] =
      L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none] :=
    List.append_assoc _ _ _
  have hLen : (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv]).length = L.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hcont0
  have hevJ : (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none])[L.length]? = some (.recv 0 ⟨0, 0, vv⟩) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have hevN : (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none])[L.length + 1]? = some tickEv := by
    rw [List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hHb : Hb (Execution.ofList
      (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none) L.length (L.length + 1) :=
    Hb.po ⟨by omega, .recv 0 ⟨0, 0, vv⟩, tickEv, hevJ, hevN, rfl, rfl, rfl⟩
  have hNotCrash : ¬ (Execution.ofList
      (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).CrashBetween
      L.length (L.length + 1) := by
    rintro ⟨k, -, hk1, hk2⟩
    have h1 := (ofList_wellFormed_any (evs :=
      L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (dom := M.initDom txt)
      (dur := none)).hbForward _ _ hk1
    have h2 := (ofList_wellFormed_any (evs :=
      L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (dom := M.initDom txt)
      (dur := none)).hbForward _ _ hk2
    omega
  have hMax : ∀ j' msg',
      (Execution.ofList (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).event j' =
        some (.recv 0 msg') →
      msg'.qid = (u.atJoin (M.code txt).joinAt).reg 0 →
      Hb (Execution.ofList (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none) j' (L.length + 1) →
      ¬ (Execution.ofList (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).CrashBetween j'
        (L.length + 1) →
      j' = L.length ∨ Hb (Execution.ofList
        (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none) j' L.length := by
    intro j' msg' hev' _ hHb' _
    have hlt : j' < L.length + 1 := (ofList_wellFormed_any (evs :=
      L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (dom := M.initDom txt)
      (dur := none)).hbForward _ _ hHb'
    rcases (by omega : j' < L.length ∨ j' = L.length) with hj'lt | rfl
    · exact Or.inr (Hb.po ⟨by omega, .recv 0 msg', .recv 0 ⟨0, 0, vv⟩, hev', hevJ, rfl,
        rfl, rfl⟩)
    · exact Or.inl rfl
  have hs : Silent (Execution.ofList
      (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
      hw.hash 0 (L.length + 1) (u.atJoin (M.code txt).joinAt) (Instr.take 1 0) t' :=
    Silent.take 1 0 L.length ⟨0, 0, vv⟩ hevJ (by rw [hreg0]) hHb hNotCrash hMax
  have huarch1 : (Execution.ofList
      (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
      (L.length + 1) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1' := sess_uarchAt_append_add (dom := M.initDom txt) (L := L)
      (tail := [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) 1 (hw.timingCell 0)
    rw [h1']
    exact cellFold_append_single_none rfl
  have huarch2 : (Execution.ofList
      (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
      (L.length + 2) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h2' := sess_uarchAt_append_add (dom := M.initDom txt) (L := L)
      (tail := [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) 2 (hw.timingCell 0)
    rw [h2']
    exact cellFold_append_none (fun e he => by
      have htake : ([.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none] : List Ev).take 2 =
          [.recv 0 ⟨0, 0, vv⟩, tickEv] := rfl
      rw [htake] at he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl)
  have hderTouch : Thread (Execution.ofList
      (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
      (M.code txt) hw 0
      { t' with owed := some ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0, cellFold (hw.timingCell 0) L,
        true⟩ }
      (((L.length + 2), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
          (L.length + 2) (hw.timingCell 0)) (Instr.take 1 0)
          (u.touchOf t' (Instr.take 1 0)))) ::
        idxList (L.length + 3) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) :=
    Thread.touch (t := { t' with owed := some ⟨Instr.take 1 0,
      u.view (Instr.take 1 0), u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
      cellFold (hw.timingCell 0) L, true⟩ })
      (p := ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
        cellFold (hw.timingCell 0) L, true⟩) rfl rfl hcont0
  have hevEqTouch : (((L.length + 2), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
          (L.length + 2) (hw.timingCell 0)) (Instr.take 1 0)
          (u.touchOf t' (Instr.take 1 0)))) ::
        idxList (L.length + 3) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) =
      (((L.length + 2), touchEv) ::
        idxList (L.length + 3) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) := by
    rw [huarch2, htouchdef]
  rw [hevEqTouch] at hderTouch
  have hderTick : Thread (Execution.ofList
      (L ++ [.recv 0 ⟨0, 0, vv⟩, tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
      (M.code txt) hw 0
      { t' with owed := some ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0, cellFold (hw.timingCell 0) L,
        false⟩ }
      (((L.length + 1), tickEv) :: ((L.length + 2), touchEv) ::
        idxList (L.length + 3) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) :=
    Thread.tick (t := { t' with owed := some ⟨Instr.take 1 0,
      u.view (Instr.take 1 0), u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
      cellFold (hw.timingCell 0) L, false⟩ })
      (p := ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
        cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch1 hderTouch
  refine ⟨t', tickEv, touchEv, tick2Ev, touch2Ev, vv2, ht'def, htickdef, htouchdef,
    hvv2, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨0, 0, vv⟩, rfl, rfl, hvv⟩)))
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htouchdef]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
    · rw [htick2eq]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htouch2eq]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
    · exact Or.inr (Or.inl ⟨vv2, rfl, hvv2⟩)
  · refine Thread.answer (Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 ?_ hs ?_
      hderTick)
    · rw [hpc]
      exact F.instrTake
    · exact sess_domainAt_append (F.domainsF 0) hL (fun e he => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨0, 0, vv⟩, rfl, rfl, hvv⟩)))
        · rw [htickdef]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · rw [htouchdef]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
        · rw [htick2eq]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · rw [htouch2eq]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
        · exact Or.inr (Or.inl ⟨vv2, rfl, hvv2⟩)) _

end Gabbro.Core.Goal.M1.Session
