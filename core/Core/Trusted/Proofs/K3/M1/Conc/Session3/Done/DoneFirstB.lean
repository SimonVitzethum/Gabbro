module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.Done.DoneMainB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The first appended event of a finished thread of the session body over
  machine B (assignment K3-W5b r2, task 2): from the control a thread of
  context `0` has reached, its next single event (an action or a touch)
  extends it in the appended execution. At the take, the mode hypothesis
  (no appended answer available) decides between the empty and the consuming
  take.
-/

/-- Appending to a finished thread of the session body: its next single
    event extends it in the appended execution. -/
theorem sess_thread_done_append_first {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} {y : Execution} (hL : ∀ e ∈ evList y, SessBEventForm base e)
    (hmode : (∀ (j : Nat) (msg : Message), (evList y)[j]? = some (Ev.recv 0 msg) →
        msg.qid = 0 → ∃ k, j < k ∧ (evList y)[k]? = some Ev.crash) ∨
      ∃ (j : Nat) (msg : Message), (evList y)[j]? = some (Ev.recv 0 msg) ∧ msg.qid = 0 ∧
        msg.label = 0 ∧ msg.payload < 2 ^ 64 ∧ (∀ k, j < k → (evList y)[k]? ≠ some Ev.crash) ∧
        ∀ (j' : Nat) (msg' : Message), (evList y)[j']? = some (Ev.recv 0 msg') →
          msg'.qid = 0 → (∃ k, j' < k ∧ (evList y)[k]? = some Ev.crash) ∨ j' ≤ j)
    {t : TCtl} (ht : SessBInv base t) :
    ∃ (tu : TCtl) (e : Ev),
      CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ [e]) (M.initDom txt) none)
        (M.code txt) hw 0 tu (idxList (evList y).length [e]) ∧
      SessYEvForm e ∧ e.ctx = 0 ∧
      (e.acts = true ∨ ∃ cell w, e = Ev.touch 0 cell w) := by
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
  have ht' : SessBInv base t := ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩
  have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
    hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
  rcases howed with ⟨h0, hpc | hpc | hpc | hpc | hpc⟩ |
    ⟨qd, h0, hins, htkf, hpc⟩ | ⟨qd, h0, -, htk0, hpc⟩ |
    ⟨qd, h0, hins, htkf, hpc⟩ | ⟨qd, h0, -, htk0, hpc⟩ |
    ⟨qd, h0, hins, htkf, hpc⟩ | ⟨qd, h0, -, htk0, hpc⟩ |
    ⟨qd, h0, hins, htkf, hpc⟩ | ⟨qd, h0, -, htk0, hpc⟩ |
    ⟨qd, h0, hins, htkf, hpc⟩ | ⟨qd, h0, -, htk0, hpc⟩
  · -- At the ask: the ask event alone.
    have hemZ : Emits (Execution.ofList (evList y ++ [.ask 0 0]) (M.initDom txt) none) hw
        (fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) (evList y)) (t.view ins')) 0
        (evList y).length (t.atJoin (M.code txt).joinAt) (Instr.ask 0) (.ask 0 0)
        ((t.atJoin (M.code txt).joinAt).next) := by
      have h := Emits.ask (x := Execution.ofList (evList y ++ [.ask 0 0])
          (M.initDom txt) none) (hw := hw)
        (dur := fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) (evList y))
          (t.view ins')) (c := 0) (i := (evList y).length)
        (t := t.atJoin (M.code txt).joinAt) 0
      rwa [hreg0] at h
    refine ⟨t, .ask 0 0, Or.inl rfl,
      Thread.emit 0 (cellFold (hw.timingCell 0) (evList y)) h0 ?_ hemZ ?_
        (Thread.done _), Or.inl rfl, rfl, Or.inl rfl⟩
    · rw [hpc]
      exact F.instrAsk
    · exact sess_domainAt_append (F.domainsF 0) hL (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl rfl) _
  · -- At the take: the tick of the take alone, in either mode.
    set tickEv : Ev := .tick 0 (hw.dur (Instr.take 1 0) (cellFold (hw.timingCell 0) (evList y))
      (t.view (Instr.take 1 0))) (Instr.take 1 0).readsArrival with htickdef
    have huarch0 : (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none).uarchAt
        (evList y).length (hw.timingCell 0) = cellFold (hw.timingCell 0) (evList y) :=
      sess_uarchAt_append_take
    have hdom : ∀ i, (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none).DomainAt
        0 i 0 :=
      fun i => sess_domainAt_append (F.domainsF 0) hL (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))) i
    rcases hmode with hnone | hmid
    · -- Empty take.
      have hs : Silent (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none)
          hw.hash 0 (evList y).length (t.atJoin (M.code txt).joinAt) (Instr.take 1 0)
          { t.atJoin (M.code txt).joinAt with
            msg := fun r => if r = 1 then none else (t.atJoin (M.code txt).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab r,
            pc := (t.atJoin (M.code txt).joinAt).pc + 1 } :=
        Silent.takeNone 1 0 (fun j' msg' hev' hqid' hHb' => by
          have hlt : j' < (evList y).length :=
            (ofList_wellFormed_any (evs := evList y ++ [tickEv])
              (dom := M.initDom txt) (dur := none)).hbForward _ _ hHb'
          have hevL : (evList y)[j']? = some (.recv 0 msg') := by
            have h2 : (evList y ++ [tickEv])[j']? = some (.recv 0 msg') := hev'
            rwa [List.getElem?_append_left hlt] at h2
          have hqid0 : msg'.qid = 0 := by
            rw [hreg0] at hqid'
            exact hqid'
          obtain ⟨k, hjk, hk⟩ := hnone j' msg' hevL hqid0
          have hklt : k < (evList y).length := (List.getElem?_eq_some_iff.mp hk).choose
          have hevK : (evList y ++ [tickEv])[k]? = some .crash := by
            rw [List.getElem?_append_left hklt]
            exact hk
          have hevLZ : (evList y ++ [tickEv])[j']? = some (.recv 0 msg') := hev'
          have hevN : (evList y ++ [tickEv])[(evList y).length]? = some tickEv := by
            rw [List.getElem?_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem?_cons_zero]
          exact ⟨k, hevK,
            hb_crash_right_pg hjk ⟨.recv 0 msg', hevLZ⟩ hevK,
            hb_crash_left_pg (by omega) hevK ⟨tickEv, hevN⟩⟩)
      refine ⟨t, tickEv, Or.inl rfl, ?_, ?_, rfl, Or.inl ?_⟩
      · refine Thread.silent 0 (cellFold (hw.timingCell 0) (evList y)) h0 ?_ hs
          (hdom _) ?_
        · rw [hpc]
          exact F.instrTake
        · refine Thread.tick (p := ⟨_, _, _, _, _, _⟩) rfl rfl huarch0 (Thread.done _)
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htickdef]
        exact acts_tick_pg _ _
    · -- Consuming take.
      obtain ⟨j, msg0, hj, hqid0, hlab0, hpay0, hnocrash, hmaxL⟩ := hmid
      have hjlt : j < (evList y).length := (List.getElem?_eq_some_iff.mp hj).choose
      have hevJ : (evList y ++ [tickEv])[j]? = some (.recv 0 msg0) := by
        rw [List.getElem?_append_left hjlt]
        exact hj
      have hevN : (evList y ++ [tickEv])[(evList y).length]? = some tickEv := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
      have hs : Silent (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none)
          hw.hash 0 (evList y).length (t.atJoin (M.code txt).joinAt) (Instr.take 1 0)
          { t.atJoin (M.code txt).joinAt with
            msg := fun r => if r = 1 then some (j, msg0)
              else (t.atJoin (M.code txt).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) msg0.label)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab r,
            pc := (t.atJoin (M.code txt).joinAt).pc + 1 } :=
        Silent.take 1 0 j msg0 hevJ (by rw [hreg0]; exact hqid0)
          (Hb.po ⟨by omega, .recv 0 msg0, tickEv, hevJ, hevN, rfl, rfl, rfl⟩)
          (by
            rintro ⟨k, hkEv, hk1, hk2⟩
            have hkj : j < k := (ofList_wellFormed_any (evs := evList y ++ [tickEv])
              (dom := M.initDom txt) (dur := none)).hbForward _ _ hk1
            have hkL : k < (evList y).length :=
              (ofList_wellFormed_any (evs := evList y ++ [tickEv])
                (dom := M.initDom txt) (dur := none)).hbForward _ _ hk2
            have hkEvL : (evList y)[k]? = some .crash := by
              have h2 : (evList y ++ [tickEv])[k]? = some .crash := hkEv
              rwa [List.getElem?_append_left hkL] at h2
            exact hnocrash k hkj hkEvL)
          (fun j' msg' hev' hqid' hHb' hnc' => by
            have hlt : j' < (evList y).length :=
              (ofList_wellFormed_any (evs := evList y ++ [tickEv])
                (dom := M.initDom txt) (dur := none)).hbForward _ _ hHb'
            have hevL : (evList y)[j']? = some (.recv 0 msg') := by
              have h2 : (evList y ++ [tickEv])[j']? = some (.recv 0 msg') := hev'
              rwa [List.getElem?_append_left hlt] at h2
            have hqid0' : msg'.qid = 0 := by
              rw [hreg0] at hqid'
              exact hqid'
            have hevLZ : (evList y ++ [tickEv])[j']? = some (.recv 0 msg') := hev'
            rcases hmaxL j' msg' hevL hqid0' with ⟨k, hjk, hk⟩ | hj'le
            · exfalso
              apply hnc'
              have hklt : k < (evList y).length :=
                (List.getElem?_eq_some_iff.mp hk).choose
              have hevK : (evList y ++ [tickEv])[k]? = some .crash := by
                rw [List.getElem?_append_left hklt]
                exact hk
              exact ⟨k, hevK,
                hb_crash_right_pg hjk ⟨.recv 0 msg', hevLZ⟩ hevK,
                hb_crash_left_pg (by omega) hevK ⟨tickEv, hevN⟩⟩
            · rcases (by omega : j' = j ∨ j' < j) with rfl | hj'lt
              · exact Or.inl rfl
              · exact Or.inr (Hb.po ⟨hj'lt, .recv 0 msg', .recv 0 msg0, hevLZ, hevJ,
                  rfl, rfl, rfl⟩))
      refine ⟨t, tickEv, Or.inl rfl, ?_, ?_, rfl, Or.inl ?_⟩
      · refine Thread.silent 0 (cellFold (hw.timingCell 0) (evList y)) h0 ?_ hs
          (hdom _) ?_
        · rw [hpc]
          exact F.instrTake
        · refine Thread.tick (p := ⟨_, _, _, _, _, _⟩) rfl rfl huarch0 (Thread.done _)
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htickdef]
        exact acts_tick_pg _ _
  · -- At the payload read: its tick alone.
    set tickEv : Ev := .tick 0 (hw.dur (Instr.msgPayload 2 1)
      (cellFold (hw.timingCell 0) (evList y)) (t.view (Instr.msgPayload 2 1)))
      (Instr.msgPayload 2 1).readsArrival with htickdef
    have huarch0 : (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none).uarchAt
        (evList y).length (hw.timingCell 0) = cellFold (hw.timingCell 0) (evList y) :=
      sess_uarchAt_append_take
    refine ⟨t, tickEv, Or.inl rfl, ?_, ?_, rfl, Or.inl ?_⟩
    · refine Thread.silent 0 (cellFold (hw.timingCell 0) (evList y)) h0 ?_
        (Silent.msgPayload 2 1) ?_ ?_
      · rw [hpc]
        exact F.instrMsg
      · exact sess_domainAt_append (F.domainsF 0) hL (fun e he => by
          simp only [List.mem_singleton] at he
          subst he
          rw [htickdef]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))) _
      · refine Thread.tick (p := ⟨_, _, _, _, _, _⟩) rfl rfl huarch0 (Thread.done _)
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htickdef]
      exact acts_tick_pg _ _
  · -- At the send: the send event alone.
    refine ⟨t, .send 0 ⟨0, 0, (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none,
      Or.inl rfl, sess_thread_append_send (hw := hw) F hL ht' h0 hpc, ?_, rfl,
      Or.inl rfl⟩
    exact Or.inr (Or.inl ⟨_, rfl, ht'.2.1⟩)
  · -- At the jump: its tick alone.
    set tickEv : Ev := .tick 0 (hw.dur (Instr.jump (base + 1)) (cellFold (hw.timingCell 0) (evList y))
      (t.view (Instr.jump (base + 1)))) (Instr.jump (base + 1)).readsArrival with htickdef
    have huarch0 : (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none).uarchAt
        (evList y).length (hw.timingCell 0) = cellFold (hw.timingCell 0) (evList y) :=
      sess_uarchAt_append_take
    refine ⟨t, tickEv, Or.inl rfl, ?_, ?_, rfl, Or.inl ?_⟩
    · refine Thread.silent 0 (cellFold (hw.timingCell 0) (evList y)) h0 ?_
        (Silent.jump (base + 1)) ?_ ?_
      · rw [hpc]
        exact F.instrJump
      · exact sess_domainAt_append (F.domainsF 0) hL (fun e he => by
          simp only [List.mem_singleton] at he
          subst he
          rw [htickdef]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))) _
      · refine Thread.tick (p := ⟨_, _, _, _, _, _⟩) rfl rfl huarch0 (Thread.done _)
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htickdef]
      exact acts_tick_pg _ _
  · -- Owing the ask's tick: the tick alone.
    set tickEv : Ev := .tick 0 (hw.dur qd.ins (cellFold qd.cell (evList y)) qd.view)
      qd.ins.readsArrival with htickdef
    have huarch0 : (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none).uarchAt
        (evList y).length qd.cell = cellFold qd.cell (evList y) :=
      sess_uarchAt_append_take
    refine ⟨{ t with owed := some ({ qd with w := cellFold qd.cell (evList y) } : Pending) }, tickEv,
      Or.inr ⟨qd, ({ qd with w := cellFold qd.cell (evList y) } : Pending), h0, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, fun ht' => by rw [htkf] at ht'; cases ht'⟩, ?_, ?_, rfl,
      Or.inl ?_⟩
    · exact Thread.tick (t := { t with owed := some ({ qd with w := cellFold qd.cell (evList y) } : Pending) })
        (p := ({ qd with w := cellFold qd.cell (evList y) } : Pending)) rfl htkf huarch0
        (Thread.done _)
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htickdef]
      exact acts_tick_pg _ _
  · -- Owing the ask's touch: the touch alone.
    set touchEv : Ev := .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)
      with htouchdef
    have huarch0 : (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none).uarchAt
        (evList y).length qd.cell = cellFold qd.cell (evList y) :=
      sess_uarchAt_append_take
    have hder : Thread (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none)
        (M.code txt) hw 0 t
        (idxList (evList y).length [touchEv]) := by
      have h : Thread (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none)
          (M.code txt) hw 0 t
          ((((evList y).length), .touch 0 qd.cell (hw.touch
            ((Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none).uarchAt
              (evList y).length qd.cell) qd.ins qd.touch)) :: []) :=
        Thread.touch (t := t) (p := qd) (i := (evList y).length) h0 htk0 (Thread.done _)
      rwa [huarch0, ← htouchdef] at h
    exact ⟨t, touchEv, Or.inl rfl, hder, by
      rw [htouchdef]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))), rfl,
      Or.inr ⟨qd.cell, _, rfl⟩⟩
  · -- Owing the take's tick: the tick alone.
    set tickEv : Ev := .tick 0 (hw.dur qd.ins (cellFold qd.cell (evList y)) qd.view)
      qd.ins.readsArrival with htickdef
    have huarch0 : (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none).uarchAt
        (evList y).length qd.cell = cellFold qd.cell (evList y) :=
      sess_uarchAt_append_take
    refine ⟨{ t with owed := some ({ qd with w := cellFold qd.cell (evList y) } : Pending) }, tickEv,
      Or.inr ⟨qd, ({ qd with w := cellFold qd.cell (evList y) } : Pending), h0, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, fun ht' => by rw [htkf] at ht'; cases ht'⟩, ?_, ?_, rfl,
      Or.inl ?_⟩
    · exact Thread.tick (t := { t with owed := some ({ qd with w := cellFold qd.cell (evList y) } : Pending) })
        (p := ({ qd with w := cellFold qd.cell (evList y) } : Pending)) rfl htkf huarch0
        (Thread.done _)
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htickdef]
      exact acts_tick_pg _ _
  · -- Owing the take's touch: the touch alone.
    set touchEv : Ev := .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)
      with htouchdef
    have huarch0 : (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none).uarchAt
        (evList y).length qd.cell = cellFold qd.cell (evList y) :=
      sess_uarchAt_append_take
    have hder : Thread (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none)
        (M.code txt) hw 0 t
        (idxList (evList y).length [touchEv]) := by
      have h : Thread (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none)
          (M.code txt) hw 0 t
          ((((evList y).length), .touch 0 qd.cell (hw.touch
            ((Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none).uarchAt
              (evList y).length qd.cell) qd.ins qd.touch)) :: []) :=
        Thread.touch (t := t) (p := qd) (i := (evList y).length) h0 htk0 (Thread.done _)
      rwa [huarch0, ← htouchdef] at h
    exact ⟨t, touchEv, Or.inl rfl, hder, by
      rw [htouchdef]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))), rfl,
      Or.inr ⟨qd.cell, _, rfl⟩⟩
  · -- Owing the payload read's tick: the tick alone.
    set tickEv : Ev := .tick 0 (hw.dur qd.ins (cellFold qd.cell (evList y)) qd.view)
      qd.ins.readsArrival with htickdef
    have huarch0 : (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none).uarchAt
        (evList y).length qd.cell = cellFold qd.cell (evList y) :=
      sess_uarchAt_append_take
    refine ⟨{ t with owed := some ({ qd with w := cellFold qd.cell (evList y) } : Pending) }, tickEv,
      Or.inr ⟨qd, ({ qd with w := cellFold qd.cell (evList y) } : Pending), h0, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, fun ht' => by rw [htkf] at ht'; cases ht'⟩, ?_, ?_, rfl,
      Or.inl ?_⟩
    · exact Thread.tick (t := { t with owed := some ({ qd with w := cellFold qd.cell (evList y) } : Pending) })
        (p := ({ qd with w := cellFold qd.cell (evList y) } : Pending)) rfl htkf huarch0
        (Thread.done _)
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htickdef]
      exact acts_tick_pg _ _
  · -- Owing the payload read's touch: the touch alone.
    set touchEv : Ev := .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)
      with htouchdef
    have huarch0 : (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none).uarchAt
        (evList y).length qd.cell = cellFold qd.cell (evList y) :=
      sess_uarchAt_append_take
    have hder : Thread (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none)
        (M.code txt) hw 0 t
        (idxList (evList y).length [touchEv]) := by
      have h : Thread (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none)
          (M.code txt) hw 0 t
          ((((evList y).length), .touch 0 qd.cell (hw.touch
            ((Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none).uarchAt
              (evList y).length qd.cell) qd.ins qd.touch)) :: []) :=
        Thread.touch (t := t) (p := qd) (i := (evList y).length) h0 htk0 (Thread.done _)
      rwa [huarch0, ← htouchdef] at h
    exact ⟨t, touchEv, Or.inl rfl, hder, by
      rw [htouchdef]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))), rfl,
      Or.inr ⟨qd.cell, _, rfl⟩⟩
  · -- Owing the send's tick: the tick alone.
    set tickEv : Ev := .tick 0 (hw.dur qd.ins (cellFold qd.cell (evList y)) qd.view)
      qd.ins.readsArrival with htickdef
    have huarch0 : (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none).uarchAt
        (evList y).length qd.cell = cellFold qd.cell (evList y) :=
      sess_uarchAt_append_take
    refine ⟨{ t with owed := some ({ qd with w := cellFold qd.cell (evList y) } : Pending) }, tickEv,
      Or.inr ⟨qd, ({ qd with w := cellFold qd.cell (evList y) } : Pending), h0, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, fun ht' => by rw [htkf] at ht'; cases ht'⟩, ?_, ?_, rfl,
      Or.inl ?_⟩
    · exact Thread.tick (t := { t with owed := some ({ qd with w := cellFold qd.cell (evList y) } : Pending) })
        (p := ({ qd with w := cellFold qd.cell (evList y) } : Pending)) rfl htkf huarch0
        (Thread.done _)
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htickdef]
      exact acts_tick_pg _ _
  · -- Owing the send's touch: the touch alone.
    set touchEv : Ev := .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)
      with htouchdef
    have huarch0 : (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none).uarchAt
        (evList y).length qd.cell = cellFold qd.cell (evList y) :=
      sess_uarchAt_append_take
    have hder : Thread (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none)
        (M.code txt) hw 0 t
        (idxList (evList y).length [touchEv]) := by
      have h : Thread (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none)
          (M.code txt) hw 0 t
          ((((evList y).length), .touch 0 qd.cell (hw.touch
            ((Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none).uarchAt
              (evList y).length qd.cell) qd.ins qd.touch)) :: []) :=
        Thread.touch (t := t) (p := qd) (i := (evList y).length) h0 htk0 (Thread.done _)
      rwa [huarch0, ← htouchdef] at h
    exact ⟨t, touchEv, Or.inl rfl, hder, by
      rw [htouchdef]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))), rfl,
      Or.inr ⟨qd.cell, _, rfl⟩⟩
  · -- Owing the jump's tick: the tick alone.
    set tickEv : Ev := .tick 0 (hw.dur qd.ins (cellFold qd.cell (evList y)) qd.view)
      qd.ins.readsArrival with htickdef
    have huarch0 : (Execution.ofList (evList y ++ [tickEv]) (M.initDom txt) none).uarchAt
        (evList y).length qd.cell = cellFold qd.cell (evList y) :=
      sess_uarchAt_append_take
    refine ⟨{ t with owed := some ({ qd with w := cellFold qd.cell (evList y) } : Pending) }, tickEv,
      Or.inr ⟨qd, ({ qd with w := cellFold qd.cell (evList y) } : Pending), h0, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, fun ht' => by rw [htkf] at ht'; cases ht'⟩, ?_, ?_, rfl,
      Or.inl ?_⟩
    · exact Thread.tick (t := { t with owed := some ({ qd with w := cellFold qd.cell (evList y) } : Pending) })
        (p := ({ qd with w := cellFold qd.cell (evList y) } : Pending)) rfl htkf huarch0
        (Thread.done _)
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htickdef]
      exact acts_tick_pg _ _
  · -- Owing the jump's touch: the touch alone.
    set touchEv : Ev := .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)
      with htouchdef
    have huarch0 : (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none).uarchAt
        (evList y).length qd.cell = cellFold qd.cell (evList y) :=
      sess_uarchAt_append_take
    have hder : Thread (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none)
        (M.code txt) hw 0 t
        (idxList (evList y).length [touchEv]) := by
      have h : Thread (Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none)
          (M.code txt) hw 0 t
          ((((evList y).length), .touch 0 qd.cell (hw.touch
            ((Execution.ofList (evList y ++ [touchEv]) (M.initDom txt) none).uarchAt
              (evList y).length qd.cell) qd.ins qd.touch)) :: []) :=
        Thread.touch (t := t) (p := qd) (i := (evList y).length) h0 htk0 (Thread.done _)
      rwa [huarch0, ← htouchdef] at h
    exact ⟨t, touchEv, Or.inl rfl, hder, by
      rw [htouchdef]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))), rfl,
      Or.inr ⟨qd.cell, _, rfl⟩⟩

end Gabbro.Core.Goal.M1.Session
