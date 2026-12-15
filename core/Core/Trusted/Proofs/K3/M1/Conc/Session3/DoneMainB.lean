module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.DonePrefixB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.DoneAskJumpB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Appending to a finished thread of the session body over machine B
  (assignment K3-W5b r2, tasks 1–2; the `DoneMainF1B` pattern of W1e): from
  the control a thread of context `0` has reached (kept in `SessBInv`), the
  events to its next send extend it in the execution built by appending to
  the event list, in any take mode. The appended tick of an instruction the
  thread still owes is charged to the timing-cell state the appended list
  has reached.
-/

/-- The take provider for the ask and jump wrappers: in any take mode, a
    control at the take extends to a send. -/
theorem sess_take_provider {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} :
    ∀ {L' : List Ev} {u' : TCtl}, (∀ e ∈ L', SessBEventForm e) →
      SessTakeMode L' → SessBInv u' → u'.owed = none → u'.pc = 2 →
      ∃ tail, Thread (Execution.ofList (L' ++ tail) (M.initDom txt) none)
          (M.code txt) hw 0 u' (idxList L'.length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧
        ∃ (k : Nat) (v : Nat), tail[k]? = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) ∧ v < 2 ^ 64 := by
  intro L' u' hL' hmode' hu' h0' hpc'
  rcases hmode' with h | h | h
  · obtain ⟨t', tickEv, touchEv, tick2Ev, touch2Ev, vv2, -, -, -, hvv2, hY, hcont⟩ :=
      sess_thread_append_takeNone F hL' hu' h0' hpc' h
    exact ⟨[tickEv, touchEv, tick2Ev, touch2Ev,
      .send 0 ⟨0, 0, vv2⟩ 0 false none], hcont, hY, ⟨4, vv2, rfl, hvv2⟩⟩
  · obtain ⟨j, msg0, hj, hqid0, hlab0, hpay0, hnocrash, hmaxL⟩ := h
    obtain ⟨t', tickEv, touchEv, tick2Ev, touch2Ev, vv2, -, -, -, hvv2, hY, hcont⟩ :=
      sess_thread_append_takeExisting F hL' hu' h0' hpc' hj hqid0 hlab0 hpay0 hnocrash hmaxL
    exact ⟨[tickEv, touchEv, tick2Ev, touch2Ev,
      .send 0 ⟨0, 0, vv2⟩ 0 false none], hcont, hY, ⟨4, vv2, rfl, hvv2⟩⟩
  · obtain ⟨t', tickEv, touchEv, tick2Ev, touch2Ev, vv2, -, -, -, hvv2, hY, hcont⟩ :=
      sess_thread_append_takeRecv F hL' hu' h0' hpc'
        (vv := 0) (pow_pos (show (0 : Nat) < 2 by omega) 64)
    exact ⟨[.recv 0 ⟨0, 0, 0⟩, tickEv, touchEv, tick2Ev, touch2Ev,
      .send 0 ⟨0, 0, vv2⟩ 0 false none], hcont, hY, ⟨5, vv2, rfl, hvv2⟩⟩

/-- Appending to a finished thread of the session body: the events to its
    next send extend it in the appended execution. -/
theorem sess_thread_done_append_send {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} {y : Execution} (hL : ∀ e ∈ evList y, SessBEventForm e)
    (hmode : SessTakeMode (evList y)) {t : TCtl} (ht : SessBInv t) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
        (M.code txt) hw 0 tu (idxList (evList y).length tail) ∧
      (∀ e ∈ tail, SessYEvForm e) ∧
      ∃ (k : Nat) (v : Nat), tail[k]? = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) ∧ v < 2 ^ 64 := by
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
  have ht' : SessBInv t := ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩
  rcases howed with ⟨h0, hpc | hpc | hpc | hpc | hpc⟩ |
    ⟨qd, h0, hins, htkf, hpc⟩ | ⟨qd, h0, -, htk0, hpc⟩ |
    ⟨qd, h0, hins, htkf, hpc⟩ | ⟨qd, h0, -, htk0, hpc⟩ |
    ⟨qd, h0, hins, htkf, hpc⟩ | ⟨qd, h0, -, htk0, hpc⟩ |
    ⟨qd, h0, hins, htkf, hpc⟩ | ⟨qd, h0, -, htk0, hpc⟩ |
    ⟨qd, h0, hins, htkf, hpc⟩ | ⟨qd, h0, -, htk0, hpc⟩
  · -- Owing nothing: dispatch on the address.
    rcases hpc with hpc | hpc | hpc | hpc | hpc
    · -- At the ask.
      obtain ⟨tickEv, touchEv, tail', -, -, hY, ⟨tail, rfl, k, v, hk, hv⟩, hcont⟩ :=
        sess_thread_append_ask_gen F hL ht' h0 hpc hmode sess_take_provider
      exact ⟨t, tail', Or.inl rfl, hcont, hY,
        ⟨3 + k, v, by
          rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          exact hk, hv⟩⟩
    · -- At the take.
      obtain ⟨tail, hcont, hY, k, v, hk, hv⟩ :=
        sess_take_provider F hL hmode ht' h0 hpc
      exact ⟨t, tail, Or.inl rfl, hcont, hY, ⟨k, v, hk, hv⟩⟩
    · -- At the payload read.
      obtain ⟨t', tickEv, touchEv, vv2, -, -, -, hvv2, hcont⟩ :=
        sess_thread_append_msg (hw := hw) F hL ht' h0 hpc
      refine ⟨t, [tickEv, touchEv, .send 0 ⟨0, 0, vv2⟩ 0 false none], Or.inl rfl,
        hcont, ?_, ⟨2, vv2, rfl, hvv2⟩⟩
      intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · exact Or.inr (Or.inl ⟨vv2, rfl, hvv2⟩)
    · -- At the send.
      refine ⟨t, [.send 0 ⟨0, 0, (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none],
        Or.inl rfl, sess_thread_append_send (hw := hw) F hL ht' h0 hpc, ?_,
        ⟨0, _, rfl, ht'.2.1⟩⟩
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inl ⟨_, rfl, ht'.2.1⟩)
    · -- At the jump.
      obtain ⟨tickEv, touchEv, tail', -, -, hY, ⟨tail, rfl, k, v, hk, hv⟩, hcont⟩ :=
        sess_thread_append_jump_gen F hL ht' h0 hpc hmode sess_take_provider
      exact ⟨t, tail', Or.inl rfl, hcont, hY,
        ⟨2 + k, v, by
          rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          exact hk, hv⟩⟩
  · -- Owing the ask's tick, standing at the take.
    refine sess_thread_done_prefix_tick F hL ht' h0 htkf (fun {tail} hPtail => ?_) ?_
    · obtain ⟨k, v, hk, hv⟩ := hPtail
      exact ⟨2 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩
    · have ht1 := sessBInv_tick ht' h0 htkf
      have hu1 : SessBInv { t with owed := none } := sessBInv_touch ht1 rfl rfl
      have hL' : ∀ e ∈ evList y ++ [.tick 0 (hw.dur qd.ins (cellFold qd.cell (evList y)) qd.view)
          qd.ins.readsArrival,
          .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)],
          SessBEventForm e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      have hmode' : SessTakeMode (evList y ++ [.tick 0 (hw.dur qd.ins
          (cellFold qd.cell (evList y)) qd.view) qd.ins.readsArrival,
          .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)]) :=
        sess_takeMode_append hmode (fun e he => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨fun msg heq => by cases heq, by intro hh; cases hh⟩
          · exact ⟨fun msg heq => by cases heq, by intro hh; cases hh⟩)
      obtain ⟨tail, hcont, hY, k, v, hk, hv⟩ :=
        sess_take_provider F hL' hmode' hu1 rfl hpc
      exact ⟨tail, hcont, hY, ⟨k, v, hk, hv⟩⟩
  · -- Owing the ask's touch, standing at the take.
    refine sess_thread_done_prefix_touch F hL ht' h0 htk0 (fun {tail} hPtail => ?_) ?_
    · obtain ⟨k, v, hk, hv⟩ := hPtail
      exact ⟨1 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩
    · have hu1 : SessBInv { t with owed := none } := sessBInv_touch ht' h0 htk0
      have hL' : ∀ e ∈ evList y ++ [.touch 0 qd.cell
          (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)],
          SessBEventForm e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_singleton] at h
          subst h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      have hmode' : SessTakeMode (evList y ++ [.touch 0 qd.cell
          (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)]) :=
        sess_takeMode_append hmode (fun e he => by
          simp only [List.mem_singleton] at he
          subst he
          exact ⟨fun msg heq => by cases heq, by intro hh; cases hh⟩)
      obtain ⟨tail, hcont, hY, k, v, hk, hv⟩ :=
        sess_take_provider F hL' hmode' hu1 rfl hpc
      exact ⟨tail, hcont, hY, ⟨k, v, hk, hv⟩⟩
  · -- Owing the take's tick, standing at the payload read.
    refine sess_thread_done_prefix_tick F hL ht' h0 htkf (fun {tail} hPtail => ?_) ?_
    · obtain ⟨k, v, hk, hv⟩ := hPtail
      exact ⟨2 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩
    · have ht1 := sessBInv_tick ht' h0 htkf
      have hu1 : SessBInv { t with owed := none } := sessBInv_touch ht1 rfl rfl
      have hL' : ∀ e ∈ evList y ++ [.tick 0 (hw.dur qd.ins (cellFold qd.cell (evList y)) qd.view)
          qd.ins.readsArrival,
          .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)],
          SessBEventForm e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      obtain ⟨t', tick2Ev, touch2Ev, vv2, -, htick2eq, htouch2eq, hvv2, hcont⟩ :=
        sess_thread_append_msg (hw := hw) F hL' hu1 rfl hpc
      refine ⟨[tick2Ev, touch2Ev, .send 0 ⟨0, 0, vv2⟩ 0 false none], hcont, ?_,
        ⟨2, vv2, rfl, hvv2⟩⟩
      intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · rw [htick2eq]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouch2eq]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · exact Or.inr (Or.inl ⟨vv2, rfl, hvv2⟩)
  · -- Owing the take's touch, standing at the payload read.
    refine sess_thread_done_prefix_touch F hL ht' h0 htk0 (fun {tail} hPtail => ?_) ?_
    · obtain ⟨k, v, hk, hv⟩ := hPtail
      exact ⟨1 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩
    · have hu1 : SessBInv { t with owed := none } := sessBInv_touch ht' h0 htk0
      have hL' : ∀ e ∈ evList y ++ [.touch 0 qd.cell
          (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)],
          SessBEventForm e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_singleton] at h
          subst h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      obtain ⟨t', tick2Ev, touch2Ev, vv2, -, htick2eq, htouch2eq, hvv2, hcont⟩ :=
        sess_thread_append_msg (hw := hw) F hL' hu1 rfl hpc
      refine ⟨[tick2Ev, touch2Ev, .send 0 ⟨0, 0, vv2⟩ 0 false none], hcont, ?_,
        ⟨2, vv2, rfl, hvv2⟩⟩
      intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · rw [htick2eq]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouch2eq]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · exact Or.inr (Or.inl ⟨vv2, rfl, hvv2⟩)
  · -- Owing the payload read's tick, standing at the send.
    refine sess_thread_done_prefix_tick F hL ht' h0 htkf (fun {tail} hPtail => ?_) ?_
    · obtain ⟨k, v, hk, hv⟩ := hPtail
      exact ⟨2 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩
    · have ht1 := sessBInv_tick ht' h0 htkf
      have hu1 : SessBInv { t with owed := none } := sessBInv_touch ht1 rfl rfl
      have hL' : ∀ e ∈ evList y ++ [.tick 0 (hw.dur qd.ins (cellFold qd.cell (evList y)) qd.view)
          qd.ins.readsArrival,
          .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)],
          SessBEventForm e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      refine ⟨[.send 0 ⟨0, 0, (({ t with owed := none } : TCtl).atJoin
          (M.code txt).joinAt).reg 2⟩ 0 false none],
        sess_thread_append_send (hw := hw) F hL' hu1 rfl hpc, ?_, ⟨0, _, rfl, hu1.2.1⟩⟩
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inl ⟨_, rfl, hu1.2.1⟩)
  · -- Owing the payload read's touch, standing at the send.
    refine sess_thread_done_prefix_touch F hL ht' h0 htk0 (fun {tail} hPtail => ?_) ?_
    · obtain ⟨k, v, hk, hv⟩ := hPtail
      exact ⟨1 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩
    · have hu1 : SessBInv { t with owed := none } := sessBInv_touch ht' h0 htk0
      have hL' : ∀ e ∈ evList y ++ [.touch 0 qd.cell
          (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)],
          SessBEventForm e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_singleton] at h
          subst h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      refine ⟨[.send 0 ⟨0, 0, (({ t with owed := none } : TCtl).atJoin
          (M.code txt).joinAt).reg 2⟩ 0 false none],
        sess_thread_append_send (hw := hw) F hL' hu1 rfl hpc, ?_, ⟨0, _, rfl, hu1.2.1⟩⟩
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inl ⟨_, rfl, hu1.2.1⟩)
  · -- Owing the send's tick, standing at the jump.
    refine sess_thread_done_prefix_tick F hL ht' h0 htkf (fun {tail} hPtail => ?_) ?_
    · obtain ⟨k, v, hk, hv⟩ := hPtail
      exact ⟨2 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩
    · have ht1 := sessBInv_tick ht' h0 htkf
      have hu1 : SessBInv { t with owed := none } := sessBInv_touch ht1 rfl rfl
      have hL' : ∀ e ∈ evList y ++ [.tick 0 (hw.dur qd.ins (cellFold qd.cell (evList y)) qd.view)
          qd.ins.readsArrival,
          .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)],
          SessBEventForm e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      have hmode' : SessTakeMode (evList y ++ [.tick 0 (hw.dur qd.ins
          (cellFold qd.cell (evList y)) qd.view) qd.ins.readsArrival,
          .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)]) :=
        sess_takeMode_append hmode (fun e he => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨fun msg heq => by cases heq, by intro hh; cases hh⟩
          · exact ⟨fun msg heq => by cases heq, by intro hh; cases hh⟩)
      obtain ⟨tickJ, touchJ, tail', -, -, hY, ⟨tail0, rfl, k, v, hk, hv⟩, hcont⟩ :=
        sess_thread_append_jump_gen F hL' hu1 rfl hpc hmode' sess_take_provider
      exact ⟨tail', hcont, hY, ⟨2 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩⟩
  · -- Owing the send's touch, standing at the jump.
    refine sess_thread_done_prefix_touch F hL ht' h0 htk0 (fun {tail} hPtail => ?_) ?_
    · obtain ⟨k, v, hk, hv⟩ := hPtail
      exact ⟨1 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩
    · have hu1 : SessBInv { t with owed := none } := sessBInv_touch ht' h0 htk0
      have hL' : ∀ e ∈ evList y ++ [.touch 0 qd.cell
          (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)],
          SessBEventForm e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_singleton] at h
          subst h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      have hmode' : SessTakeMode (evList y ++ [.touch 0 qd.cell
          (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)]) :=
        sess_takeMode_append hmode (fun e he => by
          simp only [List.mem_singleton] at he
          subst he
          exact ⟨fun msg heq => by cases heq, by intro hh; cases hh⟩)
      obtain ⟨tickJ, touchJ, tail', -, -, hY, ⟨tail0, rfl, k, v, hk, hv⟩, hcont⟩ :=
        sess_thread_append_jump_gen F hL' hu1 rfl hpc hmode' sess_take_provider
      exact ⟨tail', hcont, hY, ⟨2 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩⟩
  · -- Owing the jump's tick, standing at the take.
    refine sess_thread_done_prefix_tick F hL ht' h0 htkf (fun {tail} hPtail => ?_) ?_
    · obtain ⟨k, v, hk, hv⟩ := hPtail
      exact ⟨2 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩
    · have ht1 := sessBInv_tick ht' h0 htkf
      have hu1 : SessBInv { t with owed := none } := sessBInv_touch ht1 rfl rfl
      have hL' : ∀ e ∈ evList y ++ [.tick 0 (hw.dur qd.ins (cellFold qd.cell (evList y)) qd.view)
          qd.ins.readsArrival,
          .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)],
          SessBEventForm e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      have hmode' : SessTakeMode (evList y ++ [.tick 0 (hw.dur qd.ins
          (cellFold qd.cell (evList y)) qd.view) qd.ins.readsArrival,
          .touch 0 qd.cell (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)]) :=
        sess_takeMode_append hmode (fun e he => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨fun msg heq => by cases heq, by intro hh; cases hh⟩
          · exact ⟨fun msg heq => by cases heq, by intro hh; cases hh⟩)
      obtain ⟨tail, hcont, hY, k, v, hk, hv⟩ :=
        sess_take_provider F hL' hmode' hu1 rfl hpc
      exact ⟨tail, hcont, hY, ⟨k, v, hk, hv⟩⟩
  · -- Owing the jump's touch, standing at the take.
    refine sess_thread_done_prefix_touch F hL ht' h0 htk0 (fun {tail} hPtail => ?_) ?_
    · obtain ⟨k, v, hk, hv⟩ := hPtail
      exact ⟨1 + k, v, by
        rw [List.getElem?_append_right (by exact Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hk, hv⟩
    · have hu1 : SessBInv { t with owed := none } := sessBInv_touch ht' h0 htk0
      have hL' : ∀ e ∈ evList y ++ [.touch 0 qd.cell
          (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)],
          SessBEventForm e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_singleton] at h
          subst h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      have hmode' : SessTakeMode (evList y ++ [.touch 0 qd.cell
          (hw.touch (cellFold qd.cell (evList y)) qd.ins qd.touch)]) :=
        sess_takeMode_append hmode (fun e he => by
          simp only [List.mem_singleton] at he
          subst he
          exact ⟨fun msg heq => by cases heq, by intro hh; cases hh⟩)
      obtain ⟨tail, hcont, hY, k, v, hk, hv⟩ :=
        sess_take_provider F hL' hmode' hu1 rfl hpc
      exact ⟨tail, hcont, hY, ⟨k, v, hk, hv⟩⟩

end Gabbro.Core.Goal.M1.Session
