module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.DoneMainEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The done case of the thread transfer for `p_ends` over B (assignment K3-W8,
  continuation r4): from the control a finished thread of context `0` in an
  execution of `p_ends` has reached, one instruction step extends it in the
  execution built by appending to the event list — the ask, the end or the loop
  send (all advancing), or the tick and touch of the next instruction (a touch
  appendage, used only when the ask already stands in the execution). Case
  analysis on the control invariant of `RunsBEnds.lean`.
-/

/-- Appending the next events to a finished thread of `p_ends`. -/
theorem thread_done_append_ends {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) {y : Execution} (hyE : M.execsB p_ends h y)
    {t : TCtl} (ht : endsInvX y t)
    (hAsk : (∃ j, y.event j = some (.ask 0 0)) ∨ (t.pc = pEndsD.length ∧ t.owed = none)) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧ (∀ e ∈ tail, endsTailForm e) ∧
      ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨ (∃ k : Nat, tail[k]? = some (Ev.endCtx 0)) ∨
        (∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∨
        ∃ k : Nat, ∃ m, tail[k]? = some (Ev.send 0 m 0 false none)) ∧
      ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) → ∃ j, y.event j = some (.ask 0 0)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom p_ends) none) (M.code p_ends) h 0
        tu (idxList (evList y).length tail) := by
  have hL : ∀ e ∈ evList y, endsBEventForm e := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_evList hyE.1.1 he
    exact (pEnds_b_class hE hrows hyE).1 i e hi
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, hlink, hph⟩ := ht
  have happ : ∀ {p : Pending}, t.owed = some p →
      ∃ (tu : TCtl) (tail : List Ev),
        CtrlRel t tu ∧ (∀ e ∈ tail, endsTailForm e) ∧
        ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨ (∃ k : Nat, tail[k]? = some (Ev.endCtx 0)) ∨
          (∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∨
          ∃ k : Nat, ∃ m, tail[k]? = some (Ev.send 0 m 0 false none)) ∧
        ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) → ∃ j, y.event j = some (.ask 0 0)) ∧
        (∀ e ∈ tail, e ≠ .crash) ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom p_ends) none) (M.code p_ends) h 0
          tu (idxList (evList y).length tail) := by
    intro p ho
    have hAsk' : ∃ j, y.event j = some (.ask 0 0) := by
      rcases hAsk with ha | ⟨-, ho2⟩
      · exact ha
      · simp only [ho2, reduceCtorEq] at ho
    cases htk : p.ticked with
    | false =>
      obtain ⟨tu, tickEv, touchEv, hrel', hth, -, hTouchEq, hf1, hf2⟩ :=
        thread_append_tick_touch_ends (M := M) hL ho htk (hw := h)
      refine ⟨tu, [tickEv, touchEv], hrel', ?_, Or.inr (Or.inr (Or.inl ⟨1, p.cell,
        h.touch (cellFold p.cell (evList y)) p.ins p.touch, by simp only [hTouchEq, List.getElem?_cons_succ,
        List.getElem?_cons_zero]⟩)),
        fun _ => hAsk', ?_, hth⟩
      · intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hf1
        · exact hf2
      · intro e he hcr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [hcr] at hf1
          rcases hf1 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
        · rw [hcr] at hf2
          rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
    | true =>
      obtain ⟨touchEv, hth, hTouchEq, hf⟩ :=
        thread_append_touch_ends (M := M) hL ho htk (hw := h)
      refine ⟨t, [touchEv], Or.inl rfl, ?_, Or.inr (Or.inr (Or.inl ⟨0, p.cell,
        h.touch (cellFold p.cell (evList y)) p.ins p.touch, by simp only [hTouchEq, List.getElem?_cons_succ,
        List.getElem?_cons_zero]⟩)),
        fun _ => hAsk', ?_, hth⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact hf
      · intro e he hcr
        simp only [List.mem_singleton] at he
        subst he
        rw [hcr] at hf
        rcases hf with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
  have hreg0 : (t.atJoin (M.code p_ends).joinAt).reg 0 = 0 :=
    hregout 0 (by decide)
  have hAskOfPc : ∀ {n : Nat}, t.pc = n → n ≠ 6 → ∃ j, y.event j = some (.ask 0 0) := by
    intro n hpc hn
    rcases hAsk with ha | ⟨hpc2, -⟩
    · exact ha
    · exfalso
      omega
  rcases hph with (⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hregpay, hmsg1, hbad⟩ |
    ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1⟩ | ⟨ho, hpc, hreg, hmsg1⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩)
  · -- Idle at the ask, pc = pEndsD.length.
    have hth := thread_append_ask_ends (M := M) hL ho (by rw [hpc]; exact pEnds_instr_ask hE)
      hreg0 (hw := h)
    refine ⟨t, [.ask 0 0], Or.inl rfl, ?_, Or.inl ⟨0, rfl⟩, ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inl rfl
    · rintro ⟨k, cell, w, hk⟩
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hk
      | succ k =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hk
    · intro e he hcr
      simp only [List.mem_singleton] at he
      subst he
      cases hcr
  · exact happ ho
  · -- Idle at the take, pc = pEndsD.length + 1.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_take_ends (M := M) hL ho (by rw [hpc]; exact pEnds_instr_take3 hE)
        (hregout 0 (by decide)) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [.recv 0 ⟨0, 0, 0⟩, tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr (Or.inl ⟨2, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ,
        List.getElem?_cons_zero]⟩)), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, 0, 0⟩, rfl, rfl,
          Nat.pow_pos (show (0 : Nat) < 2 by omega)⟩)))
      · exact hf1
      · exact hf2
    · intro e he hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · cases hcr
      · rw [hcr] at hf1
        rcases hf1 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the payload read, pc = pEndsD.length + 2.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_silent_ends (M := M) hL ho (by rw [hpc]; exact pEnds_instr_payload hE)
        (fun z n => Silent.msgPayload 2 1) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr (Or.inl ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ,
        List.getElem?_cons_zero]⟩)), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hf1
      · exact hf2
    · intro e he hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [hcr] at hf1
        rcases hf1 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the branch, pc = pEndsD.length + 3: the payload register decides.
    by_cases h2 : t.reg 2 = 0
    · obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
        thread_append_silent_ends (M := M) hL ho (by rw [hpc]; exact pEnds_instr_branch hE)
          (fun z n => Silent.branchNext 2 11 h2) (hw := h)
      obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
        rw [hTouchEq]
        exact ⟨_, _, rfl⟩
      refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
        Or.inr (Or.inr (Or.inl ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ,
          List.getElem?_cons_zero]⟩)), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
      · intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hf1
        · exact hf2
      · intro e he hcr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [hcr] at hf1
          rcases hf1 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
        · rw [hcr] at hf2
          rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
    · obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
        thread_append_silent_ends (M := M) hL ho (by rw [hpc]; exact pEnds_instr_branch hE)
          (fun z n => Silent.branchTaken 2 11 h2) (hw := h)
      obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
        rw [hTouchEq]
        exact ⟨_, _, rfl⟩
      refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
        Or.inr (Or.inr (Or.inl ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ,
          List.getElem?_cons_zero]⟩)), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
      · intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hf1
        · exact hf2
      · intro e he hcr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [hcr] at hf1
          rcases hf1 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
        · rw [hcr] at hf2
          rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the loop take, pc = pEndsD.length + 5.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_take_ends (M := M) hL ho (by rw [hpc]; exact pEnds_instr_take7 hE)
        (hregout 0 (by decide)) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [.recv 0 ⟨0, 0, 0⟩, tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr (Or.inl ⟨2, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ,
        List.getElem?_cons_zero]⟩)), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, 0, 0⟩, rfl, rfl,
          Nat.pow_pos (show (0 : Nat) < 2 by omega)⟩)))
      · exact hf1
      · exact hf2
    · intro e he hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · cases hcr
      · rw [hcr] at hf1
        rcases hf1 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the stop, pc = pEndsD.length + 4.
    have hth := thread_append_stop_ends (M := M) hL ho (by rw [hpc]; exact pEnds_instr_stop hE)
      (hw := h)
    refine ⟨t, [.endCtx 0], Or.inl rfl, ?_, Or.inr (Or.inl ⟨0, rfl⟩), ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      exact rfl
    · rintro ⟨k, cell, w, hk⟩
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hk
      | succ k =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hk
    · intro e he hcr
      simp only [List.mem_singleton] at he
      subst he
      cases hcr
  · exact happ ho
  · -- Idle at the send, pc = pEndsD.length + 6.
    obtain ⟨sendEv, hth, ⟨m, hSendEq, hqid, hpay⟩, hf⟩ :=
      thread_append_send_ends (M := M) hL ho (by rw [hpc]; exact pEnds_instr_send hE)
        hreg0 (hw := h)
    refine ⟨t, [sendEv], Or.inl rfl, ?_,
      Or.inr (Or.inr (Or.inr ⟨0, m, by simp only [hSendEq, List.getElem?_cons_zero]⟩)),
      ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact hf
    · rintro ⟨k, cell, w, hk⟩
      cases k with
      | zero =>
        rw [hSendEq] at hk
        simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hk
      | succ k =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hk
    · intro e he hcr
      simp only [List.mem_singleton] at he
      subst he
      rw [hcr] at hf
      rcases hf with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m', hcase, -, -⟩ |
        ⟨m', hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the jump, pc = pEndsD.length + 7.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_silent_ends (M := M) hL ho (by rw [hpc]; exact pEnds_instr_jump hE)
        (fun z n => Silent.jump (pEndsD.length + 5)) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr (Or.inl ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ,
        List.getElem?_cons_zero]⟩)), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hf1
      · exact hf2
    · intro e he hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [hcr] at hf1
        rcases hf1 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho

end Gabbro.Core.Goal.M1.ProbB
