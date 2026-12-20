module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBTerm.DoneMainTermB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The done case of the thread transfer for `p_term` over B (assignment K3-W8,
  continuation): from the control a finished thread of context `0` in an execution of
  `p_term` has reached, one instruction step extends it in the execution built by
  appending to the event list — the ask or the end (both advancing), or the tick and
  touch of the next instruction (a touch appendage, used only when the ask already
  stands in the execution). Case analysis on the control invariant of `RunsBTerm.lean`.
-/

/-- Appending the next events to a finished thread of `p_term`. -/
theorem thread_done_append_term {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_term h) {y : Execution} (hyE : M.execsB p_term h y)
    {t : TCtl} (ht : termInv t)
    (hAsk : (∃ j, y.event j = some (.ask 0 0)) ∨ (t.pc = pTermD.length ∧ t.owed = none)) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧ (∀ e ∈ tail, termTailForm e) ∧
      ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨ (∃ k : Nat, tail[k]? = some (Ev.endCtx 0)) ∨
        ∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∧
      ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) → ∃ j, y.event j = some (.ask 0 0)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom p_term) none) (M.code p_term) h 0
        tu (idxList (evList y).length tail) := by
  have hL : ∀ e ∈ evList y, termBEventForm e := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_evList hyE.1.1 he
    exact (pTerm_b_class hE hrows hyE).1 i e hi
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, hreg4, hph⟩ := ht
  have happ : ∀ {p : Pending}, t.owed = some p →
      ∃ (tu : TCtl) (tail : List Ev),
        CtrlRel t tu ∧ (∀ e ∈ tail, termTailForm e) ∧
        ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨ (∃ k : Nat, tail[k]? = some (Ev.endCtx 0)) ∨
          ∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∧
        ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) → ∃ j, y.event j = some (.ask 0 0)) ∧
        (∀ e ∈ tail, e ≠ .crash) ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom p_term) none) (M.code p_term) h 0
          tu (idxList (evList y).length tail) := by
    intro p ho
    have hAsk' : ∃ j, y.event j = some (.ask 0 0) := by
      rcases hAsk with ha | ⟨-, ho3⟩
      · exact ha
      · simp only [ho3, reduceCtorEq] at ho
    cases htk : p.ticked with
    | false =>
      obtain ⟨tu, tickEv, touchEv, hrel', hth, -, hTouchEq, hf1, hf2⟩ :=
        thread_append_tick_touch_term (M := M) hL ho htk (hw := h)
      refine ⟨tu, [tickEv, touchEv], hrel', ?_, Or.inr (Or.inr ⟨1, p.cell, h.touch (cellFold p.cell (evList y)) p.ins p.touch, by simp only [hTouchEq, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩),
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
            hcase <;> simp only [reduceCtorEq] at hcase
        · rw [hcr] at hf2
          rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            hcase <;> simp only [reduceCtorEq] at hcase
    | true =>
      obtain ⟨touchEv, hth, hTouchEq, hf⟩ :=
        thread_append_touch_term (M := M) hL ho htk (hw := h)
      refine ⟨t, [touchEv], Or.inl rfl, ?_, Or.inr (Or.inr ⟨0, p.cell, h.touch (cellFold p.cell (evList y)) p.ins p.touch, by simp only [hTouchEq, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩),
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
          hcase <;> simp only [reduceCtorEq] at hcase
  have hreg0 : (t.atJoin (M.code p_term).joinAt).reg 0 = 0 :=
    hregout 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAskOfPc : ∀ {n : Nat}, t.pc = n → n ≠ 7 → ∃ j, y.event j = some (.ask 0 0) := by
    intro n hpc hn
    rcases hAsk with ha | ⟨hpc3, -⟩
    · exact ha
    · exfalso
      omega
  rcases hph with (⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hr3, hr4, hr2, hr5, hr6, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr2, hr5, hr6, hmsg1⟩ |
    ⟨p, ho, -, hpc, hr3, hr4, hr5, hr2, hr6, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ | ⟨p, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ | ⟨p, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ | ⟨p, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ | ⟨p, ho, -, hpc, hr2, hr3, hr4, hr5, hmsg1⟩ |
    ⟨ho, hpc, hr2, hr3, hr4, hr5, hmsg1⟩ |
    ⟨p, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨p, ho, -, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨p, ho, -, hpc, hr6, hr3, hr6eq, hr4, hr5, hr2, hmsg1⟩ |
    ⟨p, ho, -, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩)
  · -- Idle at the ask, pc = 3.
    have hth := thread_append_ask_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_ask hE)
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
  · -- Idle at the first constant, pc = 4.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_silent_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_const4 hE)
        (fun z n => Silent.const 3 0) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
          hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the second constant, pc = 5.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_silent_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_const5 hE)
        (fun z n => Silent.const 4 10) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
          hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the third constant, pc = 6.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_silent_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_const6 hE)
        (fun z n => Silent.const 5 1) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
          hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the take, pc = pTermD.length.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_take_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_take hE)
        (hregout 0 (by decide) (by decide) (by decide) (by decide) (by decide)) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [.recv 0 ⟨0, 0, 0⟩, tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr ⟨2, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
          hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the payload read, pc = pTermD.length + 1.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_silent_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_payload hE)
        (fun z n => Silent.msgPayload 2 1) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
          hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the loop branch, pc = pTermD.length + 6: the payload register decides.
    by_cases h2 : t.reg 2 = 0
    · obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
        thread_append_silent_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_branch9 hE)
          (fun z n => Silent.branchNext 2 17 h2) (hw := h)
      obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
        rw [hTouchEq]
        exact ⟨_, _, rfl⟩
      refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
        Or.inr (Or.inr ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
            hcase <;> simp only [reduceCtorEq] at hcase
        · rw [hcr] at hf2
          rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            hcase <;> simp only [reduceCtorEq] at hcase
    · obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
        thread_append_silent_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_branch9 hE)
          (fun z n => Silent.branchTaken 2 17 h2) (hw := h)
      obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
        rw [hTouchEq]
        exact ⟨_, _, rfl⟩
      refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
        Or.inr (Or.inr ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
            hcase <;> simp only [reduceCtorEq] at hcase
        · rw [hcr] at hf2
          rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the counter increment, pc = pTermD.length + 3.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_silent_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_add hE)
        (fun z n => Silent.arith .add 3 3 5) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
          hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the stop reached by the payload branch, pc = pTermD.length + 6.
    have hth := thread_append_stop_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_stop hE)
      (hw := h)
    refine ⟨t, [.endCtx 0], Or.inl rfl, ?_, Or.inr (Or.inl ⟨0, rfl⟩), ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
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
  · -- Idle at the round subtraction, pc = pTermD.length + 4.
    obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
      thread_append_silent_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_sub hE)
        (fun z n => Silent.arith .sub 6 4 3) (hw := h)
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [hTouchEq]
      exact ⟨_, _, rfl⟩
    refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
      Or.inr (Or.inr ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
          hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
          hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · -- Idle at the loop branch, pc = pTermD.length + 9: the round remainder decides.
    by_cases h6 : t.reg 6 = 0
    · obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
        thread_append_silent_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_branch12 hE)
          (fun z n => Silent.branchNext 6 11 h6) (hw := h)
      obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
        rw [hTouchEq]
        exact ⟨_, _, rfl⟩
      refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
        Or.inr (Or.inr ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
            hcase <;> simp only [reduceCtorEq] at hcase
        · rw [hcr] at hf2
          rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            hcase <;> simp only [reduceCtorEq] at hcase
    · obtain ⟨tickEv, touchEv, hth, -, hTouchEq, hf1, hf2⟩ :=
        thread_append_silent_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_branch12 hE)
          (fun z n => Silent.branchTaken 6 11 h6) (hw := h)
      obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
        rw [hTouchEq]
        exact ⟨_, _, rfl⟩
      refine ⟨t, [tickEv, touchEv], Or.inl rfl, ?_,
        Or.inr (Or.inr ⟨1, cell, w, by simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]⟩), fun _ => hAskOfPc hpc (by omega), ?_, hth⟩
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
            hcase <;> simp only [reduceCtorEq] at hcase
        · rw [hcr] at hf2
          rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
            hcase <;> simp only [reduceCtorEq] at hcase
  · exact happ ho
  · exact happ ho
  · -- Idle at the stop after the last round, pc = pTermD.length + 6.
    have hth := thread_append_stop_term (M := M) hL ho (by rw [hpc]; exact pTerm_instr_stop hE)
      (hw := h)
    refine ⟨t, [.endCtx 0], Or.inl rfl, ?_, Or.inr (Or.inl ⟨0, rfl⟩), ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro ⟨k, cell, w, hk⟩
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hk
      | succ k =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hk
    · intro e he hcr
      simp only [List.mem_singleton] at he
      subst he
      cases hcr

end Gabbro.Core.Goal.M1.ProbB
