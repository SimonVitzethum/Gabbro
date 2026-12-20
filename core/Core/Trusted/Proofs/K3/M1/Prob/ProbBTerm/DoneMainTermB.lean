module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBTerm.DoneTermB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Appending one instruction step to a finished thread of `p_term` over B (assignment K3-W8,
  continuation), and the done case of the thread transfer: from the control a thread of
  context `0` has reached, either the ask, the end, or the tick and touch (with an answer
  before the take) of its next instruction extend it in the execution built by appending to
  its event list. A touch appendage is used only when the ask already stands in the
  execution, or the control is the initial one, which the ask appendage covers.
-/

/-- The instruction at address `7 + k` of `p_term` is the elaboration of its `k`-th body
    line. -/
theorem pTerm_instr_at {M : CodeModel} (hE : M.elaborate = elaborateText) {k : Nat} {s : Stmt}
    {ins : Instr} (hs : pTermS[k]? = some s)
    (hins : elaborateStmt (namedRegs p_term) s = some ins) :
    (M.code p_term).instr (7 + k) = some ins := by
  have h := pTerm_code k s hs
  have hlen : pTermD.length = 7 := rfl
  rw [hlen, hins] at h
  rw [pTerm_code_eq hE]
  exact h

/-- The ask at address `3` of `p_term`. -/
theorem pTerm_instr_ask {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length) = some (.ask 0) :=
  pTerm_instr_at (k := 0) (s := .ask (.num 0)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The first constant at address `4` of `p_term`. -/
theorem pTerm_instr_const4 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length + 1) = some (.const 3 0) :=
  pTerm_instr_at (k := 1) (s := .const (.num 3) 0) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The second constant at address `5` of `p_term`. -/
theorem pTerm_instr_const5 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length + 2) = some (.const 4 10) :=
  pTerm_instr_at (k := 2) (s := .const (.num 4) 10) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The third constant at address `6` of `p_term`. -/
theorem pTerm_instr_const6 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length + 3) = some (.const 5 1) :=
  pTerm_instr_at (k := 3) (s := .const (.num 5) 1) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The take at address `7` of `p_term`. -/
theorem pTerm_instr_take {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length + 4) = some (.take 1 0) :=
  pTerm_instr_at (k := 4) (s := .take (.num 1) (.num 0)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The payload read at address `8` of `p_term`. -/
theorem pTerm_instr_payload {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length + 5) = some (.msgPayload 2 1) :=
  pTerm_instr_at (k := 5) (s := .msgPayload (.num 2) (.num 1)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The loop branch at address `9` of `p_term`. -/
theorem pTerm_instr_branch9 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length + 6) = some (.branch 2 (pTermD.length + 10)) :=
  pTerm_instr_at (k := 6) (s := .branch (.num 2) (pTermD.length + 10)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The counter increment at address `10` of `p_term`. -/
theorem pTerm_instr_add {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length + 7) = some (.arith .add 3 3 5) :=
  pTerm_instr_at (k := 7) (s := .arith .add (.num 3) (.num 3) (.num 5)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The round subtraction at address `11` of `p_term`. -/
theorem pTerm_instr_sub {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length + 8) = some (.arith .sub 6 4 3) :=
  pTerm_instr_at (k := 8) (s := .arith .sub (.num 6) (.num 4) (.num 3)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The loop branch at address `12` of `p_term`. -/
theorem pTerm_instr_branch12 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length + 9) = some (.branch 6 (pTermD.length + 4)) :=
  pTerm_instr_at (k := 9) (s := .branch (.num 6) (pTermD.length + 4)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The stop at address `13` of `p_term`. -/
theorem pTerm_instr_stop {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_term).instr (pTermD.length + 10) = some .stop :=
  pTerm_instr_at (k := 10) (s := .stop) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- From a control standing at the take owing nothing, an answer to question `0` with
    payload `0`, then the take's tick and touch extend the thread. -/
theorem thread_append_take_term {M : CodeModel} {L : List Ev}
    (hL : ∀ e ∈ L, termBEventForm e) {t : TCtl}
    (hown : t.owed = none) (hinstr : (M.code p_term).instr t.pc = some (.take 1 0))
    (hreg0 : t.reg 0 = 0) {hw : Hw} :
    ∃ tickEv touchEv,
      Thread (Execution.ofList (L ++ [.recv 0 ⟨0, 0, 0⟩, tickEv, touchEv]) (M.initDom p_term)
          none) (M.code p_term) hw 0 t
        (idxList L.length [.recv 0 ⟨0, 0, 0⟩, tickEv, touchEv]) ∧
        tickEv = .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival ∧
        touchEv = .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
            (t.touchOf {t.atJoin (M.code p_term).joinAt with
              msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
                else (t.atJoin (M.code p_term).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                  ((t.atJoin (M.code p_term).joinAt).ctlLab)
                else (t.atJoin (M.code p_term).joinAt).msgLab r,
              pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0))) ∧
        termTailForm tickEv ∧ termTailForm touchEv := by
  refine ⟨.tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
      (Instr.take 1 0).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
      (t.touchOf {t.atJoin (M.code p_term).joinAt with
        msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
          else (t.atJoin (M.code p_term).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
            ((t.atJoin (M.code p_term).joinAt).ctlLab)
          else (t.atJoin (M.code p_term).joinAt).msgLab r,
        pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0))), ?_, rfl, rfl,
    Or.inr (Or.inl ⟨_, _, rfl⟩), Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))⟩
  have hforms : ∀ e ∈ [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_term).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_term).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_term).joinAt).ctlLab)
              else (t.atJoin (M.code p_term).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))], termTailForm e := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, 0, 0⟩, rfl, rfl, Nat.pow_pos (show (0 : Nat) < 2 by omega)⟩)))
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  have hEvL : (L ++ [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_term).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_term).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_term).joinAt).ctlLab)
              else (t.atJoin (M.code p_term).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))])[L.length]? =
      some (.recv 0 ⟨0, 0, 0⟩) := by
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
  have hEvT : (L ++ [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_term).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_term).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_term).joinAt).ctlLab)
              else (t.atJoin (M.code p_term).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))])[L.length + 1]? =
      some (.tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
        (Instr.take 1 0).readsArrival) := by
    simp only [List.getElem?_append_right (by omega : L.length ≤ L.length + 1),
      Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hWFz := ofList_wellFormed_any (evs := L ++ [.recv 0 (⟨0, 0, 0⟩ : Message),
      .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
        (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
      (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
        (t.touchOf {t.atJoin (M.code p_term).joinAt with
          msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
            else (t.atJoin (M.code p_term).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
              ((t.atJoin (M.code p_term).joinAt).ctlLab)
            else (t.atJoin (M.code p_term).joinAt).msgLab r,
          pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))])
      (dom := M.initDom p_term) (dur := none)
  have huarchT : (Execution.ofList (L ++ [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_term).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_term).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_term).joinAt).ctlLab)
              else (t.atJoin (M.code p_term).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))])
      (M.initDom p_term) none).uarchAt (L.length + 1) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (L := L)
      (tail := [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_term).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_term).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_term).joinAt).ctlLab)
              else (t.atJoin (M.code p_term).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))])
      (dom0 := M.initDom p_term) (dur := none) 1 (hw.timingCell 0)
    rw [h1]
    have htake : ([.recv 0 (⟨0, 0, 0⟩ : Message),
          .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
            (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
            (t.touchOf {t.atJoin (M.code p_term).joinAt with
              msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
                else (t.atJoin (M.code p_term).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                  ((t.atJoin (M.code p_term).joinAt).ctlLab)
                else (t.atJoin (M.code p_term).joinAt).msgLab r,
              pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))] : List Ev).take 1 =
        [.recv 0 (⟨0, 0, 0⟩ : Message)] := rfl
    rw [htake]
    exact cellFold_append_single_none rfl
  have huarchTo : (Execution.ofList (L ++ [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_term).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_term).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_term).joinAt).ctlLab)
              else (t.atJoin (M.code p_term).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))])
      (M.initDom p_term) none).uarchAt (L.length + 2) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (L := L)
      (tail := [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_term).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_term).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_term).joinAt).ctlLab)
              else (t.atJoin (M.code p_term).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))])
      (dom0 := M.initDom p_term) (dur := none) 2 (hw.timingCell 0)
    rw [h1]
    have htake : ([.recv 0 (⟨0, 0, 0⟩ : Message),
          .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
            (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
            (t.touchOf {t.atJoin (M.code p_term).joinAt with
              msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
                else (t.atJoin (M.code p_term).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                  ((t.atJoin (M.code p_term).joinAt).ctlLab)
                else (t.atJoin (M.code p_term).joinAt).msgLab r,
              pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))] : List Ev).take 2 =
        [.recv 0 (⟨0, 0, 0⟩ : Message),
          .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
            (Instr.take 1 0).readsArrival] := rfl
    rw [htake]
    exact cellFold_append_none (fun e he => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl)
  refine Thread.answer ?_
  refine Thread.silent (t' := {t.atJoin (M.code p_term).joinAt with
      msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
        else (t.atJoin (M.code p_term).joinAt).msg r,
      msgLab := fun r => if r = 1 then
        joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
          ((t.atJoin (M.code p_term).joinAt).ctlLab)
        else (t.atJoin (M.code p_term).joinAt).msgLab r,
      pc := (t.atJoin (M.code p_term).joinAt).pc + 1}) 0 (cellFold (hw.timingCell 0) L) hown
    hinstr ?_ (domainAt_append_term (M := M) hL hforms _) ?_
  · refine Silent.take 1 0 L.length ⟨0, 0, 0⟩ hEvL hreg0.symm ?_ ?_ ?_
    · refine Hb.po ⟨Nat.lt_succ_self _, .recv 0 ⟨0, 0, 0⟩,
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, hEvL, hEvT, rfl, rfl, rfl⟩
    · rintro ⟨k, -, h1, h2⟩
      have hlt1 := hWFz.hbForward _ _ h1
      have hlt2 := hWFz.hbForward _ _ h2
      simp only [idxList, nextIndex] at hlt2
      omega
    · intro j' msg' hj'ev _ hj'Hb _
      have hlt' : j' < L.length + 1 := by
        have h := hWFz.hbForward _ _ hj'Hb
        simpa only [idxList, nextIndex] using h
      by_cases hjj : j' = L.length
      · exact Or.inl hjj
      · have hjlt : j' < L.length := by omega
        refine Or.inr (Hb.po ⟨hjlt, .recv 0 msg', .recv 0 ⟨0, 0, 0⟩, hj'ev, hEvL, rfl, rfl,
          rfl⟩)
  · have hderTouch := Thread.touch
      (x := Execution.ofList (L ++ [.recv 0 (⟨0, 0, 0⟩ : Message),
          .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
            (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
            (t.touchOf {t.atJoin (M.code p_term).joinAt with
              msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
                else (t.atJoin (M.code p_term).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                  ((t.atJoin (M.code p_term).joinAt).ctlLab)
                else (t.atJoin (M.code p_term).joinAt).msgLab r,
              pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0)))])
        (M.initDom p_term) none) (code := M.code p_term) (hw := hw) (c := 0)
      (i := L.length + 2)
      (t := {{t.atJoin (M.code p_term).joinAt with
        msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
          else (t.atJoin (M.code p_term).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
            ((t.atJoin (M.code p_term).joinAt).ctlLab)
          else (t.atJoin (M.code p_term).joinAt).msgLab r,
        pc := (t.atJoin (M.code p_term).joinAt).pc + 1} with
        owed := some ⟨(.take 1 0), t.view (.take 1 0),
          t.touchOf {t.atJoin (M.code p_term).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_term).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_term).joinAt).ctlLab)
              else (t.atJoin (M.code p_term).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩})
      (p := ⟨(.take 1 0), t.view (.take 1 0),
        t.touchOf {t.atJoin (M.code p_term).joinAt with
          msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
            else (t.atJoin (M.code p_term).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
              ((t.atJoin (M.code p_term).joinAt).ctlLab)
            else (t.atJoin (M.code p_term).joinAt).msgLab r,
          pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩) rfl rfl (Thread.done _)
    rw [huarchTo] at hderTouch
    exact Thread.tick
      (t := {{t.atJoin (M.code p_term).joinAt with
        msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
          else (t.atJoin (M.code p_term).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
            ((t.atJoin (M.code p_term).joinAt).ctlLab)
          else (t.atJoin (M.code p_term).joinAt).msgLab r,
        pc := (t.atJoin (M.code p_term).joinAt).pc + 1} with
        owed := some ⟨(.take 1 0), t.view (.take 1 0),
          t.touchOf {t.atJoin (M.code p_term).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_term).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_term).joinAt).ctlLab)
              else (t.atJoin (M.code p_term).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩})
      (p := ⟨(.take 1 0), t.view (.take 1 0),
        t.touchOf {t.atJoin (M.code p_term).joinAt with
          msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
            else (t.atJoin (M.code p_term).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code p_term).joinAt).lab 0) 0)
              ((t.atJoin (M.code p_term).joinAt).ctlLab)
            else (t.atJoin (M.code p_term).joinAt).msgLab r,
          pc := (t.atJoin (M.code p_term).joinAt).pc + 1} (.take 1 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarchT hderTouch

end Gabbro.Core.Goal.M1.ProbB
