module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.DoneEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Appending one instruction step to a finished thread of `p_ends` over B
  (assignment K3-W8, continuation r4), and the done case of the thread transfer:
  from the control a thread of context `0` has reached, either the ask, the end,
  the loop send, or the tick and touch (with an answer before the take) of its next
  instruction extend it in the execution built by appending to its event list. A
  touch appendage is used only when the ask already stands in the execution, or
  the control is the initial one, which the ask appendage covers.
-/

/-- The instruction at address `6 + k` of `p_ends` is the elaboration of its `k`-th
    body line. -/
theorem pEnds_instr_at {M : CodeModel} (hE : M.elaborate = elaborateText) {k : Nat} {s : Stmt}
    {ins : Instr} (hs : pEndsS[k]? = some s)
    (hins : elaborateStmt (namedRegs p_ends) s = some ins) :
    (M.code p_ends).instr (6 + k) = some ins := by
  have h := pEnds_code k s hs
  have hlen : pEndsD.length = 6 := rfl
  rw [hlen, hins] at h
  rw [pEnds_code_eq hE]
  exact h

/-- The ask at address `6` of `p_ends`. -/
theorem pEnds_instr_ask {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_ends).instr (pEndsD.length) = some (.ask 0) :=
  pEnds_instr_at (k := 0) (s := .ask (.num 0)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The take at address `7` of `p_ends`. -/
theorem pEnds_instr_take3 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_ends).instr (pEndsD.length + 1) = some (.take 1 0) :=
  pEnds_instr_at (k := 1) (s := .take (.num 1) (.num 0)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The payload read at address `8` of `p_ends`. -/
theorem pEnds_instr_payload {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_ends).instr (pEndsD.length + 2) = some (.msgPayload 2 1) :=
  pEnds_instr_at (k := 2) (s := .msgPayload (.num 2) (.num 1)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The branch at address `9` of `p_ends`. -/
theorem pEnds_instr_branch {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_ends).instr (pEndsD.length + 3) = some (.branch 2 (pEndsD.length + 5)) :=
  pEnds_instr_at (k := 3) (s := .branch (.num 2) (pEndsD.length + 5)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The stop at address `10` of `p_ends`. -/
theorem pEnds_instr_stop {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_ends).instr (pEndsD.length + 4) = some .stop :=
  pEnds_instr_at (k := 4) (s := .stop) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The loop take at address `11` of `p_ends`. -/
theorem pEnds_instr_take7 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_ends).instr (pEndsD.length + 5) = some (.take 1 0) :=
  pEnds_instr_at (k := 5) (s := .take (.num 1) (.num 0)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- The loop send at address `12` of `p_ends`. -/
theorem pEnds_instr_send {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_ends).instr (pEndsD.length + 6) = some (.send 0 0 0 0 false none) :=
  pEnds_instr_at (k := 6) (s := .send (.num 0) (.num 0) 0 0 false none) hE rfl
    (by simp only [elaborateStmt, elaborateOperand, Option.map_none])

/-- The loop jump at address `13` of `p_ends`. -/
theorem pEnds_instr_jump {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_ends).instr (pEndsD.length + 7) = some (.jump (pEndsD.length + 5)) :=
  pEnds_instr_at (k := 7) (s := .jump (pEndsD.length + 5)) hE rfl (by simp only [elaborateStmt, elaborateOperand])

/-- From a control standing at the take owing nothing, an answer to question `0` with
    payload `0`, then the take's tick and touch extend the thread. -/
theorem thread_append_take_ends {M : CodeModel} {L : List Ev}
    (hL : ∀ e ∈ L, endsBEventForm e) {t : TCtl}
    (hown : t.owed = none) (hinstr : (M.code p_ends).instr t.pc = some (.take 1 0))
    (hreg0 : t.reg 0 = 0) {hw : Hw} :
    ∃ tickEv touchEv,
      Thread (Execution.ofList (L ++ [.recv 0 ⟨0, 0, 0⟩, tickEv, touchEv]) (M.initDom p_ends)
          none) (M.code p_ends) hw 0 t
        (idxList L.length [.recv 0 ⟨0, 0, 0⟩, tickEv, touchEv]) ∧
        tickEv = .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival ∧
        touchEv = .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
            (t.touchOf {t.atJoin (M.code p_ends).joinAt with
              msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
                else (t.atJoin (M.code p_ends).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                  ((t.atJoin (M.code p_ends).joinAt).ctlLab)
                else (t.atJoin (M.code p_ends).joinAt).msgLab r,
              pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0))) ∧
        endsTailForm tickEv ∧ endsTailForm touchEv := by
  refine ⟨.tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
      (Instr.take 1 0).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
      (t.touchOf {t.atJoin (M.code p_ends).joinAt with
        msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
          else (t.atJoin (M.code p_ends).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
            ((t.atJoin (M.code p_ends).joinAt).ctlLab)
          else (t.atJoin (M.code p_ends).joinAt).msgLab r,
        pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0))), ?_, rfl, rfl,
    Or.inr (Or.inl ⟨_, _, rfl⟩), Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))⟩
  have hforms : ∀ e ∈ [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_ends).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_ends).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_ends).joinAt).ctlLab)
              else (t.atJoin (M.code p_ends).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))], endsTailForm e := by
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
          (t.touchOf {t.atJoin (M.code p_ends).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_ends).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_ends).joinAt).ctlLab)
              else (t.atJoin (M.code p_ends).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])[L.length]? =
      some (.recv 0 ⟨0, 0, 0⟩) := by
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
  have hEvT : (L ++ [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_ends).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_ends).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_ends).joinAt).ctlLab)
              else (t.atJoin (M.code p_ends).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])[L.length + 1]? =
      some (.tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
        (Instr.take 1 0).readsArrival) := by
    simp only [List.getElem?_append_right (by omega : L.length ≤ L.length + 1),
      Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hWFz := ofList_wellFormed_any (evs := L ++ [.recv 0 (⟨0, 0, 0⟩ : Message),
      .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
        (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
      (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
        (t.touchOf {t.atJoin (M.code p_ends).joinAt with
          msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
            else (t.atJoin (M.code p_ends).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
              ((t.atJoin (M.code p_ends).joinAt).ctlLab)
            else (t.atJoin (M.code p_ends).joinAt).msgLab r,
          pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])
      (dom := M.initDom p_ends) (dur := none)
  have huarchT : (Execution.ofList (L ++ [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_ends).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_ends).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_ends).joinAt).ctlLab)
              else (t.atJoin (M.code p_ends).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])
      (M.initDom p_ends) none).uarchAt (L.length + 1) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_ends (L := L)
      (tail := [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_ends).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_ends).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_ends).joinAt).ctlLab)
              else (t.atJoin (M.code p_ends).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])
      (dom0 := M.initDom p_ends) (dur := none) 1 (hw.timingCell 0)
    rw [h1]
    have htake : ([.recv 0 (⟨0, 0, 0⟩ : Message),
          .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
            (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
            (t.touchOf {t.atJoin (M.code p_ends).joinAt with
              msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
                else (t.atJoin (M.code p_ends).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                  ((t.atJoin (M.code p_ends).joinAt).ctlLab)
                else (t.atJoin (M.code p_ends).joinAt).msgLab r,
              pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))] : List Ev).take 1 =
        [.recv 0 (⟨0, 0, 0⟩ : Message)] := rfl
    rw [htake]
    exact cellFold_append_single_none rfl
  have huarchTo : (Execution.ofList (L ++ [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_ends).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_ends).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_ends).joinAt).ctlLab)
              else (t.atJoin (M.code p_ends).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])
      (M.initDom p_ends) none).uarchAt (L.length + 2) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_ends (L := L)
      (tail := [.recv 0 (⟨0, 0, 0⟩ : Message),
        .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
          (t.touchOf {t.atJoin (M.code p_ends).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_ends).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_ends).joinAt).ctlLab)
              else (t.atJoin (M.code p_ends).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])
      (dom0 := M.initDom p_ends) (dur := none) 2 (hw.timingCell 0)
    rw [h1]
    have htake : ([.recv 0 (⟨0, 0, 0⟩ : Message),
          .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
            (Instr.take 1 0).readsArrival, .touch 0 (hw.timingCell 0)
          (hw.touch (cellFold (hw.timingCell 0) L) (.take 1 0)
            (t.touchOf {t.atJoin (M.code p_ends).joinAt with
              msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
                else (t.atJoin (M.code p_ends).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                  ((t.atJoin (M.code p_ends).joinAt).ctlLab)
                else (t.atJoin (M.code p_ends).joinAt).msgLab r,
              pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))] : List Ev).take 2 =
        [.recv 0 (⟨0, 0, 0⟩ : Message),
          .tick 0 (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
            (Instr.take 1 0).readsArrival] := rfl
    rw [htake]
    exact cellFold_append_none (fun e he => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl)
  refine Thread.answer ?_
  refine Thread.silent (t' := {t.atJoin (M.code p_ends).joinAt with
      msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
        else (t.atJoin (M.code p_ends).joinAt).msg r,
      msgLab := fun r => if r = 1 then
        joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
          ((t.atJoin (M.code p_ends).joinAt).ctlLab)
        else (t.atJoin (M.code p_ends).joinAt).msgLab r,
      pc := (t.atJoin (M.code p_ends).joinAt).pc + 1}) 0 (cellFold (hw.timingCell 0) L) hown
    hinstr ?_ (ends_append_domainAt_zero (M := M) hL hforms _) ?_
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
            (t.touchOf {t.atJoin (M.code p_ends).joinAt with
              msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
                else (t.atJoin (M.code p_ends).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                  ((t.atJoin (M.code p_ends).joinAt).ctlLab)
                else (t.atJoin (M.code p_ends).joinAt).msgLab r,
              pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])
        (M.initDom p_ends) none) (code := M.code p_ends) (hw := hw) (c := 0)
      (i := L.length + 2)
      (t := {{t.atJoin (M.code p_ends).joinAt with
        msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
          else (t.atJoin (M.code p_ends).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
            ((t.atJoin (M.code p_ends).joinAt).ctlLab)
          else (t.atJoin (M.code p_ends).joinAt).msgLab r,
        pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} with
        owed := some ⟨(.take 1 0), t.view (.take 1 0),
          t.touchOf {t.atJoin (M.code p_ends).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_ends).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_ends).joinAt).ctlLab)
              else (t.atJoin (M.code p_ends).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩})
      (p := ⟨(.take 1 0), t.view (.take 1 0),
        t.touchOf {t.atJoin (M.code p_ends).joinAt with
          msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
            else (t.atJoin (M.code p_ends).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
              ((t.atJoin (M.code p_ends).joinAt).ctlLab)
            else (t.atJoin (M.code p_ends).joinAt).msgLab r,
          pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩) rfl rfl (Thread.done _)
    rw [huarchTo] at hderTouch
    exact Thread.tick
      (t := {{t.atJoin (M.code p_ends).joinAt with
        msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
          else (t.atJoin (M.code p_ends).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
            ((t.atJoin (M.code p_ends).joinAt).ctlLab)
          else (t.atJoin (M.code p_ends).joinAt).msgLab r,
        pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} with
        owed := some ⟨(.take 1 0), t.view (.take 1 0),
          t.touchOf {t.atJoin (M.code p_ends).joinAt with
            msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
              else (t.atJoin (M.code p_ends).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
                ((t.atJoin (M.code p_ends).joinAt).ctlLab)
              else (t.atJoin (M.code p_ends).joinAt).msgLab r,
            pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩})
      (p := ⟨(.take 1 0), t.view (.take 1 0),
        t.touchOf {t.atJoin (M.code p_ends).joinAt with
          msg := fun r => if r = 1 then some (L.length, (⟨0, 0, 0⟩ : Message))
            else (t.atJoin (M.code p_ends).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
              ((t.atJoin (M.code p_ends).joinAt).ctlLab)
            else (t.atJoin (M.code p_ends).joinAt).msgLab r,
          pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarchT hderTouch

end Gabbro.Core.Goal.M1.ProbB
