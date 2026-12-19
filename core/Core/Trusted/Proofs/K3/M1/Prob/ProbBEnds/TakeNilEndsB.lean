module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.TransientEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Appending the tick and touch of a take at the end of a thread of `p_ends` over B
  (assignment K3-W8, continuation r4): when the thread stops right after its silent
  take, the appended execution reads the newest answer below the appendage (or
  none, when the original execution has no answer for the take at all), and the
  take, its tick and its touch extend the thread in the appended execution. This
  is the one step of the thread transfer where the answer the take reads is not
  the original one.
-/

/-- A nonempty set of indices below a bound has a greatest element. -/
theorem exists_max_lt_ends {S : Nat → Prop} : ∀ {n : Nat}, (∃ j, j < n ∧ S j) →
    ∃ j0, j0 < n ∧ S j0 ∧ ∀ j', j' < n → S j' → j' ≤ j0 := by
  intro n
  induction n with
  | zero =>
    rintro ⟨j, hj, -⟩
    omega
  | succ n ih =>
    intro h
    by_cases hn : S n
    · exact ⟨n, Nat.lt_succ_self n, hn, fun j' hj' _ => by omega⟩
    · have hlt : ∃ j, j < n ∧ S j := by
        obtain ⟨j, hj, hS⟩ := h
        refine ⟨j, ?_, hS⟩
        by_cases hjn : j = n
        · subst hjn
          exact absurd hS hn
        · omega
      obtain ⟨j0, hj0, hS0, hmax⟩ := ih hlt
      exact ⟨j0, lt_trans hj0 (Nat.lt_succ_self n), hS0,
        fun j' hj' hS' => by
          by_cases hjn : j' = n
          · subst hjn
            exact absurd hS' hn
          · exact hmax j' (by omega) hS'⟩

/-- Appending the take's tick and touch at the end of a thread of `p_ends` standing
    at the take. -/
theorem thread_append_take_end_ends {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_ends h) {y : Execution} (hyE : M.execsB p_ends h y)
    (hcrashfree : ∀ i, y.event i ≠ some .crash) {t : TCtl}
    (hown : t.owed = none) (hinstr : (M.code p_ends).instr t.pc = some (.take 1 0))
    (hAskY : ∃ j, y.event j = some (.ask 0 0)) :
    ∃ tail : List Ev,
      Thread (Execution.ofList (evList y ++ tail) (M.initDom p_ends) none) (M.code p_ends) h
          0 t (idxList (evList y).length tail) ∧
        (∀ e ∈ tail, endsTailForm e) ∧
        ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨
          (∃ k : Nat shp, tail[k]? = some (Ev.endCtx 0 shp)) ∨
          (∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∨
          ∃ k : Nat, ∃ m, tail[k]? = some (Ev.send 0 m 0 false none)) ∧
        ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) →
          ∃ j, y.event j = some (.ask 0 0)) ∧
        (∀ e ∈ tail, e ≠ .crash) := by
  have hWF : y.WellFormed := hyE.1.1
  have hclsY : ∀ i e, y.event i = some e → endsBEventForm e :=
    (pEnds_b_class hE hrows hyE).1
  have hL : ∀ e ∈ evList y, endsBEventForm e := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_evList hWF he
    exact hclsY i e hi
  have hlen : (evList y).length = y.size := length_evList hWF
  have hdirect : ∀ {t'0 : TCtl} {tickEv touchEv : Ev},
      tickEv = .tick 0 (h.dur (.take 1 0) (cellFold (h.timingCell 0) (evList y))
        (t.view (.take 1 0))) (Instr.take 1 0).readsArrival →
      touchEv = .touch 0 (h.timingCell 0) (h.touch (cellFold (h.timingCell 0) (evList y))
        (.take 1 0) (t.touchOf t'0 (.take 1 0))) →
      Silent (Execution.ofList (evList y ++ [tickEv, touchEv]) (M.initDom p_ends) none)
        h.hash 0 (nextIndex (Execution.ofList (evList y ++ [tickEv, touchEv])
          (M.initDom p_ends) none) (idxList (evList y).length [tickEv, touchEv]))
        (t.atJoin (M.code p_ends).joinAt) (.take 1 0) t'0 →
      ∃ tail : List Ev,
        Thread (Execution.ofList (evList y ++ tail) (M.initDom p_ends) none) (M.code p_ends)
            h 0 t (idxList (evList y).length tail) ∧
          (∀ e ∈ tail, endsTailForm e) ∧
          ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨
            (∃ k : Nat shp, tail[k]? = some (Ev.endCtx 0 shp)) ∨
            (∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∨
            ∃ k : Nat, ∃ m, tail[k]? = some (Ev.send 0 m 0 false none)) ∧
          ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) →
            ∃ j, y.event j = some (.ask 0 0)) ∧
          (∀ e ∈ tail, e ≠ .crash) := by
    intro t'0 tickEv touchEv htick htouch hsilZ
    have hforms : ∀ e ∈ [tickEv, touchEv], endsTailForm e := by
      intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [htick]
        exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · rw [htouch]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    have huarch0 : (Execution.ofList (evList y ++ [tickEv, touchEv]) (M.initDom p_ends)
        none).uarchAt (evList y).length (h.timingCell 0) =
        cellFold (h.timingCell 0) (evList y) := uarchAt_append_take_ends
    have huarch1 : (Execution.ofList (evList y ++ [tickEv, touchEv]) (M.initDom p_ends)
        none).uarchAt ((evList y).length + 1) (h.timingCell 0) =
        cellFold (h.timingCell 0) (evList y) := by
      have h1 := uarchAt_append_add_ends (L := evList y) (tail := [tickEv, touchEv])
        (dom0 := M.initDom p_ends) (dur := none) 1 (h.timingCell 0)
      rw [h1]
      have htake : ([tickEv, touchEv] : List Ev).take 1 = [tickEv] := rfl
      rw [htake]
      exact cellFold_append_single_none (by simp only [htick, Ev.setsCell])
    have hderTouch := Thread.touch
      (x := Execution.ofList (evList y ++ [tickEv, touchEv]) (M.initDom p_ends) none)
      (code := M.code p_ends) (hw := h) (c := 0) (i := (evList y).length + 1)
      (t := {t'0 with owed := some ⟨(.take 1 0), t.view (.take 1 0),
        t.touchOf t'0 (.take 1 0), h.timingCell 0, cellFold (h.timingCell 0) (evList y),
        true⟩})
      (p := ⟨(.take 1 0), t.view (.take 1 0), t.touchOf t'0 (.take 1 0), h.timingCell 0,
        cellFold (h.timingCell 0) (evList y), true⟩) rfl rfl (Thread.done _)
    rw [huarch1] at hderTouch
    have hderTick := Thread.tick
      (x := Execution.ofList (evList y ++ [tickEv, touchEv]) (M.initDom p_ends) none)
      (code := M.code p_ends) (hw := h) (c := 0) (i := (evList y).length)
      (t := {t'0 with owed := some ⟨(.take 1 0), t.view (.take 1 0),
        t.touchOf t'0 (.take 1 0), h.timingCell 0, cellFold (h.timingCell 0) (evList y),
        false⟩})
      (p := ⟨(.take 1 0), t.view (.take 1 0), t.touchOf t'0 (.take 1 0), h.timingCell 0,
        cellFold (h.timingCell 0) (evList y), false⟩) rfl rfl huarch0 hderTouch
    have hth : Thread (Execution.ofList (evList y ++ [tickEv, touchEv]) (M.initDom p_ends)
        none) (M.code p_ends) h 0 t (idxList (evList y).length [tickEv, touchEv]) := by
      have htick' : tickEv = .tick 0
          (h.dur (.take 1 0) (cellFold (h.timingCell 0) (evList y)) (t.view (.take 1 0)))
          (Instr.take 1 0).readsArrival := htick
      have htouch' : touchEv = .touch 0 (h.timingCell 0)
          (h.touch (cellFold (h.timingCell 0) (evList y)) (.take 1 0)
            (t.touchOf t'0 (.take 1 0))) := htouch
      refine Thread.silent 0 (cellFold (h.timingCell 0) (evList y)) hown hinstr hsilZ
        (ends_append_domainAt_zero (M := M) hL hforms _) ?_
      rw [htick, htouch] at hderTick ⊢
      exact hderTick
    obtain ⟨cell, w, hTouchForm⟩ : ∃ cell w, touchEv = .touch 0 cell w := by
      rw [htouch]
      exact ⟨_, _, rfl⟩
    refine ⟨[tickEv, touchEv], hth, hforms, Or.inr (Or.inr (Or.inl ⟨1, cell, w, ?_⟩)),
      fun _ => hAskY, ?_⟩
    · simp only [hTouchForm, List.getElem?_cons_succ, List.getElem?_cons_zero]
    · intro e he hcr
      have hf1 := hforms tickEv List.mem_cons_self
      have hf2 := hforms touchEv (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [hcr] at hf1
        rcases hf1 with hcase | ⟨dd, _rd, hcase⟩ | ⟨c', w', hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
      · rw [hcr] at hf2
        rcases hf2 with hcase | ⟨dd, _rd, hcase⟩ | ⟨c', w', hcase⟩ | ⟨m, hcase, -, -⟩ |
          ⟨m, hcase, -, -⟩ | hcase <;> simp only [reduceCtorEq] at hcase
  by_cases hex : ∃ j', ∃ msg' : Message, y.event j' = some (.recv 0 msg') ∧
      msg'.qid = (t.atJoin (M.code p_ends).joinAt).reg 0 ∧ j' < y.size
  · obtain ⟨jw, msgw, hEvw, hqidw, hjw⟩ := hex
    obtain ⟨j0, hj0lt, hS0, hmax0⟩ := exists_max_lt_ends (n := y.size)
      (S := fun j' => ∃ msg', y.event j' = some (.recv 0 msg') ∧
        msg'.qid = (t.atJoin (M.code p_ends).joinAt).reg 0)
      ⟨jw, hjw, ⟨msgw, hEvw, hqidw⟩⟩
    obtain ⟨msg0, hEv0, hqid0⟩ := hS0
    have hEvZ : ∀ {tail : List Ev}, (Execution.ofList (evList y ++ tail) (M.initDom p_ends)
        none).event j0 = some (.recv 0 msg0) := by
      intro tail
      rw [ofList_append_event_ends hWF tail hj0lt]
      exact hEv0
    refine hdirect (t'0 := {t.atJoin (M.code p_ends).joinAt with
          msg := fun r => if r = 1 then some (j0, msg0)
            else (t.atJoin (M.code p_ends).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) msg0.label)
              ((t.atJoin (M.code p_ends).joinAt).ctlLab)
            else (t.atJoin (M.code p_ends).joinAt).msgLab r,
          pc := (t.atJoin (M.code p_ends).joinAt).pc + 1}) rfl rfl ?_
    refine Silent.take 1 0 j0 msg0 ?_ hqid0 ?_ ?_ ?_
    · exact hEvZ
    · refine Hb.po ⟨?_, .recv 0 msg0,
        .tick 0 (h.dur (.take 1 0) (cellFold (h.timingCell 0) (evList y))
          (t.view (.take 1 0))) (Instr.take 1 0).readsArrival, hEvZ, ?_, rfl, rfl, rfl⟩
      · show j0 < (evList y).length
        rw [hlen]
        exact hj0lt
      · simp only [idxList, nextIndex, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
    · rintro ⟨k, hkcr, -, hki⟩
      have hklt : k < y.size := by
        have h2 := (ofList_wellFormed_any (evs := evList y ++
          [.tick 0 (h.dur (.take 1 0) (cellFold (h.timingCell 0) (evList y))
              (t.view (.take 1 0))) (Instr.take 1 0).readsArrival,
            .touch 0 (h.timingCell 0) (h.touch (cellFold (h.timingCell 0) (evList y))
              (.take 1 0) (t.touchOf {t.atJoin (M.code p_ends).joinAt with
                msg := fun r => if r = 1 then some (j0, msg0)
                  else (t.atJoin (M.code p_ends).joinAt).msg r,
                msgLab := fun r => if r = 1 then
                  joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0)
                    ((t.atJoin (M.code p_ends).joinAt).ctlLab)
                  else (t.atJoin (M.code p_ends).joinAt).msgLab r,
                pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])
          (dom := M.initDom p_ends) (dur := none)).hbForward _ _ hki
        have h2' : k < (evList y).length := h2
        rwa [hlen] at h2'
      exact hcrashfree k (by rw [← ofList_append_event_ends hWF _ hklt]; exact hkcr)
    · intro j' msg' hj'Ev hj'qid hj'Hb _
      have hjlt' : j' < y.size := by
        have h2 := (ofList_wellFormed_any (evs := evList y ++
          [.tick 0 (h.dur (.take 1 0) (cellFold (h.timingCell 0) (evList y))
              (t.view (.take 1 0))) (Instr.take 1 0).readsArrival,
            .touch 0 (h.timingCell 0) (h.touch (cellFold (h.timingCell 0) (evList y))
              (.take 1 0) (t.touchOf {t.atJoin (M.code p_ends).joinAt with
                msg := fun r => if r = 1 then some (j0, msg0)
                  else (t.atJoin (M.code p_ends).joinAt).msg r,
                msgLab := fun r => if r = 1 then
                  joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0)
                    ((t.atJoin (M.code p_ends).joinAt).ctlLab)
                  else (t.atJoin (M.code p_ends).joinAt).msgLab r,
                pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])
          (dom := M.initDom p_ends) (dur := none)).hbForward _ _ hj'Hb
        have h2' : j' < (evList y).length := h2
        rwa [hlen] at h2'
      have hxEv : y.event j' = some (.recv 0 msg') := by
        rw [← ofList_append_event_ends hWF _ hjlt']
        exact hj'Ev
      have hjle : j' ≤ j0 := hmax0 j' hjlt' ⟨msg', hxEv, hj'qid⟩
      by_cases hjj : j' = j0
      · exact Or.inl hjj
      · have hjlt2 : j' < j0 := by omega
        refine Or.inr (Hb.po ⟨hjlt2, .recv 0 msg', .recv 0 msg0, ?_, ?_, rfl, rfl, rfl⟩)
        · show (Execution.ofList (evList y ++
            [.tick 0 (h.dur (.take 1 0) (cellFold (h.timingCell 0) (evList y))
                (t.view (.take 1 0))) (Instr.take 1 0).readsArrival,
              .touch 0 (h.timingCell 0) (h.touch (cellFold (h.timingCell 0) (evList y))
                (.take 1 0) (t.touchOf {t.atJoin (M.code p_ends).joinAt with
                  msg := fun r => if r = 1 then some (j0, msg0)
                    else (t.atJoin (M.code p_ends).joinAt).msg r,
                  msgLab := fun r => if r = 1 then
                    joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0)
                      ((t.atJoin (M.code p_ends).joinAt).ctlLab)
                    else (t.atJoin (M.code p_ends).joinAt).msgLab r,
                  pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])
          (M.initDom p_ends) none).event j' = some (.recv 0 msg')
          rw [ofList_append_event_ends hWF _ hjlt']
          exact hxEv
        · exact hEvZ
  · refine hdirect (t'0 := {t.atJoin (M.code p_ends).joinAt with
        msg := fun r => if r = 1 then none else (t.atJoin (M.code p_ends).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel (joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0) 0)
            ((t.atJoin (M.code p_ends).joinAt).ctlLab)
          else (t.atJoin (M.code p_ends).joinAt).msgLab r,
        pc := (t.atJoin (M.code p_ends).joinAt).pc + 1}) rfl rfl ?_
    refine Silent.takeNone 1 0 ?_
    intro j' msg' hEvZ hqid hHbZ
    have hjlt' : j' < y.size := by
      have h2 := (ofList_wellFormed_any (evs := evList y ++
        [.tick 0 (h.dur (.take 1 0) (cellFold (h.timingCell 0) (evList y))
            (t.view (.take 1 0))) (Instr.take 1 0).readsArrival,
          .touch 0 (h.timingCell 0) (h.touch (cellFold (h.timingCell 0) (evList y))
            (.take 1 0) (t.touchOf {t.atJoin (M.code p_ends).joinAt with
              msg := fun r => if r = 1 then none
                else (t.atJoin (M.code p_ends).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel ((t.atJoin (M.code p_ends).joinAt).lab 0)
                  ((t.atJoin (M.code p_ends).joinAt).ctlLab)
                else (t.atJoin (M.code p_ends).joinAt).msgLab r,
              pc := (t.atJoin (M.code p_ends).joinAt).pc + 1} (.take 1 0)))])
        (dom := M.initDom p_ends) (dur := none)).hbForward _ _ hHbZ
      have h2' : j' < (evList y).length := h2
      rwa [hlen] at h2'
    have hxEv : y.event j' = some (.recv 0 msg') := by
      rw [← ofList_append_event_ends hWF _ hjlt']
      exact hEvZ
    exact (hex ⟨j', msg', hxEv, hqid, hjlt'⟩).elim

end Gabbro.Core.Goal.M1.ProbB
