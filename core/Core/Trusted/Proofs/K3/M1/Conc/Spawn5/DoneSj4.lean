module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj3

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  The remaining single-instruction chains at `p_spawnjoin` (assignment K3-W6 r5):
  from the const, the spawn and the join to the next send, each with tick and
  touch, in the appendage pattern of `DoneSj2.lean`/`DoneSj3.lean`.
-/

/-- From a control standing at the const owing nothing, the const's tick and
    touch and the next send extend the thread. -/
theorem sj0_thread_append_const {C : Code} (hF : SjInstrTableF C)
    {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, SjBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : SjBInv0 t) (h0 : t.owed = none) (hpc : t.pc = 1) :
    ∃ tickEv touchEv tick2Ev touch2Ev,
      Thread (Execution.ofList (L ++ [tickEv, touchEv, .send 0 ⟨1, 0, 1⟩ 0 false none,
        tick2Ev, touch2Ev]) dom0 dur) C hw 0 t
        (idxList L.length [tickEv, touchEv, .send 0 ⟨1, 0, 1⟩ 0 false none, tick2Ev,
          touch2Ev]) ∧
      tickEv = .tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
        (t.view (.const 0 1))) (Instr.const 0 1).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1))) ∧
      tick2Ev = .tick 0 (hw.dur (.send 0 0 0 0 false none)
        (cellFold (hw.timingCell 0) (L ++ [tickEv, touchEv]))
        (({ ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next with owed := none }).view
          (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival ∧
      touch2Ev = .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) (L ++ [tickEv, touchEv]))
          (.send 0 0 0 0 false none)
          (({ ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next with owed := none }).touchOf
            (({ ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next with owed := none }).atJoin
              C.joinAt).next (.send 0 0 0 0 false none))) := by
  have hins : C.instr t.pc = some (.const 0 1) := by
    rw [hpc]
    exact sj_instr1 hF
  have ht1 : SjBInv0 { ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next with
      owed := some ⟨.const 0 1, t.view (.const 0 1),
        t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next (.const 0 1),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ } :=
    sjBInv0_pres_silent (x := Execution.ofList L dom0 dur) (hashf := hw.hash) (n := 0)
      (sjInstrTable_of_F hF) h0 hins (Silent.const 0 1) ht
  have ht1t : SjBInv0 { ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next with
      owed := some (Pending.mk (.const 0 1) (t.view (.const 0 1))
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next (.const 0 1))
        (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) } :=
    sjBInv0_pres_tick (t := { ((t.atJoin C.joinAt).put 0 1
        (t.atJoin C.joinAt).ctlLab).next with owed := some (Pending.mk (.const 0 1)
        (t.view (.const 0 1))
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next (.const 0 1))
        (hw.timingCell 0) (cellFold (hw.timingCell 0) L) false) })
      (p := Pending.mk (.const 0 1) (t.view (.const 0 1))
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next (.const 0 1))
        (hw.timingCell 0) (cellFold (hw.timingCell 0) L) false) rfl rfl ht1
  have ht2 := sjBInv0_pres_touch
    (t := { ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next with
      owed := some (Pending.mk (.const 0 1) (t.view (.const 0 1))
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next (.const 0 1))
        (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) })
    (p := Pending.mk (.const 0 1) (t.view (.const 0 1))
      (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next (.const 0 1))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) rfl rfl ht1t
  have hL' : ∀ e ∈ L ++ [.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
        (t.view (.const 0 1))) (Instr.const 0 1).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1)))],
      SjBEventForm qlab e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  obtain ⟨tick2, touch2, hH1, htick2, htouch2⟩ :=
    sj0_thread_append_send hF hdom0 hL' ht2 (Or.inl (by show t.pc + 1 = 2; rw [hpc])) rfl
  have hList : (L ++ [.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
        (t.view (.const 0 1))) (Instr.const 0 1).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1)))]) ++ [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2] =
      L ++ [.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
        (t.view (.const 0 1))) (Instr.const 0 1).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1))), .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2] :=
    List.append_assoc _ _ _
  have hLen : List.length (L ++ [.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
        (t.view (.const 0 1))) (Instr.const 0 1).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1)))]) = L.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hH1
  have huarch1 : (Execution.ofList (L ++ [.tick 0
        (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L) (t.view (.const 0 1)))
        (Instr.const 0 1).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
      (L.length + 1) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
          (t.view (.const 0 1))) (Instr.const 0 1).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
          (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
            (.const 0 1))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) 1 (hw.timingCell 0)
    rw [h1]
    exact cellFold_append_single_none rfl
  have hder : Thread (Execution.ofList (L ++ [.tick 0
        (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L) (t.view (.const 0 1)))
        (Instr.const 0 1).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur) C hw 0
      { ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next with
        owed := some ⟨.const 0 1, t.view (.const 0 1),
          t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next (.const 0 1),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ }
      ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList
        (L ++ [.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
          (t.view (.const 0 1))) (Instr.const 0 1).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
          (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
            (.const 0 1))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
        (L.length + 1) (hw.timingCell 0)) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1))))) :: idxList (L.length + 2)
        [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) :=
    Thread.touch (t := { ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next with
        owed := some ⟨.const 0 1, t.view (.const 0 1),
          t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next (.const 0 1),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ })
      (p := ⟨.const 0 1, t.view (.const 0 1),
        t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next (.const 0 1),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩) rfl rfl hH1
  have hevEq : ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList
        (L ++ [.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
          (t.view (.const 0 1))) (Instr.const 0 1).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
          (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
            (.const 0 1))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
        (L.length + 1) (hw.timingCell 0)) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1))))) :: idxList (L.length + 2)
        [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) =
      idxList (L.length + 1) [.touch 0 (hw.timingCell 0) (hw.touch
        (cellFold (hw.timingCell 0) L) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1))), .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2] := by
    show ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList
        (L ++ [.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
          (t.view (.const 0 1))) (Instr.const 0 1).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
          (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
            (.const 0 1))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
        (L.length + 1) (hw.timingCell 0)) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1))))) :: idxList (L.length + 2)
        [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) =
      ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1))))) :: idxList (L.length + 2)
        [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2])
    rw [huarch1]
  rw [hevEq] at hder
  have htailfull : ∀ e ∈ [.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
        (t.view (.const 0 1))) (Instr.const 0 1).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
        (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
          (.const 0 1))), .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2], SjTailForm e := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact Or.inl rfl
    · rw [htick2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · rw [htouch2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  refine ⟨.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
      (t.view (.const 0 1))) (Instr.const 0 1).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.const 0 1)
      (t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
        (.const 0 1))), tick2, touch2, ?_, rfl, rfl, htick2, htouch2⟩
  refine Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 hins (Silent.const 0 1)
    (sj_domainAt_append hdom0 hL htailfull _) ?_
  refine Thread.tick (p := ⟨.const 0 1, t.view (.const 0 1),
    t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next (.const 0 1),
    hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩) rfl rfl
    uarchAt_append_take_term ?_
  exact hder

end Gabbro.Core.Goal.M1.Spawn5
