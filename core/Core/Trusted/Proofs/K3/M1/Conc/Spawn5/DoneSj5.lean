module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj4

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  The spawn and join chains at `p_spawnjoin` (assignment K3-W6 r5): from the
  spawn or the join owing nothing, that step with its tick and touch and the
  next send extend the thread.
-/

/-- From a control standing at the spawn owing nothing, the spawn with its tick
    and touch and the next send extend the thread. -/
theorem sj0_thread_append_spawn {C : Code} (hF : SjInstrTableF C)
    {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, SjBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : SjBInv0 t) (h0 : t.owed = none) (hpc : t.pc = 6) :
    ∃ tickEv touchEv tick2Ev touch2Ev,
      Thread (Execution.ofList (L ++ [.spawn 0 1 0, tickEv, touchEv,
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2Ev, touch2Ev]) dom0 dur) C hw 0 t
        (idxList L.length [.spawn 0 1 0, tickEv, touchEv,
          .send 0 ⟨1, 0, 1⟩ 0 false none, tick2Ev, touch2Ev]) ∧
      tickEv = .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.spawn 0 0) (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))) ∧
      tick2Ev = .tick 0 (hw.dur (.send 0 0 0 0 false none)
        (cellFold (hw.timingCell 0) (L ++ [.spawn 0 1 0, tickEv, touchEv]))
        (({ (t.atJoin C.joinAt).next with owed := none }).view
          (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival ∧
      touch2Ev = .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) (L ++ [.spawn 0 1 0, tickEv, touchEv]))
          (.send 0 0 0 0 false none)
          (({ (t.atJoin C.joinAt).next with owed := none }).touchOf
            (({ (t.atJoin C.joinAt).next with owed := none }).atJoin C.joinAt).next
            (.send 0 0 0 0 false none))) := by
  have hins : C.instr t.pc = some (.spawn 0 0) := by
    rw [hpc]
    exact sj_instr3 hF
  have hreg1 := sjBInv0_reg_one ht (Or.inr (Or.inl hpc))
  have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
  have hem0 : Emits (Execution.ofList L dom0 dur) hw
      (fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (t.view ins')) 0 L.length
      (t.atJoin C.joinAt) (.spawn 0 0) (.spawn 0 ((t.atJoin C.joinAt).reg 0) 0)
      ((t.atJoin C.joinAt).next) :=
    Emits.spawn (x := Execution.ofList L dom0 dur) (hw := hw)
      (dur := fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (t.view ins'))
      (c := 0) (i := L.length) (t := t.atJoin C.joinAt) 0 0
  have ht1 : SjBInv0 { (t.atJoin C.joinAt).next with owed := some ⟨.spawn 0 0,
      t.view (.spawn 0 0), t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ } :=
    sjBInv0_pres_emit (sjInstrTable_of_F hF) h0 hins hem0 ht
  have ht1t : SjBInv0 { (t.atJoin C.joinAt).next with owed := some (Pending.mk (.spawn 0 0)
      (t.view (.spawn 0 0)) (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) } :=
    sjBInv0_pres_tick (t := { (t.atJoin C.joinAt).next with owed := some (Pending.mk
        (.spawn 0 0) (t.view (.spawn 0 0))
          (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))
          (hw.timingCell 0) (cellFold (hw.timingCell 0) L) false) })
      (p := Pending.mk (.spawn 0 0) (t.view (.spawn 0 0))
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))
        (hw.timingCell 0) (cellFold (hw.timingCell 0) L) false) rfl rfl ht1
  have ht2 := sjBInv0_pres_touch
    (t := { (t.atJoin C.joinAt).next with owed := some (Pending.mk (.spawn 0 0)
      (t.view (.spawn 0 0)) (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) })
    (p := Pending.mk (.spawn 0 0) (t.view (.spawn 0 0))
      (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) rfl rfl ht1t
  have hL' : ∀ e ∈ L ++ [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0)))],
      SjBEventForm qlab e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  obtain ⟨tick2, touch2, hH1, htick2, htouch2⟩ :=
    sj0_thread_append_send hF hdom0 hL' ht2 (Or.inr (Or.inl (by
      show t.pc + 1 = 7
      rw [hpc]))) rfl
  have hList : (L ++ [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0)))]) ++
      [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2] =
      L ++ [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2] := List.append_assoc _ _ _
  have hLen : List.length (L ++ [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0)))]) = L.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hH1
  have huarch1 : (Execution.ofList (L ++ [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
      (L.length + 1) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.spawn 0 1 0,
        .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
          (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
          (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) 1 (hw.timingCell 0)
    rw [h1]
    exact cellFold_append_single_none rfl
  have huarch2 : (Execution.ofList (L ++ [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
      (L.length + 2) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h2 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.spawn 0 1 0,
        .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
          (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
          (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) 2 (hw.timingCell 0)
    rw [h2]
    exact cellFold_append_none (mid := [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival]) (fun e he => by
      rcases List.mem_cons.mp he with rfl | h2
      · rfl
      · rw [List.mem_singleton] at h2
        subst h2
        rfl)
  have hderTouch : Thread (Execution.ofList (L ++ [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur) C hw 0
      { (t.atJoin C.joinAt).next with owed := some (Pending.mk (.spawn 0 0) (t.view (.spawn 0 0))
            (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))
            (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) }
      ((L.length + 2, .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [.spawn 0 1 0,
          .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
            (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
          .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
            (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
          .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
          (L.length + 2) (hw.timingCell 0)) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0)))) ::
        idxList (L.length + 3) [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) := by
    refine Thread.touch (p := Pending.mk (.spawn 0 0) (t.view (.spawn 0 0))
      (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) rfl rfl ?_
    exact hH1
  have heqTouch : hw.touch ((Execution.ofList (L ++ [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
      (L.length + 2) (hw.timingCell 0)) (.spawn 0 0)
      (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0)) =
      hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
      (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0)) := by
    rw [huarch2]
  rw [heqTouch] at hderTouch
  have hem : Emits (Execution.ofList (L ++ [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur) hw
      (fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (t.view ins')) 0 L.length
      (t.atJoin C.joinAt) (.spawn 0 0) (.spawn 0 1 0) ((t.atJoin C.joinAt).next) := by
    simpa only [hreg0] using
      (Emits.spawn (x := Execution.ofList (L ++ [.spawn 0 1 0,
        .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
          (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
          (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur) (hw := hw)
        (dur := fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (t.view ins'))
        (c := 0) (i := L.length) (t := t.atJoin C.joinAt) 0 0)
  have htailfull : ∀ e ∈ [.spawn 0 1 0,
      .tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
        (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
        (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2], SjTailForm e := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact Or.inl rfl
    · rw [htick2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · rw [htouch2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  refine ⟨.tick 0 (hw.dur (.spawn 0 0) (cellFold (hw.timingCell 0) L)
      (t.view (.spawn 0 0))) (Instr.spawn 0 0).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.spawn 0 0)
      (t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0))), tick2, touch2, ?_,
    rfl, rfl, htick2, htouch2⟩
  refine Thread.emit 0 (cellFold (hw.timingCell 0) L) h0 hins hem
    (sj_domainAt_append hdom0 hL htailfull _) ?_
  refine Thread.tick (p := ⟨.spawn 0 0, t.view (.spawn 0 0),
    t.touchOf (t.atJoin C.joinAt).next (.spawn 0 0), hw.timingCell 0,
    cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch1 ?_
  exact hderTouch

/-- From a control standing at the join owing nothing, the join with its tick
    and touch and the next send extend the thread. -/
theorem sj0_thread_append_join {C : Code} (hF : SjInstrTableF C)
    {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, SjBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : SjBInv0 t) (h0 : t.owed = none) (hpc : t.pc = 8) :
    ∃ tickEv touchEv tick2Ev touch2Ev,
      Thread (Execution.ofList (L ++ [.join 0 1, tickEv, touchEv,
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2Ev, touch2Ev]) dom0 dur) C hw 0 t
        (idxList L.length [.join 0 1, tickEv, touchEv,
          .send 0 ⟨1, 0, 1⟩ 0 false none, tick2Ev, touch2Ev]) ∧
      tickEv = .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.join 0) (t.touchOf (t.atJoin C.joinAt).next (.join 0))) ∧
      tick2Ev = .tick 0 (hw.dur (.send 0 0 0 0 false none)
        (cellFold (hw.timingCell 0) (L ++ [.join 0 1, tickEv, touchEv]))
        (({ (t.atJoin C.joinAt).next with owed := none }).view
          (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival ∧
      touch2Ev = .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) (L ++ [.join 0 1, tickEv, touchEv]))
          (.send 0 0 0 0 false none)
          (({ (t.atJoin C.joinAt).next with owed := none }).touchOf
            (({ (t.atJoin C.joinAt).next with owed := none }).atJoin C.joinAt).next
            (.send 0 0 0 0 false none))) := by
  have hins : C.instr t.pc = some (.join 0) := by
    rw [hpc]
    exact sj_instr5 hF
  have hreg1 := sjBInv0_reg_one ht (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
  have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
  have hem0 : Emits (Execution.ofList L dom0 dur) hw
      (fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (t.view ins')) 0 L.length
      (t.atJoin C.joinAt) (.join 0) (.join 0 ((t.atJoin C.joinAt).reg 0))
      ((t.atJoin C.joinAt).next) :=
    Emits.join (x := Execution.ofList L dom0 dur) (hw := hw)
      (dur := fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (t.view ins'))
      (c := 0) (i := L.length) (t := t.atJoin C.joinAt) 0
  have ht1 : SjBInv0 { (t.atJoin C.joinAt).next with owed := some ⟨.join 0,
      t.view (.join 0), t.touchOf (t.atJoin C.joinAt).next (.join 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ } :=
    sjBInv0_pres_emit (sjInstrTable_of_F hF) h0 hins hem0 ht
  have ht1t : SjBInv0 { (t.atJoin C.joinAt).next with owed := some (Pending.mk (.join 0)
      (t.view (.join 0)) (t.touchOf (t.atJoin C.joinAt).next (.join 0))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) } :=
    sjBInv0_pres_tick (t := { (t.atJoin C.joinAt).next with owed := some (Pending.mk
        (.join 0) (t.view (.join 0))
          (t.touchOf (t.atJoin C.joinAt).next (.join 0))
          (hw.timingCell 0) (cellFold (hw.timingCell 0) L) false) })
      (p := Pending.mk (.join 0) (t.view (.join 0))
        (t.touchOf (t.atJoin C.joinAt).next (.join 0))
        (hw.timingCell 0) (cellFold (hw.timingCell 0) L) false) rfl rfl ht1
  have ht2 := sjBInv0_pres_touch
    (t := { (t.atJoin C.joinAt).next with owed := some (Pending.mk (.join 0)
      (t.view (.join 0)) (t.touchOf (t.atJoin C.joinAt).next (.join 0))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) })
    (p := Pending.mk (.join 0) (t.view (.join 0))
      (t.touchOf (t.atJoin C.joinAt).next (.join 0))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) rfl rfl ht1t
  have hL' : ∀ e ∈ L ++ [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0)))],
      SjBEventForm qlab e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  obtain ⟨tick2, touch2, hH1, htick2, htouch2⟩ :=
    sj0_thread_append_send hF hdom0 hL' ht2 (Or.inr (Or.inr (Or.inl (by
      show t.pc + 1 = 9
      rw [hpc])))) rfl
  have hList : (L ++ [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0)))]) ++
      [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2] =
      L ++ [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2] := List.append_assoc _ _ _
  have hLen : List.length (L ++ [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0)))]) = L.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hH1
  have huarch1 : (Execution.ofList (L ++ [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
      (L.length + 1) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.join 0 1,
        .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
          (t.view (.join 0))) (Instr.join 0).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
          (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) 1 (hw.timingCell 0)
    rw [h1]
    exact cellFold_append_single_none rfl
  have huarch2 : (Execution.ofList (L ++ [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
      (L.length + 2) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h2 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.join 0 1,
        .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
          (t.view (.join 0))) (Instr.join 0).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
          (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) 2 (hw.timingCell 0)
    rw [h2]
    exact cellFold_append_none (mid := [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival]) (fun e he => by
      rcases List.mem_cons.mp he with rfl | h2
      · rfl
      · rw [List.mem_singleton] at h2
        subst h2
        rfl)
  have hderTouch : Thread (Execution.ofList (L ++ [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur) C hw 0
      { (t.atJoin C.joinAt).next with owed := some (Pending.mk (.join 0) (t.view (.join 0))
            (t.touchOf (t.atJoin C.joinAt).next (.join 0))
            (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) }
      ((L.length + 2, .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [.join 0 1,
          .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
            (t.view (.join 0))) (Instr.join 0).readsArrival,
          .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
            (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
          .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
          (L.length + 2) (hw.timingCell 0)) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0)))) ::
        idxList (L.length + 3) [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) := by
    refine Thread.touch (p := Pending.mk (.join 0) (t.view (.join 0))
      (t.touchOf (t.atJoin C.joinAt).next (.join 0))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) rfl rfl ?_
    exact hH1
  have heqTouch : hw.touch ((Execution.ofList (L ++ [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
      (L.length + 2) (hw.timingCell 0)) (.join 0)
      (t.touchOf (t.atJoin C.joinAt).next (.join 0)) =
      hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
      (t.touchOf (t.atJoin C.joinAt).next (.join 0)) := by
    rw [huarch2]
  rw [heqTouch] at hderTouch
  have hem : Emits (Execution.ofList (L ++ [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur) hw
      (fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (t.view ins')) 0 L.length
      (t.atJoin C.joinAt) (.join 0) (.join 0 1) ((t.atJoin C.joinAt).next) := by
    simpa only [hreg0] using
      (Emits.join (x := Execution.ofList (L ++ [.join 0 1,
        .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
          (t.view (.join 0))) (Instr.join 0).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
          (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur) (hw := hw)
        (dur := fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (t.view ins'))
        (c := 0) (i := L.length) (t := t.atJoin C.joinAt) 0)
  have htailfull : ∀ e ∈ [.join 0 1,
      .tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
        (t.view (.join 0))) (Instr.join 0).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
        (t.touchOf (t.atJoin C.joinAt).next (.join 0))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2], SjTailForm e := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact Or.inl rfl
    · rw [htick2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · rw [htouch2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  refine ⟨.tick 0 (hw.dur (.join 0) (cellFold (hw.timingCell 0) L)
      (t.view (.join 0))) (Instr.join 0).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.join 0)
      (t.touchOf (t.atJoin C.joinAt).next (.join 0))), tick2, touch2, ?_,
    rfl, rfl, htick2, htouch2⟩
  refine Thread.emit 0 (cellFold (hw.timingCell 0) L) h0 hins hem
    (sj_domainAt_append hdom0 hL htailfull _) ?_
  refine Thread.tick (p := ⟨.join 0, t.view (.join 0),
    t.touchOf (t.atJoin C.joinAt).next (.join 0), hw.timingCell 0,
    cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch1 ?_
  exact hderTouch

end Gabbro.Core.Goal.M1.Spawn5
