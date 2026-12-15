module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj8

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  The finished-thread appendage at `p_spawnjoin` context `0` to the next single
  event (assignment K3-W6 r5).
-/

/-- Appending to a finished thread of context `0` at `p_spawnjoin` its next
    single event. -/
theorem sj_done_append_false {C : Code} (hF : SjInstrTableF C) {hw : Hw}
    {L : List Ev} {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0)
    {dur : Option (Nat × Nat)} {qlab : Nat → Nat}
    (hL : ∀ e ∈ L, SjBEventForm qlab e) {t : TCtl} (ht : SjBInv0 t) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧ (∀ e ∈ tail, SjTailForm e) ∧
      (∃ e0, tail = [e0] ∧ e0.ctx = 0 ∧
        (e0.acts = true ∨ ∃ cell w, e0 = .touch 0 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (L ++ tail) dom0 dur) C hw 0 tu
        (idxList L.length tail) := by
  have ht' : SjBInv0 t := ht
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  rcases howed with ⟨hown, hpcs⟩ | ⟨p, hown, htk, hcombos⟩ | ⟨p, hown, htk, hcombos⟩
  · rcases hpcs with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
    · -- const: its tick.
      have hins : C.instr t.pc = some (.const 0 1) := by
        rw [hpc]
        exact sj_instr1 hF
      have huarch : (Execution.ofList (L ++ [.tick 0
          (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
            (t.view (.const 0 1))) (Instr.const 0 1).readsArrival]) dom0 dur).uarchAt
          L.length (hw.timingCell 0) = cellFold (hw.timingCell 0) L :=
        uarchAt_append_take_term
      have hder : Thread (Execution.ofList (L ++ [.tick 0
          (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
            (t.view (.const 0 1))) (Instr.const 0 1).readsArrival]) dom0 dur) C hw 0 t
          (idxList L.length [.tick 0
            (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
              (t.view (.const 0 1))) (Instr.const 0 1).readsArrival]) :=
        Thread.silent 0 (cellFold (hw.timingCell 0) L) hown hins (Silent.const 0 1)
          (sj_domainAt_append hdom0 hL (fun e he => by
            simp only [List.mem_singleton] at he
            subst he
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))) _)
          (Thread.tick (t := { ((t.atJoin C.joinAt).put 0 1
                (t.atJoin C.joinAt).ctlLab).next with owed := some
              ⟨.const 0 1, t.view (.const 0 1),
                t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
                  (.const 0 1),
                hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ })
              (p := ⟨.const 0 1, t.view (.const 0 1),
                t.touchOf ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next
                  (.const 0 1),
                hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch
              (Thread.done _))
      refine ⟨t, [.tick 0 (hw.dur (.const 0 1) (cellFold (hw.timingCell 0) L)
        (t.view (.const 0 1))) (Instr.const 0 1).readsArrival], Or.inl rfl, ?_, ?_, ?_,
        hder⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton, reduceCtorEq] at he
    · have hth := sj0_thread_append_send1 hF hdom0 hL ht' (Or.inl hpc) hown
      refine ⟨t, [.send 0 ⟨1, 0, 1⟩ 0 false none], Or.inl rfl, ?_, ?_, ?_, hth⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl rfl
      · exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton, reduceCtorEq] at he
    · -- spawn alone.
      have hins : C.instr t.pc = some (.spawn 0 0) := by
        rw [hpc]
        exact sj_instr3 hF
      have hreg1 := sjBInv0_reg_one ht' (Or.inr (Or.inl hpc))
      have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
      have hem : Emits (Execution.ofList (L ++ [.spawn 0 1 0]) dom0 dur) hw
          (fun ins' => hw.dur ins' 0 (t.view ins')) 0 L.length (t.atJoin C.joinAt)
          (.spawn 0 0) (.spawn 0 1 0) ((t.atJoin C.joinAt).next) := by
        simpa only [hreg0] using
          (Emits.spawn (x := Execution.ofList (L ++ [.spawn 0 1 0]) dom0 dur) (hw := hw)
            (dur := fun ins' => hw.dur ins' 0 (t.view ins')) (c := 0) (i := L.length)
            (t := t.atJoin C.joinAt) 0 0)
      have hdomZ : ∀ i, (Execution.ofList (L ++ [.spawn 0 1 0]) dom0 dur).DomainAt 0 i 0 := by
        intro i
        refine sj_domainAt_append hdom0 hL (fun e he => by
          simp only [List.mem_singleton] at he
          subst he
          exact Or.inr (Or.inl rfl)) i
      have hder : Thread (Execution.ofList (L ++ [.spawn 0 1 0]) dom0 dur) C hw 0 t
          (idxList L.length [.spawn 0 1 0]) :=
        Thread.emit 0 0 hown hins hem (hdomZ _) (Thread.done _)
      refine ⟨t, [.spawn 0 1 0], Or.inl rfl, ?_, ?_, ?_, hder⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inl rfl)
      · exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton, reduceCtorEq] at he
    · have hth := sj0_thread_append_send1 hF hdom0 hL ht' (Or.inr (Or.inl hpc)) hown
      refine ⟨t, [.send 0 ⟨1, 0, 1⟩ 0 false none], Or.inl rfl, ?_, ?_, ?_, hth⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl rfl
      · exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton, reduceCtorEq] at he
    · -- join alone.
      have hins : C.instr t.pc = some (.join 0) := by
        rw [hpc]
        exact sj_instr5 hF
      have hreg1 := sjBInv0_reg_one ht' (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
      have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
      have hem : Emits (Execution.ofList (L ++ [.join 0 1]) dom0 dur) hw
          (fun ins' => hw.dur ins' 0 (t.view ins')) 0 L.length (t.atJoin C.joinAt)
          (.join 0) (.join 0 1) ((t.atJoin C.joinAt).next) := by
        simpa only [hreg0] using
          (Emits.join (x := Execution.ofList (L ++ [.join 0 1]) dom0 dur) (hw := hw)
            (dur := fun ins' => hw.dur ins' 0 (t.view ins')) (c := 0) (i := L.length)
            (t := t.atJoin C.joinAt) 0)
      have hdomZ : ∀ i, (Execution.ofList (L ++ [.join 0 1]) dom0 dur).DomainAt 0 i 0 := by
        intro i
        refine sj_domainAt_append hdom0 hL (fun e he => by
          simp only [List.mem_singleton] at he
          subst he
          exact Or.inr (Or.inr (Or.inl rfl))) i
      have hder : Thread (Execution.ofList (L ++ [.join 0 1]) dom0 dur) C hw 0 t
          (idxList L.length [.join 0 1]) :=
        Thread.emit 0 0 hown hins hem (hdomZ _) (Thread.done _)
      refine ⟨t, [.join 0 1], Or.inl rfl, ?_, ?_, ?_, hder⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inr (Or.inl rfl))
      · exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton, reduceCtorEq] at he
    · have hth := sj0_thread_append_send1 hF hdom0 hL ht' (Or.inr (Or.inr (Or.inl hpc))) hown
      refine ⟨t, [.send 0 ⟨1, 0, 1⟩ 0 false none], Or.inl rfl, ?_, ?_, ?_, hth⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl rfl
      · exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton, reduceCtorEq] at he
    · -- jump: its tick.
      have hins : C.instr t.pc = some (.jump 9) := by
        rw [hpc]
        exact sj_instr7 hF
      have huarch : (Execution.ofList (L ++ [.tick 0
          (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
            (t.view (.jump 9))) (Instr.jump 9).readsArrival]) dom0 dur).uarchAt
          L.length (hw.timingCell 0) = cellFold (hw.timingCell 0) L :=
        uarchAt_append_take_term
      have hder : Thread (Execution.ofList (L ++ [.tick 0
          (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
            (t.view (.jump 9))) (Instr.jump 9).readsArrival]) dom0 dur) C hw 0 t
          (idxList L.length [.tick 0
            (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
              (t.view (.jump 9))) (Instr.jump 9).readsArrival]) :=
        Thread.silent 0 (cellFold (hw.timingCell 0) L) hown hins (Silent.jump 9)
          (sj_domainAt_append hdom0 hL (fun e he => by
            simp only [List.mem_singleton] at he
            subst he
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))) _)
          (Thread.tick (t := { { t.atJoin C.joinAt with pc := 9 } with owed := some
              ⟨.jump 9, t.view (.jump 9),
                t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
                hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ })
              (p := ⟨.jump 9, t.view (.jump 9),
                t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
                hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch
              (Thread.done _))
      refine ⟨t, [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
        (t.view (.jump 9))) (Instr.jump 9).readsArrival], Or.inl rfl, ?_, ?_, ?_, hder⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton, reduceCtorEq] at he
    · have hth := sj0_thread_append_send1 hF hdom0 hL ht' (Or.inr (Or.inr (Or.inr (Or.inl hpc)))) hown
      refine ⟨t, [.send 0 ⟨1, 0, 1⟩ 0 false none], Or.inl rfl, ?_, ?_, ?_, hth⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl rfl
      · exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton, reduceCtorEq] at he
    · have hth := sj0_thread_append_send1 hF hdom0
        hL ht' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))) hown
      refine ⟨t, [.send 0 ⟨1, 0, 1⟩ 0 false none], Or.inl rfl, ?_, ?_, ?_, hth⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl rfl
      · exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton, reduceCtorEq] at he
    · -- jump: its tick.
      have hins : C.instr t.pc = some (.jump 9) := by
        rw [hpc]
        exact sj_instr10 hF
      have huarch : (Execution.ofList (L ++ [.tick 0
          (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
            (t.view (.jump 9))) (Instr.jump 9).readsArrival]) dom0 dur).uarchAt
          L.length (hw.timingCell 0) = cellFold (hw.timingCell 0) L :=
        uarchAt_append_take_term
      have hder : Thread (Execution.ofList (L ++ [.tick 0
          (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
            (t.view (.jump 9))) (Instr.jump 9).readsArrival]) dom0 dur) C hw 0 t
          (idxList L.length [.tick 0
            (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
              (t.view (.jump 9))) (Instr.jump 9).readsArrival]) :=
        Thread.silent 0 (cellFold (hw.timingCell 0) L) hown hins (Silent.jump 9)
          (sj_domainAt_append hdom0 hL (fun e he => by
            simp only [List.mem_singleton] at he
            subst he
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))) _)
          (Thread.tick (t := { { t.atJoin C.joinAt with pc := 9 } with owed := some
              ⟨.jump 9, t.view (.jump 9),
                t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
                hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ })
              (p := ⟨.jump 9, t.view (.jump 9),
                t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
                hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch
              (Thread.done _))
      refine ⟨t, [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
        (t.view (.jump 9))) (Instr.jump 9).readsArrival], Or.inl rfl, ?_, ?_, ?_, hder⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · exact ⟨_, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        subst hcr
        simp only [List.mem_singleton, reduceCtorEq] at he
  · -- Owing the tick: its tick alone.
    have huarch : (Execution.ofList (L ++ [.tick 0
        (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival]) dom0 dur).uarchAt
        L.length p.cell = cellFold p.cell L := uarchAt_append_take_term
    have hCtrlRel : CtrlRel t
        { t with owed := some { p with w := cellFold p.cell L } } :=
      Or.inr ⟨p, { p with w := cellFold p.cell L }, hown, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, fun ht' => by rw [htk] at ht'; cases ht'⟩
    have hderTick : Thread (Execution.ofList (L ++ [.tick 0
        (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival]) dom0 dur) C hw 0
        { t with owed := some { p with w := cellFold p.cell L } }
        (idxList L.length [.tick 0
          (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival]) :=
      Thread.tick (t := { t with owed := some { p with w := cellFold p.cell L } })
        (p := { p with w := cellFold p.cell L }) rfl htk huarch (Thread.done _)
    refine ⟨{ t with owed := some { p with w := cellFold p.cell L } },
      [.tick 0 (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival],
      hCtrlRel, ?_, ?_, ?_, hderTick⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · exact ⟨_, rfl, rfl, Or.inl rfl⟩
    · intro e he hcr
      subst hcr
      simp only [List.mem_singleton, reduceCtorEq] at he
  · -- Owing the touch: its touch alone.
    obtain ⟨touchEv, hthFin, htouch⟩ :=
      thread_append_finish_touch (C := C) (L := L) (dom0 := dom0) (dur := dur) hown htk
    refine ⟨t, [touchEv], Or.inl rfl, ?_, ?_, ?_, hthFin⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      rw [htouch]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · refine ⟨touchEv, rfl, rfl, Or.inr ?_⟩
      rw [htouch]
      exact ⟨_, _, rfl⟩
    · intro e he hcr
      subst hcr
      simp only [List.mem_singleton] at he
      rw [htouch] at he
      simp only [reduceCtorEq] at he

end Gabbro.Core.Goal.M1.Spawn5
