module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj5

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  The stop appendage of context `1` at `p_spawnjoin` (assignment K3-W6 r5):
  from a control standing at the stop owing nothing, its end with tick and
  touch (or the end alone) extends the thread.
-/

/-- From a control standing at the stop owing nothing, the end with its tick
    and touch extends the thread. -/
theorem sj1_thread_append_stop {C : Code} (hF : SjInstrTableF C)
    {dom0 : Ctx → Nat} (hdom1 : dom0 1 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, SjBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : SjBInv1 t) :
    ∃ tickEv touchEv, ∃ shp : Nat,
      Thread (Execution.ofList (L ++ [.endCtx 1 ((t.atJoin C.joinAt).ctlLab), tickEv, touchEv]) dom0 dur) C hw 1 t
          (idxList L.length [.endCtx 1 ((t.atJoin C.joinAt).ctlLab), tickEv, touchEv]) ∧
      tickEv = .tick 1 (hw.dur .stop (cellFold (hw.timingCell 0) L) (t.view .stop)) false ∧
      touchEv = .touch 1 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        .stop (t.touchOf t .stop)) := by
  refine ⟨.tick 1 (hw.dur .stop (cellFold (hw.timingCell 0) L) (t.view .stop)) false,
    .touch 1 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) .stop
      (t.touchOf t .stop)), ((t.atJoin C.joinAt).ctlLab), ?_, rfl, rfl⟩
  have hown : t.owed = none := ht.2.2.2.2.2.2.2.2.2
  have hpc8 : t.pc = 11 := ht.2.2.2.2.2.2.2.2.1
  have hins : C.instr t.pc = some .stop := by
    rw [hpc8]
    exact sj_instr8 hF
  have hdomZ : ∀ i, (Execution.ofList (L ++ [.endCtx 1 ((t.atJoin C.joinAt).ctlLab),
      .tick 1 (hw.dur .stop (cellFold (hw.timingCell 0) L) (t.view .stop)) false,
      .touch 1 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) .stop
        (t.touchOf t .stop))]) dom0 dur).DomainAt 1 i 0 := by
    intro i
    refine domainAt_ofList_spawn0 hdom1 (fun e he => ?_) i
    rcases List.mem_append.mp he with h | h
    · exact sjForm_props1 (hL e h)
    · have htail : SjTailForm e := by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hw.timingCell 0,
            hw.touch (cellFold (hw.timingCell 0) L) .stop (t.touchOf t .stop),
            rfl⟩)))))))
      exact sjTailForm_props1 htail
  have huarch1 : (Execution.ofList (L ++ [.endCtx 1 ((t.atJoin C.joinAt).ctlLab),
      .tick 1 (hw.dur .stop (cellFold (hw.timingCell 0) L) (t.view .stop)) false,
      .touch 1 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) .stop
        (t.touchOf t .stop))]) dom0 dur).uarchAt (L.length + 1) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.endCtx 1 ((t.atJoin C.joinAt).ctlLab),
        .tick 1 (hw.dur .stop (cellFold (hw.timingCell 0) L) (t.view .stop)) false,
        .touch 1 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) .stop
          (t.touchOf t .stop))]) 1 (hw.timingCell 0)
    rw [h1]
    exact cellFold_append_single_none rfl
  have huarch2 : (Execution.ofList (L ++ [.endCtx 1 ((t.atJoin C.joinAt).ctlLab),
      .tick 1 (hw.dur .stop (cellFold (hw.timingCell 0) L) (t.view .stop)) false,
      .touch 1 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) .stop
        (t.touchOf t .stop))]) dom0 dur).uarchAt (L.length + 2) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h2 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.endCtx 1 ((t.atJoin C.joinAt).ctlLab),
        .tick 1 (hw.dur .stop (cellFold (hw.timingCell 0) L) (t.view .stop)) false,
        .touch 1 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) .stop
          (t.touchOf t .stop))]) 2 (hw.timingCell 0)
    rw [h2]
    exact cellFold_append_none (mid := [.endCtx 1 ((t.atJoin C.joinAt).ctlLab),
      .tick 1 (hw.dur .stop (cellFold (hw.timingCell 0) L) (t.view .stop)) false])
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | h2
        · rfl
        · rw [List.mem_singleton] at h2
          subst h2
          rfl)
  have htail : StopTail (Execution.ofList (L ++ [.endCtx 1 ((t.atJoin C.joinAt).ctlLab),
      .tick 1 (hw.dur .stop (cellFold (hw.timingCell 0) L) (t.view .stop)) false,
      .touch 1 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) .stop
        (t.touchOf t .stop))]) dom0 dur) hw 1 0 t
      [(L.length + 1, .tick 1 (hw.dur .stop (cellFold (hw.timingCell 0) L)
          (t.view .stop)) false),
        (L.length + 2, .touch 1 (hw.timingCell 0) (hw.touch
          (cellFold (hw.timingCell 0) L) .stop (t.touchOf t .stop)))] := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine Or.inr (Or.inl ?_)
        rw [huarch1]
      · refine Or.inr (Or.inr ?_)
        rw [huarch2]
    · intro p hp q hq hp1 hq2
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · rfl
      · obtain ⟨d, rd, hh⟩ := hq2
        cases hh
      · obtain ⟨d, rd, hh⟩ := hp1
        cases hh
      · rfl
    · intro p hp q hq hp1 hq2
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · obtain ⟨cell, w, hh⟩ := hp1
        cases hh
      · obtain ⟨cell, w, hh⟩ := hp1
        cases hh
      · obtain ⟨cell, w, hh⟩ := hq2
        cases hh
      · rfl
  exact Thread.stop 0 hown hins (hdomZ _) htail

/-- From a control standing at the stop owing nothing, the end alone extends
    the thread by one event. -/
theorem sj1_thread_append_stop1 {C : Code} (hF : SjInstrTableF C)
    {dom0 : Ctx → Nat} (hdom1 : dom0 1 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, SjBEventForm qlab e)
    {hw : Hw} {t : TCtl} {shp : Nat} (ht : SjBInv1 t) :
    Thread (Execution.ofList (L ++ [.endCtx 1 ((t.atJoin C.joinAt).ctlLab)]) dom0 dur) C hw 1 t
      (idxList L.length [.endCtx 1 ((t.atJoin C.joinAt).ctlLab)]) := by
  have hown : t.owed = none := ht.2.2.2.2.2.2.2.2.2
  have hpc8 : t.pc = 11 := ht.2.2.2.2.2.2.2.2.1
  have hins : C.instr t.pc = some .stop := by
    rw [hpc8]
    exact sj_instr8 hF
  have hdomZ : ∀ i, (Execution.ofList (L ++ [.endCtx 1 ((t.atJoin C.joinAt).ctlLab)]) dom0 dur).DomainAt 1 i 0 := by
    intro i
    refine domainAt_ofList_spawn0 hdom1 (fun e he => ?_) i
    rcases List.mem_append.mp he with h | h
    · exact sjForm_props1 (hL e h)
    · have htail : SjTailForm e := by
        simp only [List.mem_singleton] at h
        subst h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨((t.atJoin C.joinAt).ctlLab), rfl⟩)))
      exact sjTailForm_props1 htail
  have htail : StopTail (Execution.ofList (L ++ [.endCtx 1 ((t.atJoin C.joinAt).ctlLab)]) dom0 dur) hw 1 0 t [] := by
    exact ⟨fun p hp => (List.not_mem_nil hp).elim, fun p hp => (List.not_mem_nil hp).elim,
    fun p hp => (List.not_mem_nil hp).elim⟩
  exact Thread.stop 0 hown hins (hdomZ _) htail

end Gabbro.Core.Goal.M1.Spawn5
