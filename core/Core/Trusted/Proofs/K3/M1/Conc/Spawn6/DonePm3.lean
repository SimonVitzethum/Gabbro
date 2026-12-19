module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DonePm2

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn6

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal
open Gabbro.Core.Goal.M1.Spawn5

/-!
  Finished-thread appendages at `p_preempt` context `0` (assignment K3-W6 r5):
  the sends, the const chains to them, and the stop.
-/

/-- Context `c` is in domain `0` in an execution built from classified events
    of `p_preempt` followed by built tail events, when its spawns name `0`. -/
theorem pm_domainAt_append {L tail : List Ev} {dom0 : Ctx → Nat}
    {dur : Option (Nat × Nat)} {qlab : Nat → Nat} {c : Ctx} (hdomc : dom0 c = 0)
    (hprops : ∀ e, PmBEventForm qlab e → (∀ d' shp, e ≠ .switchDomain c d' shp) ∧
      (∀ c0 d', e = .spawn c0 c d' → d' = 0))
    (hpropsT : ∀ e, PmTailForm e → (∀ d' shp, e ≠ .switchDomain c d' shp) ∧
      (∀ c0 d', e = .spawn c0 c d' → d' = 0))
    (hL : ∀ e ∈ L, PmBEventForm qlab e) (htail : ∀ e ∈ tail, PmTailForm e) (i : Nat) :
    (Execution.ofList (L ++ tail) dom0 dur).DomainAt c i 0 := by
  refine domainAt_ofList_spawn0 hdomc (fun e he => ?_) i
  rcases List.mem_append.mp he with h | h
  · exact hprops e (hL e h)
  · exact hpropsT e (htail e h)

/-- The send of an invariant control at the value-`2` addresses emits the plain
    sending event carrying `2`. -/
theorem pm_emits_send2 {C : Code} {hw : Hw} {z : Execution} {t : TCtl}
    (ht : PmBInv0 t) (hpc : t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7) (i w : Nat) :
    Emits z hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i (t.atJoin C.joinAt)
      (.send 0 0 0 0 false none) (.send 0 ⟨2, 0, 2⟩ 0 false none)
      ((t.atJoin C.joinAt).next) := by
  have ht' : PmBInv0 t := ht
  obtain ⟨-, hlab, hrel, -, -, -, -, -, -, -, -⟩ := ht
  have hreg01 := pmBInv0_reg_two ht' hpc
  have hreg0 : (t.atJoin C.joinAt).reg 0 = 2 := hreg01.1
  have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hreg01.2
  have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
  have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 := pmBInv0_atJoin_ctlLab ht'
  have hem := Emits.send (x := z) (hw := hw)
    (dur := fun ins' => hw.dur ins' w (t.view ins')) (c := 0) (i := i)
    (t := t.atJoin C.joinAt) 0 0 0 0 false none none rfl
  simpa only [hreg0, hlab0, hrel0, hctlLab, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ite_false, joinLabel, Nat.or_zero, Nat.zero_or] using hem

/-- The send of an invariant control at address `6` emits the plain sending
    event carrying `0`. -/
theorem pm_emits_send6 {C : Code} {hw : Hw} {z : Execution} {t : TCtl}
    (ht : PmBInv0 t) (hpc : t.pc = 9) (i w : Nat) :
    Emits z hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i (t.atJoin C.joinAt)
      (.send 0 0 0 0 false none) (.send 0 ⟨0, 0, 0⟩ 0 false none)
      ((t.atJoin C.joinAt).next) := by
  have ht' : PmBInv0 t := ht
  obtain ⟨-, hlab, hrel, -, -, -, -, -, -, -, -⟩ := ht
  have hreg01 := pmBInv0_reg_zero ht' (by omega)
  have hreg0 : (t.atJoin C.joinAt).reg 0 = 0 := hreg01.1
  have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hreg01.2
  have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
  have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 := pmBInv0_atJoin_ctlLab ht'
  have hem := Emits.send (x := z) (hw := hw)
    (dur := fun ins' => hw.dur ins' w (t.view ins')) (c := 0) (i := i)
    (t := t.atJoin C.joinAt) 0 0 0 0 false none none rfl
  simpa only [hreg0, hlab0, hrel0, hctlLab, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ite_false, joinLabel, Nat.or_zero, Nat.zero_or] using hem

/-- From a control standing at the send at address `2` owing nothing, the send
    event alone extends the thread by one event. -/
theorem pm0_thread_append_send2_1 {C : Code} (hF : PmInstrTableF C)
    {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, PmBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : PmBInv0 t) (hpc : t.pc = 5) (h0 : t.owed = none) :
    Thread (Execution.ofList (L ++ [.send 0 ⟨2, 0, 2⟩ 0 false none]) dom0 dur)
      C hw 0 t (idxList L.length [.send 0 ⟨2, 0, 2⟩ 0 false none]) := by
  have hins : C.instr t.pc = some (.send 0 0 0 0 false none) := by
    rw [hpc]
    exact pm_instr2 hF
  exact Thread.emit 0 0 h0 hins (pm_emits_send2 ht (Or.inl hpc) L.length 0)
    (pm_domainAt_append hdom0 (fun e he => pmForm_props0 he)
      (fun e he => pmTailForm_props0 he) hL (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl rfl) _) (Thread.done _)

/-- From a control standing at the send at address `6` owing nothing, the send
    event alone extends the thread by one event. -/
theorem pm0_thread_append_send6_1 {C : Code} (hF : PmInstrTableF C)
    {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, PmBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : PmBInv0 t) (hpc : t.pc = 9) (h0 : t.owed = none) :
    Thread (Execution.ofList (L ++ [.send 0 ⟨0, 0, 0⟩ 0 false none]) dom0 dur)
      C hw 0 t (idxList L.length [.send 0 ⟨0, 0, 0⟩ 0 false none]) := by
  have hins : C.instr t.pc = some (.send 0 0 0 0 false none) := by
    rw [hpc]
    exact pm_instr6 hF
  exact Thread.emit 0 0 h0 hins (pm_emits_send6 ht hpc L.length 0)
    (pm_domainAt_append hdom0 (fun e he => pmForm_props0 he)
      (fun e he => pmTailForm_props0 he) hL (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inl rfl)) _) (Thread.done _)

/-- From a control standing at the send at address `2` owing nothing, the send
    with its tick and touch extends the thread. -/
theorem pm0_thread_append_send2 {C : Code} (hF : PmInstrTableF C)
    {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, PmBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : PmBInv0 t) (hpc : t.pc = 5) (h0 : t.owed = none) :
    ∃ tickEv touchEv,
      Thread (Execution.ofList (L ++ [.send 0 ⟨2, 0, 2⟩ 0 false none, tickEv, touchEv])
        dom0 dur) C hw 0 t
        (idxList L.length [.send 0 ⟨2, 0, 2⟩ 0 false none, tickEv, touchEv]) ∧
      tickEv = .tick 0 (hw.dur (.send 0 0 0 0 false none)
        (cellFold (hw.timingCell 0) L) (t.view (.send 0 0 0 0 false none)))
        (Instr.send 0 0 0 0 false none).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))) := by
  refine ⟨.tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
      (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
      (.send 0 0 0 0 false none)
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))), ?_, rfl, rfl⟩
  have htail : ∀ e ∈ [.send 0 ⟨2, 0, 2⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))], PmTailForm e := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))))
  have hins : C.instr t.pc = some (.send 0 0 0 0 false none) := by
    rw [hpc]
    exact pm_instr2 hF
  have huarch1 : (Execution.ofList (L ++ [.send 0 ⟨2, 0, 2⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
      (L.length + 1) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.send 0 ⟨2, 0, 2⟩ 0 false none,
        .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
          (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
          (.send 0 0 0 0 false none)
          (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) 1
      (hw.timingCell 0)
    rw [h1]
    exact cellFold_append_single_none rfl
  have huarch2 : (Execution.ofList (L ++ [.send 0 ⟨2, 0, 2⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
      (L.length + 2) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h2 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.send 0 ⟨2, 0, 2⟩ 0 false none,
        .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
          (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
          (.send 0 0 0 0 false none)
          (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) 2
      (hw.timingCell 0)
    rw [h2]
    exact cellFold_append_none (mid := [.send 0 ⟨2, 0, 2⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival])
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | h2
        · rfl
        · rw [List.mem_singleton] at h2
          subst h2
          rfl)
  have hderTouch : Thread (Execution.ofList (L ++ [.send 0 ⟨2, 0, 2⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur)
      C hw 0 { (t.atJoin C.joinAt).next with owed := some (Pending.mk (.send 0 0 0 0 false none) (t.view (.send 0 0 0 0 false none))
            (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))
            (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) }
      [(L.length + 2, .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [.send 0 ⟨2, 0, 2⟩ 0 false none,
          .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
            (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
          .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
            (.send 0 0 0 0 false none)
            (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
          (L.length + 2) (hw.timingCell 0)) (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))))] := by
    refine Thread.touch (p := Pending.mk (.send 0 0 0 0 false none)
      (t.view (.send 0 0 0 0 false none))
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) rfl rfl ?_
    exact Thread.done _
  have heqTouch : hw.touch ((Execution.ofList (L ++ [.send 0 ⟨2, 0, 2⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
      (L.length + 2) (hw.timingCell 0)) (.send 0 0 0 0 false none)
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)) =
      hw.touch (cellFold (hw.timingCell 0) L) (.send 0 0 0 0 false none)
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)) := by
    rw [huarch2]
  rw [heqTouch] at hderTouch
  refine Thread.emit 0 (cellFold (hw.timingCell 0) L) h0 hins
    (pm_emits_send2 ht (Or.inl hpc) L.length (cellFold (hw.timingCell 0) L))
    (pm_domainAt_append hdom0 (fun e he => pmForm_props0 he)
      (fun e he => pmTailForm_props0 he) hL htail _) ?_
  refine Thread.tick (p := ⟨.send 0 0 0 0 false none, t.view (.send 0 0 0 0 false none),
    t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none), hw.timingCell 0,
    cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch1 ?_
  exact hderTouch

/-- From a control standing at the send at address `6` owing nothing, the send
    with its tick and touch extends the thread. -/
theorem pm0_thread_append_send6 {C : Code} (hF : PmInstrTableF C)
    {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, PmBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : PmBInv0 t) (hpc : t.pc = 9) (h0 : t.owed = none) :
    ∃ tickEv touchEv,
      Thread (Execution.ofList (L ++ [.send 0 ⟨0, 0, 0⟩ 0 false none, tickEv, touchEv])
        dom0 dur) C hw 0 t
        (idxList L.length [.send 0 ⟨0, 0, 0⟩ 0 false none, tickEv, touchEv]) ∧
      tickEv = .tick 0 (hw.dur (.send 0 0 0 0 false none)
        (cellFold (hw.timingCell 0) L) (t.view (.send 0 0 0 0 false none)))
        (Instr.send 0 0 0 0 false none).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))) := by
  refine ⟨.tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
      (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
      (.send 0 0 0 0 false none)
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))), ?_, rfl, rfl⟩
  have htail : ∀ e ∈ [.send 0 ⟨0, 0, 0⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))], PmTailForm e := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))))
  have hins : C.instr t.pc = some (.send 0 0 0 0 false none) := by
    rw [hpc]
    exact pm_instr6 hF
  have huarch1 : (Execution.ofList (L ++ [.send 0 ⟨0, 0, 0⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
      (L.length + 1) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.send 0 ⟨0, 0, 0⟩ 0 false none,
        .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
          (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
          (.send 0 0 0 0 false none)
          (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) 1
      (hw.timingCell 0)
    rw [h1]
    exact cellFold_append_single_none rfl
  have huarch2 : (Execution.ofList (L ++ [.send 0 ⟨0, 0, 0⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
      (L.length + 2) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h2 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.send 0 ⟨0, 0, 0⟩ 0 false none,
        .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
          (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
          (.send 0 0 0 0 false none)
          (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) 2
      (hw.timingCell 0)
    rw [h2]
    exact cellFold_append_none (mid := [.send 0 ⟨0, 0, 0⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival])
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | h2
        · rfl
        · rw [List.mem_singleton] at h2
          subst h2
          rfl)
  have hderTouch : Thread (Execution.ofList (L ++ [.send 0 ⟨0, 0, 0⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur)
      C hw 0 { (t.atJoin C.joinAt).next with owed := some (Pending.mk (.send 0 0 0 0 false none) (t.view (.send 0 0 0 0 false none))
            (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))
            (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) }
      [(L.length + 2, .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [.send 0 ⟨0, 0, 0⟩ 0 false none,
          .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
            (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
          .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
            (.send 0 0 0 0 false none)
            (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
          (L.length + 2) (hw.timingCell 0)) (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))))] := by
    refine Thread.touch (p := Pending.mk (.send 0 0 0 0 false none)
      (t.view (.send 0 0 0 0 false none))
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) rfl rfl ?_
    exact Thread.done _
  have heqTouch : hw.touch ((Execution.ofList (L ++ [.send 0 ⟨0, 0, 0⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
      (L.length + 2) (hw.timingCell 0)) (.send 0 0 0 0 false none)
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)) =
      hw.touch (cellFold (hw.timingCell 0) L) (.send 0 0 0 0 false none)
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)) := by
    rw [huarch2]
  rw [heqTouch] at hderTouch
  refine Thread.emit 0 (cellFold (hw.timingCell 0) L) h0 hins
    (pm_emits_send6 ht hpc L.length (cellFold (hw.timingCell 0) L))
    (pm_domainAt_append hdom0 (fun e he => pmForm_props0 he)
      (fun e he => pmTailForm_props0 he) hL htail _) ?_
  refine Thread.tick (p := ⟨.send 0 0 0 0 false none, t.view (.send 0 0 0 0 false none),
    t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none), hw.timingCell 0,
    cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch1 ?_
  exact hderTouch

end Gabbro.Core.Goal.M1.Spawn6
