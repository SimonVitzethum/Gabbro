module

public import Core.Trusted.Proofs.K3.M1.Inout2.Occurs.MemOccursA
public import Core.Trusted.Proofs.K3.HardwareChoice

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Occurrences over machine B for `p_mem` (assignment K3-W2b), continued from
  `MemOccursA`: the allocation, store and load events occur in the B execution
  read from the same A trace.
-/

/-- NV:488 instance for `p_mem`: an allocation event occurs in B. -/
theorem k3m1_nv488_alloc {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ x i e',
      M.execsB p_mem h x ∧ x.event i = some e' ∧
      e'.ctorIdx = (Ev.alloc 0 0 512 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 3 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2, hreg82⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  have hshape : joinLabel (((v1.ctl 0).atJoin (M.code p_mem)).lab 0)
      (((v1.ctl 0).atJoin (M.code p_mem)).ctlLab) = 0 := by
    have hajs := RefAB.ctl_atJoin_fields_gen (M.code p_mem) (l := v1.ctl 0)
    have hlab0 : ((v1.ctl 0).atJoin (M.code p_mem)).lab 0 = 0 := by
      rw [hajs.2.2.1 0]
      exact hinv1.2.2.2.1.1 0
    have hctl0 : ((v1.ctl 0).atJoin (M.code p_mem)).ctlLab = 0 :=
      memCtlLab_eq_zero (memCtlInv_atJoin hinv1.2.2.2.1 (M.code p_mem)).2.2.2.2.2.1
    rw [hlab0, hctl0]
    exact joinLabel_zero_zero
  rw [hshape] at hstep2
  have hr : ReachesBy (M.step p_mem h) (M.init p_mem)
      [some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
          (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
          d2 cell2 w2 false)] v2 :=
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl _))
  have hxA : M.execsA p_mem h
      (Execution.ofList (AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
            d2 cell2 w2 false)])) (M.initDom p_mem) (durableOfText p_mem)) :=
    ⟨_, _, hr, rfl⟩
  have hxB := k3m1_mem_execsAB hE h hrows _ hxA
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hf hc (memInv_init F) hr
  have hmem : AB.readStep
        (State.after (M.start p_mem) (emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false)]))
        (AB.readRun (M.start p_mem) [] (emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false)]))
        (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0) ∈
      AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
            d2 cell2 w2 false)]) := by
    have heq : emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false),
            some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
              (visibleTo v1.ref
                (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
              d2 cell2 w2 false)] =
        emitted CEv.emit [some (.act 0 none false d1 cell1 w1 false)] ++
          CEv.emit (some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2
            (fun _ => some (0, 1)) false 0))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
            d2 cell2 w2 false)) := rfl
    rw [heq, readRun_append_mem]
    exact mem_readRun_cons_mem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨h, hacc, hrows, _, i, _, hxB, hi, by simp only [AB.readStep, Ev.ctorIdx]⟩

/-- NV:488 instance for `p_mem`: a store event occurs in B. -/
theorem k3m1_nv488_store {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ x i e',
      M.execsB p_mem h x ∧ x.event i = some e' ∧
      e'.ctorIdx = (Ev.access ⟨0, 0, true⟩ ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩
        none 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 3 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2, hreg82⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  have hshape : joinLabel (((v1.ctl 0).atJoin (M.code p_mem)).lab 0)
      (((v1.ctl 0).atJoin (M.code p_mem)).ctlLab) = 0 := by
    have hajs := RefAB.ctl_atJoin_fields_gen (M.code p_mem) (l := v1.ctl 0)
    have hlab0 : ((v1.ctl 0).atJoin (M.code p_mem)).lab 0 = 0 := by
      rw [hajs.2.2.1 0]
      exact hinv1.2.2.2.1.1 0
    have hctl0 : ((v1.ctl 0).atJoin (M.code p_mem)).ctlLab = 0 :=
      memCtlLab_eq_zero (memCtlInv_atJoin hinv1.2.2.2.1 (M.code p_mem)).2.2.2.2.2.1
    rw [hlab0, hctl0]
    exact joinLabel_zero_zero
  rw [hshape] at hstep2
  obtain ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩ :=
    branchTaken_step_mem F hf hc hinv2 hpc2 hreg82
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    const2_step_mem F hf hc hinv25 hpc25
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    const4_step_mem F hf hc hinv3 hpc3
  obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
    store_step_mem F hf hc hinv4 hpc4
  have hr : ReachesBy (M.step p_mem h) (M.init p_mem)
      [some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
          (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
          d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
        some (.act 0 none false d4 cell4 w4 false),
        some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
          (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)] v5 :=
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.cons _ hstep25 (ReachesBy.cons _ hstep3
      (ReachesBy.cons _ hstep4 (ReachesBy.cons _ hstep5 (ReachesBy.refl _))))))
  have hxA : M.execsA p_mem h
      (Execution.ofList (AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
            d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
          some (.act 0 none false d4 cell4 w4 false),
          some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
            (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)]))
        (M.initDom p_mem) (durableOfText p_mem)) :=
    ⟨_, _, hr, rfl⟩
  have hxB := k3m1_mem_execsAB hE h hrows _ hxA
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hf hc (memInv_init F) hr
  have hmem : AB.readStep
        (State.after (M.start p_mem) (emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false),
            some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
              (visibleTo v1.ref
                (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
              d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
            some (.act 0 none false d4 cell4 w4 false)]))
        (AB.readRun (M.start p_mem) [] (emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false),
            some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
              (visibleTo v1.ref
                (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
              d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
            some (.act 0 none false d4 cell4 w4 false)]))
        (.access 0 hh5 ea5 au5 dd5) ∈
      AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
            d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
          some (.act 0 none false d4 cell4 w4 false),
          some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
            (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)]) := by
    have heq : emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false),
            some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
              (visibleTo v1.ref
                (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
              d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
            some (.act 0 none false d4 cell4 w4 false),
            some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
              (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)] =
        emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false),
            some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
              (visibleTo v1.ref
                (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
              d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
            some (.act 0 none false d4 cell4 w4 false)] ++
          CEv.emit (some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
            (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)) := rfl
    rw [heq, readRun_append_mem]
    exact mem_readRun_cons_mem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨h, hacc, hrows, _, i, _, hxB, hi, by simp only [AB.readStep, Ev.ctorIdx]⟩

/-- NV:488 instance for `p_mem`: a load event occurs in B. -/
theorem k3m1_nv488_load {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ x i e',
      M.execsB p_mem h x ∧ x.event i = some e' ∧
      e'.ctorIdx = (Ev.access ⟨0, 0, true⟩ ⟨0, .read, 0, .sc, 0, none, 1, 0, 0⟩
        none 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 3 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2, hreg82⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  have hshape : joinLabel (((v1.ctl 0).atJoin (M.code p_mem)).lab 0)
      (((v1.ctl 0).atJoin (M.code p_mem)).ctlLab) = 0 := by
    have hajs := RefAB.ctl_atJoin_fields_gen (M.code p_mem) (l := v1.ctl 0)
    have hlab0 : ((v1.ctl 0).atJoin (M.code p_mem)).lab 0 = 0 := by
      rw [hajs.2.2.1 0]
      exact hinv1.2.2.2.1.1 0
    have hctl0 : ((v1.ctl 0).atJoin (M.code p_mem)).ctlLab = 0 :=
      memCtlLab_eq_zero (memCtlInv_atJoin hinv1.2.2.2.1 (M.code p_mem)).2.2.2.2.2.1
    rw [hlab0, hctl0]
    exact joinLabel_zero_zero
  rw [hshape] at hstep2
  obtain ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩ :=
    branchTaken_step_mem F hf hc hinv2 hpc2 hreg82
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    const2_step_mem F hf hc hinv25 hpc25
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    const4_step_mem F hf hc hinv3 hpc3
  obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
    store_step_mem F hf hc hinv4 hpc4
  obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
    load_step_mem F hf hc hinv5 hpc5
  have hr : ReachesBy (M.step p_mem h) (M.init p_mem)
      [some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
          (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
          d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
        some (.act 0 none false d4 cell4 w4 false),
        some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
          (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
        some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
          (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false)] v6 :=
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.cons _ hstep25 (ReachesBy.cons _ hstep3
      (ReachesBy.cons _ hstep4 (ReachesBy.cons _ hstep5 (ReachesBy.cons _ hstep6
        (ReachesBy.refl _)))))))
  have hxA : M.execsA p_mem h
      (Execution.ofList (AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
            d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
          some (.act 0 none false d4 cell4 w4 false),
          some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
            (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
          some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
            (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false)]))
        (M.initDom p_mem) (durableOfText p_mem)) :=
    ⟨_, _, hr, rfl⟩
  have hxB := k3m1_mem_execsAB hE h hrows _ hxA
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hf hc (memInv_init F) hr
  have hmem : AB.readStep
        (State.after (M.start p_mem) (emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false),
            some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
              (visibleTo v1.ref
                (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
              d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
            some (.act 0 none false d4 cell4 w4 false),
            some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
              (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)]))
        (AB.readRun (M.start p_mem) [] (emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false),
            some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
              (visibleTo v1.ref
                (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
              d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
            some (.act 0 none false d4 cell4 w4 false),
            some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
              (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)]))
        (.access 0 hh6 ea6 au6 dd6) ∈
      AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
            d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
          some (.act 0 none false d4 cell4 w4 false),
          some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
            (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
          some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
            (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false)]) := by
    have heq : emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false),
            some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
              (visibleTo v1.ref
                (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
              d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
            some (.act 0 none false d4 cell4 w4 false),
            some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
              (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
            some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
              (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false)] =
        emitted CEv.emit
          [some (.act 0 none false d1 cell1 w1 false),
            some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
              (visibleTo v1.ref
                (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
              d2 cell2 w2 false),
            some (.act 0 none false d25 cell25 w25 false),
            some (.act 0 none false d3 cell3 w3 false),
            some (.act 0 none false d4 cell4 w4 false),
            some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
              (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)] ++
          CEv.emit (some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
            (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false)) := rfl
    rw [heq, readRun_append_mem]
    exact mem_readRun_cons_mem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨h, hacc, hrows, _, i, _, hxB, hi, by simp only [AB.readStep, Ev.ctorIdx]⟩


end Gabbro.Core.Goal.M1.Inout
