module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemStepsExistA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Continuation over machine A for `p_mem` (assignment K3-W2b): from every reached
  state context `0` reaches the send within at most seven further steps (the
  constants, allocation, store, load and addition ahead of it; the jump back to
  the send at the tail address), with no crash, fault or register fault in
  between.
-/


/-- An all-acting event list contains no crash. -/
theorem mem_act_not_env_crash {es : List (Option CEv)}
    (h : ∀ e ∈ es, ∃ c r v d cell w rd, e = some (.act c r v d cell w rd)) :
    some (.env .crash) ∉ es := by
  intro hh
  obtain ⟨c, r, v, d, cell, w, rd, he⟩ := h _ hh
  cases he

/-- An all-acting event list contains no fault. -/
theorem mem_act_not_env_fault {es : List (Option CEv)}
    (h : ∀ e ∈ es, ∃ c r v d cell w rd, e = some (.act c r v d cell w rd)) :
    ∀ l v, some (.env (.fault l v)) ∉ es := by
  intro l v hh
  obtain ⟨c, r, v', d, cell, w, rd, he⟩ := h _ hh
  cases he

/-- An all-acting event list contains no glitch. -/
theorem mem_act_not_glitch {es : List (Option CEv)}
    (h : ∀ e ∈ es, ∃ c r v d cell w rd, e = some (.act c r v d cell w rd)) :
    ∀ c pc r v cap, some (.glitch c pc r v cap) ∉ es := by
  intro c pc r v cap hh
  obtain ⟨c', r', v', d, cell, w, rd, he⟩ := h _ hh
  cases he

/-- Continuation over A for `p_mem`. -/
theorem k3m1_memFam_continues {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) : M.Continues txt h := by
  obtain ⟨hf, -⟩ := F.rowsFF h hrows
  intro es u c hr hstarted _ _ _
  have hinv : MemInv base u := (a_class_mem F hf hcpu (memInv_init F) hr).1
  have hc0 : c = 0 := mem_ctx_eq_zero hinv hstarted
  subst hc0
  obtain (hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc) := hinv.2.1
  · obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
      const0_step_mem F hf hcpu hinv hpc
    obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2, -⟩ :=
      alloc_step_mem F hf hcpu hinv1 hpc1
    have hshape : joinLabel (((v1.ctl 0).atJoin (M.code txt)).lab 0)
        (((v1.ctl 0).atJoin (M.code txt)).ctlLab) = 0 := by
      have hajs := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := v1.ctl 0)
      have hlab0 : ((v1.ctl 0).atJoin (M.code txt)).lab 0 = 0 := by
        rw [hajs.2.2.1 0]
        exact hinv1.2.2.2.1.1 0
      have hctl0 : ((v1.ctl 0).atJoin (M.code txt)).ctlLab = 0 :=
        memCtlLab_eq_zero (memCtlInv_atJoin hinv1.2.2.2.1 (M.code txt)).2.2.2.2.2.1
      rw [hlab0, hctl0]
      exact joinLabel_zero_zero
    rw [hshape] at hstep2
    rcases branch_step_mem F hf hcpu hinv2 hpc2 with
      ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩ |
      ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩
    · 
      obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
        const2_step_mem F hf hcpu hinv25 hpc25
      obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
        const4_step_mem F hf hcpu hinv3 hpc3
      obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
        store_step_mem F hf hcpu hinv4 hpc4
      obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
        load_step_mem F hf hcpu hinv5 hpc5
      obtain ⟨d7, cell7, w7, v7, hstep7, hinv7, hpc7⟩ :=
        arith_step_mem F hf hcpu hinv6 hpc6
      obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
        send_step_mem F hf hcpu hinv7 hpc7
      refine Or.inr ⟨[
        some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
          (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))) d2 cell2 w2 false),
        some (.act 0 none false d25 cell25 w25 false),
        some (.act 0 none false d3 cell3 w3 false),
        some (.act 0 none false d4 cell4 w4 false),
        some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
          (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
        some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
          (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false),
        some (.act 0 none false d7 cell7 w7 false)], v7,
        .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
        ReachesBy.cons _ hstep1
          (ReachesBy.cons _ hstep2
          (ReachesBy.cons _ hstep25
          (ReachesBy.cons _ hstep3
          (ReachesBy.cons _ hstep4
          (ReachesBy.cons _ hstep5
          (ReachesBy.cons _ hstep6
          (ReachesBy.cons _ hstep7 (ReachesBy.refl v7)))))))), ?_, ?_, ?_, hstep8, rfl, True.intro⟩
      exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · 
      obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
        jumpFail_step_mem F hf hcpu hinv25 hpc25
      obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
        send_step_mem F hf hcpu hinv3 hpc3
      refine Or.inr ⟨[
        some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
          (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))) d2 cell2 w2 false),
        some (.act 0 none false d25 cell25 w25 false),
        some (.act 0 none false d3 cell3 w3 false)], v3,
        .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
        ReachesBy.cons _ hstep1
          (ReachesBy.cons _ hstep2
          (ReachesBy.cons _ hstep25
          (ReachesBy.cons _ hstep3 (ReachesBy.refl v3)))), ?_, ?_, ?_, hstep8, rfl, True.intro⟩
      exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
  · obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2, -⟩ :=
      alloc_step_mem F hf hcpu hinv hpc
    have hshape : joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
        (((u.ctl 0).atJoin (M.code txt)).ctlLab) = 0 := by
      have hajs := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
      have hlab0 : ((u.ctl 0).atJoin (M.code txt)).lab 0 = 0 := by
        rw [hajs.2.2.1 0]
        exact hinv.2.2.2.1.1 0
      have hctl0 : ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 :=
        memCtlLab_eq_zero (memCtlInv_atJoin hinv.2.2.2.1 (M.code txt)).2.2.2.2.2.1
      rw [hlab0, hctl0]
      exact joinLabel_zero_zero
    rw [hshape] at hstep2
    rcases branch_step_mem F hf hcpu hinv2 hpc2 with
      ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩ |
      ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩
    · 
      obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
        const2_step_mem F hf hcpu hinv25 hpc25
      obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
        const4_step_mem F hf hcpu hinv3 hpc3
      obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
        store_step_mem F hf hcpu hinv4 hpc4
      obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
        load_step_mem F hf hcpu hinv5 hpc5
      obtain ⟨d7, cell7, w7, v7, hstep7, hinv7, hpc7⟩ :=
        arith_step_mem F hf hcpu hinv6 hpc6
      obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
        send_step_mem F hf hcpu hinv7 hpc7
      refine Or.inr ⟨[
        some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
          (visibleTo u.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))) d2 cell2 w2 false),
        some (.act 0 none false d25 cell25 w25 false),
        some (.act 0 none false d3 cell3 w3 false),
        some (.act 0 none false d4 cell4 w4 false),
        some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
          (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
        some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
          (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false),
        some (.act 0 none false d7 cell7 w7 false)], v7,
        .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
        ReachesBy.cons _ hstep2
          (ReachesBy.cons _ hstep25
          (ReachesBy.cons _ hstep3
          (ReachesBy.cons _ hstep4
          (ReachesBy.cons _ hstep5
          (ReachesBy.cons _ hstep6
          (ReachesBy.cons _ hstep7 (ReachesBy.refl v7))))))), ?_, ?_, ?_, hstep8, rfl, True.intro⟩
      exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · 
      obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
        jumpFail_step_mem F hf hcpu hinv25 hpc25
      obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
        send_step_mem F hf hcpu hinv3 hpc3
      refine Or.inr ⟨[
        some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
          (visibleTo u.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))) d2 cell2 w2 false),
        some (.act 0 none false d25 cell25 w25 false),
        some (.act 0 none false d3 cell3 w3 false)], v3,
        .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
        ReachesBy.cons _ hstep2
          (ReachesBy.cons _ hstep25
          (ReachesBy.cons _ hstep3 (ReachesBy.refl v3))), ?_, ?_, ?_, hstep8, rfl, True.intro⟩
      exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
  · rcases branch_step_mem F hf hcpu hinv hpc with
      ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩ |
      ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩
    · 
      obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
        const2_step_mem F hf hcpu hinv25 hpc25
      obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
        const4_step_mem F hf hcpu hinv3 hpc3
      obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
        store_step_mem F hf hcpu hinv4 hpc4
      obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
        load_step_mem F hf hcpu hinv5 hpc5
      obtain ⟨d7, cell7, w7, v7, hstep7, hinv7, hpc7⟩ :=
        arith_step_mem F hf hcpu hinv6 hpc6
      obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
        send_step_mem F hf hcpu hinv7 hpc7
      refine Or.inr ⟨[
        some (.act 0 none false d25 cell25 w25 false),
        some (.act 0 none false d3 cell3 w3 false),
        some (.act 0 none false d4 cell4 w4 false),
        some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
          (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
        some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
          (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false),
        some (.act 0 none false d7 cell7 w7 false)], v7,
        .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
        ReachesBy.cons _ hstep25
          (ReachesBy.cons _ hstep3
          (ReachesBy.cons _ hstep4
          (ReachesBy.cons _ hstep5
          (ReachesBy.cons _ hstep6
          (ReachesBy.cons _ hstep7 (ReachesBy.refl v7)))))), ?_, ?_, ?_, hstep8, rfl, True.intro⟩
      exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · 
      obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
        jumpFail_step_mem F hf hcpu hinv25 hpc25
      obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
        send_step_mem F hf hcpu hinv3 hpc3
      refine Or.inr ⟨[
        some (.act 0 none false d25 cell25 w25 false),
        some (.act 0 none false d3 cell3 w3 false)], v3,
        .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
        ReachesBy.cons _ hstep25 (ReachesBy.cons _ hstep3 (ReachesBy.refl v3)), ?_, ?_, ?_, hstep8, rfl, True.intro⟩
      exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
      exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
  · obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
      jumpFail_step_mem F hf hcpu hinv hpc
    obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
      send_step_mem F hf hcpu hinv3 hpc3
    refine Or.inr ⟨[
      some (.act 0 none false d3 cell3 w3 false)], v3,
      .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
      ReachesBy.cons _ hstep3 (ReachesBy.refl v3), ?_, ?_, ?_, hstep8, rfl, True.intro⟩
    exact mem_act_not_env_crash (fun e he => by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨0, _, _, _, _, _, _, rfl⟩)
    exact mem_act_not_env_fault (fun e he => by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨0, _, _, _, _, _, _, rfl⟩)
    exact mem_act_not_glitch (fun e he => by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨0, _, _, _, _, _, _, rfl⟩)
  · obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
      const2_step_mem F hf hcpu hinv hpc
    obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
      const4_step_mem F hf hcpu hinv3 hpc3
    obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
      store_step_mem F hf hcpu hinv4 hpc4
    obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
      load_step_mem F hf hcpu hinv5 hpc5
    obtain ⟨d7, cell7, w7, v7, hstep7, hinv7, hpc7⟩ :=
      arith_step_mem F hf hcpu hinv6 hpc6
    obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
      send_step_mem F hf hcpu hinv7 hpc7
    refine Or.inr ⟨[some (.act 0 none false d3 cell3 w3 false),
        some (.act 0 none false d4 cell4 w4 false),
        some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
          (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
        some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
          (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false),
        some (.act 0 none false d7 cell7 w7 false)], v7,
      .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
      ReachesBy.cons _ hstep3 (ReachesBy.cons _ hstep4 (ReachesBy.cons _ hstep5
        (ReachesBy.cons _ hstep6 (ReachesBy.cons _ hstep7 (ReachesBy.refl v7))))),
      ?_, ?_, ?_, hstep8, rfl, True.intro⟩
    · exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
  · obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
      const4_step_mem F hf hcpu hinv hpc
    obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
      store_step_mem F hf hcpu hinv4 hpc4
    obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
      load_step_mem F hf hcpu hinv5 hpc5
    obtain ⟨d7, cell7, w7, v7, hstep7, hinv7, hpc7⟩ :=
      arith_step_mem F hf hcpu hinv6 hpc6
    obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
      send_step_mem F hf hcpu hinv7 hpc7
    refine Or.inr ⟨[some (.act 0 none false d4 cell4 w4 false),
        some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
          (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
        some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
          (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false),
        some (.act 0 none false d7 cell7 w7 false)], v7,
      .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
      ReachesBy.cons _ hstep4 (ReachesBy.cons _ hstep5 (ReachesBy.cons _ hstep6
        (ReachesBy.cons _ hstep7 (ReachesBy.refl v7)))), ?_, ?_, ?_, hstep8, rfl,
      True.intro⟩
    · exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
  · obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
      store_step_mem F hf hcpu hinv hpc
    obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
      load_step_mem F hf hcpu hinv5 hpc5
    obtain ⟨d7, cell7, w7, v7, hstep7, hinv7, hpc7⟩ :=
      arith_step_mem F hf hcpu hinv6 hpc6
    obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
      send_step_mem F hf hcpu hinv7 hpc7
    refine Or.inr ⟨[some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
          (visibleTo u.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
        some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
          (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false),
        some (.act 0 none false d7 cell7 w7 false)], v7,
      .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
      ReachesBy.cons _ hstep5 (ReachesBy.cons _ hstep6 (ReachesBy.cons _ hstep7
        (ReachesBy.refl v7))), ?_, ?_, ?_, hstep8, rfl, True.intro⟩
    · exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
  · obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
      load_step_mem F hf hcpu hinv hpc
    obtain ⟨d7, cell7, w7, v7, hstep7, hinv7, hpc7⟩ :=
      arith_step_mem F hf hcpu hinv6 hpc6
    obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
      send_step_mem F hf hcpu hinv7 hpc7
    refine Or.inr ⟨[some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
          (visibleTo u.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false),
        some (.act 0 none false d7 cell7 w7 false)], v7,
      .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
      ReachesBy.cons _ hstep6 (ReachesBy.cons _ hstep7 (ReachesBy.refl v7)), ?_, ?_,
      ?_, hstep8, rfl, True.intro⟩
    · exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact ⟨0, _, _, _, _, _, _, rfl⟩)
  · obtain ⟨d7, cell7, w7, v7, hstep7, hinv7, hpc7⟩ :=
      arith_step_mem F hf hcpu hinv hpc
    obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
      send_step_mem F hf hcpu hinv7 hpc7
    refine Or.inr ⟨[some (.act 0 none false d7 cell7 w7 false)], v7,
      .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
      ReachesBy.cons _ hstep7 (ReachesBy.refl v7), ?_, ?_, ?_, hstep8, rfl,
      True.intro⟩
    · exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨0, _, _, _, _, _, _, rfl⟩)
  · obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
      send_step_mem F hf hcpu hinv hpc
    refine Or.inr ⟨[], u, .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8,
      false, v8, ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
      fun _ _ _ _ _ => List.not_mem_nil, hstep8, rfl, True.intro⟩
  · obtain ⟨d9, cell9, w9, v9, hstep9, hinv9, hpc9⟩ :=
      jump_step_mem F hf hcpu hinv hpc
    obtain ⟨d8, cell8, w8, v8, hstep8, -, -⟩ :=
      send_step_mem F hf hcpu hinv9 hpc9
    refine Or.inr ⟨[some (.act 0 none false d9 cell9 w9 false)], v9,
      .send 0 ⟨512, 0, 512⟩ 0 false none, true, d8, cell8, w8, false, v8,
      ReachesBy.cons _ hstep9 (ReachesBy.refl v9), ?_, ?_, ?_, hstep8, rfl,
      True.intro⟩
    · exact mem_act_not_env_crash (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_env_fault (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨0, _, _, _, _, _, _, rfl⟩)
    · exact mem_act_not_glitch (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨0, _, _, _, _, _, _, rfl⟩)

/-- Continuation over A at `p_mem`, for a model elaborating by `elaborateText`. -/
theorem k3m1_mem_continues {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → h.cpuFaults = false → M.Continues p_mem h :=
  fun h hrows hcpu => k3m1_memFam_continues (memFacts_p_mem hE) hrows hcpu

end Gabbro.Core.Goal.M1.Inout
