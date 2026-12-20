module

public import Core.Trusted.Proofs.K3.Goal.FreeMem.FreeMemStepsActA
public import Core.Trusted.Proofs.K3.M1.Inout2.MemAllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification for `p_mem` over machine A (assignment K3-W2b): from an invariant
  state, an acting step is classified in `MemStepsActA.lean` and `MemActPrologA.lean`;
  an environment step is a receive at label `0`, a crash restarting every context at
  its entry with all cells freed, or a write-back; a transient run stands at a body
  address; noise changes only the timing state.
-/

/-- Step classification for `p_mem` over machine A. -/
theorem cstep_memFree_class {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInvFree base u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code txt) (M.decl txt) h u e v) :
    MemInvFree base v ∧ @MemEvForm base u e ∧ (∀ st ∈ CEv.emit e, AllowedStepMem st) := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hpcbase, hreg0, hreg2a, hreg2b, hreg3a,
    hreg3b, hreg3c, hfreed, hcellInv⟩ := hu
  have hrefFull : MemRefInv u.ref := href
  have hctlInvFull : MemCtlInvFree (u.ctl 0) := hctlInv
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := mem_ctx_eq_zero_free hu0 hstarted
    subst hc0
    exact cstep_memFree_act F hf hc hu0 hout hstarted hended hinstr hexec
  | env houtStep =>
    rcases outsideStep_mem_class F hf hrefFull houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
    · subst hc0
      refine ⟨⟨memRefInv_recv hrefFull hl hp, hpcInv, hpcOther, hctlInvFull, hpcbase,
        hreg0, hreg2a, hreg2b, hreg3a, hreg3b, hreg3c, hfreed, ?_⟩, ?_,
        allowed_emit_mem (base := base) (u := u) ?_⟩
      · exact ⟨hcellInv.1, hcellInv.2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨m, rfl, hl, hp⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨m, rfl, hl, hp⟩)))))))))
    · refine ⟨⟨memRefInv_crash hrefFull, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩, ?_, allowed_emit_mem (base := base) (u := u) ?_⟩
      · refine Or.inl ?_
        show (Ctl.init (M.code txt) 0).pc = base
        simp only [Ctl.init, F.entryEq 0]
      · intro c _
        refine ⟨?_, ctlZeroInvFree_init⟩
        show (Ctl.init (M.code txt) c).pc = base
        simp only [Ctl.init, F.entryEq c]
      · exact ⟨fun r => rfl, fun r => rfl, fun r => rfl, fun r => rfl, fun r => rfl,
          fun e he => (List.not_mem_nil he).elim, True.intro, fun r => rfl, True.intro,
          True.intro, True.intro, True.intro⟩
      · exact True.intro
      · intro hle
        change base + 1 ≤ (Ctl.init (M.code txt) 0).pc at hle
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · intro hle
        change (Ctl.init (M.code txt) 0).pc = base + 6 ∨ (Ctl.init (M.code txt) 0).pc = base + 7 ∨
          (Ctl.init (M.code txt) 0).pc = base + 8 at hle
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        rw [hpcv] at hle
        rcases hle with hle | hle | hle <;> omega
      · intro hle
        obtain ⟨hle1, -⟩ := hle
        change base + 5 ≤ (Ctl.init (M.code txt) 0).pc at hle1
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · exact True.intro
      · intro hbad
        change (Ctl.init (M.code txt) 0).pc = base + 8 at hbad
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · exact True.intro
      · intro _ l cell hl
        change (u.ref.cells l).map (fun cell => { cell with state := CellState.freed }) =
          some cell at hl
        cases hcl : u.ref.cells l with
        | none =>
          simp only [hcl, Option.map_none] at hl
          cases hl
        | some cell0 =>
          simp only [hcl, Option.map_some, Option.some_inj] at hl
          subst hl
          rfl
      · refine ⟨hcellInv.1, fun hle => ?_⟩
        change base + 2 ≤ (Ctl.init (M.code txt) 0).pc at hle
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl rfl))))))))))
    · refine ⟨⟨memRefInv_writeBack hrefFull l, hpcInv, hpcOther, hctlInvFull, hpcbase,
        hreg0, hreg2a, hreg2b, hreg3a, hreg3b, hreg3c, hfreed, ?_⟩, ?_,
        allowed_emit_mem (base := base) (u := u) ?_⟩
      · exact ⟨hcellInv.1, hcellInv.2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))))))
    · refine ⟨⟨memRefInv_drainDev hrefFull l, hpcInv, hpcOther, hctlInvFull, hpcbase,
        hreg0, hreg2a, hreg2b, hreg3a, hreg3b, hreg3c, hfreed, ?_⟩, ?_,
        allowed_emit_mem (base := base) (u := u) ?_⟩
      · refine ⟨hcellInv.1, fun hle => ?_⟩
        have hword : ∀ x, (Step.apply u.ref (.drainDev l)).word x = u.ref.word x := by
          intro x
          show (if x = l then ((u.ref.devPending.find? fun p => p.2.2.loc = l).elim
            (u.ref.word x) (fun p => p.2.2.value)) else u.ref.word x) = u.ref.word x
          rw [href.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          simp only [List.find?_nil, Option.elim_none]
          split <;> rfl
        rcases hcellInv.2 hle with hs | hf
        · obtain ⟨b, g, hcap1, hcellb, hheld, hb512, hreg8, hpcne, hw0, hw7, hr3⟩ := hs
          exact Or.inl ⟨b, g, hcap1, hcellb, hheld, hb512, hreg8, hpcne,
            fun hle2 => by rw [hword]; exact hw0 hle2,
            fun hle2 => by rw [hword]; exact hw7 hle2, hr3⟩
        · exact Or.inr hf
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨l, rfl⟩)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨l, rfl⟩)))))))))))))))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := mem_ctx_eq_zero_free hu0 hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨memRefInv_spec hrefFull 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS,
      hpcInv, hpcOther, hctlInvFull, hpcbase, hreg0, hreg2a, hreg2b, hreg3a, hreg3b,
      hreg3c, hfreed, ?_⟩, ?_, allowed_emit_mem (base := base) (u := u) ?_⟩
    · exact ⟨hcellInv.1, hcellInv.2⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS,
          dsS, rfl, ?_⟩))))))))))))
      rw [hpcEq]
      exact hpcInv
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS,
          dsS, rfl, ?_⟩))))))))))))
      rw [hpcEq]
      exact hpcInv
  | noise htouches =>
    refine ⟨hu0, ?_, allowed_emit_mem (base := base) (u := u) ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))))))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Reachable-state classification for `p_mem` from a free start. -/
theorem a_class_memFree {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, MemInvFree base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    MemInvFree base u ∧ (∀ e ∈ es, ∃ s, @MemEvForm base s e) ∧
      (∀ st ∈ emitted CEv.emit es, AllowedStepMem st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_memFree_class F hf hc hs hstep
    obtain ⟨ihinv, ihevs, ihsteps⟩ := ih hinv
    refine ⟨ihinv, ?_, ?_⟩
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨_, hev⟩
      · exact ihevs e' he'
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hst | hst
      · exact hemit st hst
      · exact ihsteps st hst

/-- A per-step predicate proved at every event of a free-start `p_mem` run holds on the
    emitted run. -/
theorem allSteps_reaches_memFree {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {P : State → Step → Prop}
    (hP : ∀ {u e v}, MemInvFree base u → CStep (M.code txt) (M.decl txt) h u e v →
      MemInvFree base v ∧ AllSteps u.ref (CEv.emit e) P) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, MemInvFree base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    MemInvFree base u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    exact ⟨hs, allSteps_nil⟩
  | cons e hstep _ ih =>
    obtain ⟨hinv, hstepP⟩ := hP hs hstep
    obtain ⟨ihinv, ihall⟩ := ih hinv
    refine ⟨ihinv, ?_⟩
    have hafter := ref_after_emit hstep
    rw [hafter] at ihall
    simp only [emitted, List.flatMap_cons]
    exact allSteps_append hstepP ihall

theorem memRefInvFree_after_emit_take {base : Nat} {u : CSys} {e : Option CEv}
    (hu : MemInvFree base u) (hev : @MemEvForm base u e) {n : Nat}
    (hn : n ≤ (CEv.emit e).length) : MemRefInv (u.ref.after ((CEv.emit e).take n)) := by
  obtain ⟨href, -, -, -, -, -, -, -, -, -, -, hfreed, hcellInv⟩ := hu
  rcases hev with ⟨d, cell, w, rfl, -⟩ | ⟨b, d, shp, cell, w, rfl, hpc, hb⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨b, g, d, cell, w, rfl, hpc, hcap⟩ | ⟨b, g, d, cell, w, rfl, hpc, hcap⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨m, rfl, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pcs, ns, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨l, rfl⟩
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 (some (.alloc 0 b 512 0 .data 0 d
        (fun _ => some (0, 1)) false shp)) false d cell w false)) =
        [.alloc 0 b 512 0 .data 0 d (fun _ => some (0, 1)) false shp, .tick 0 d false,
          .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    have halloc : MemRefInv (Step.apply u.ref (.alloc 0 b 512 0 .data 0 d
        (fun _ => some (0, 1)) false shp)) :=
      memRefInv_allocStep href hb (hfreed (Or.inr hpc))
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href
    · exact halloc
    · exact memRefInv_tick halloc 0 d false
    · exact memRefInv_tick halloc 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 (some (.access 0 ⟨b, g, true⟩
        ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) true d cell w false)) =
        [.access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d,
          .tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    have hsucc1 : ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧ b + 512 ≤ 2 ^ 64 := by
      rcases hcellInv.2 (by omega) with hs | hf
      · obtain ⟨b', g', hcap1', -, -, hb512', -, -, -, -, -⟩ := hs
        exact ⟨b', g', hcap1', hb512'⟩
      · exfalso
        rw [hcap] at hf
        cases hf.1
    obtain ⟨b', g2, hcap1p, hb512⟩ := hsucc1
    have hbb : b' = b := congrArg Cap.loc (hcap1p.symm.trans hcap)
    have hblt : b < 2 ^ 64 := by
      rw [← hbb]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega))
        hb512
    have hstore : MemRefInv (Step.apply u.ref (.access 0 ⟨b, g, true⟩
        ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) :=
      memRefInv_storeStep href hblt rfl
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href
    · exact hstore
    · exact memRefInv_tick hstore 0 d false
    · exact memRefInv_tick hstore 0 d false
  · have hemit : CEv.emit (some (.act 0 (some (.access 0 ⟨b, g, true⟩
        ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d)) true d cell w false)) =
        [.access 0 ⟨b, g, true⟩ ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d,
          .tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    have hsucc1 : ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧ b + 512 ≤ 2 ^ 64 := by
      rcases hcellInv.2 (by omega) with hs | hf
      · obtain ⟨b', g', hcap1', -, -, hb512', -, -, -, -, -⟩ := hs
        exact ⟨b', g', hcap1', hb512'⟩
      · exfalso
        rw [hcap] at hf
        cases hf.1
    obtain ⟨b', g2, hcap1p, hb512⟩ := hsucc1
    have hbb : b' = b := congrArg Cap.loc (hcap1p.symm.trans hcap)
    have hblt : b < 2 ^ 64 := by
      rw [← hbb]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega))
        hb512
    have hload : MemRefInv (Step.apply u.ref (.access 0 ⟨b, g, true⟩
        ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d)) :=
      memRefInv_loadStep href hblt (by omega) rfl
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href
    · exact hload
    · exact memRefInv_tick hload 0 d false
    · exact memRefInv_tick hload 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨512, 0, 512⟩ 0 false none))
        true d cell w false)) =
        [.send 0 ⟨512, 0, 512⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_recv href hl hp
  · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_crash href
  · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_writeBack href l
  · have hemit : CEv.emit (some (.spec 0 pcs ns cell w sc ds)) =
        [.spec 0 pcs ns cell w sc ds] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_spec href 0 pcs ns cell w sc ds
  · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact href
  · have hemit : CEv.emit (some (.act 0 (some (.allocFail 0 512 0 .data 0 d
        (fun _ => some (0, 1)) false)) false d cell w false)) =
        [.allocFail 0 512 0 .data 0 d (fun _ => some (0, 1)) false, .tick 0 d false,
          .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false

  · have hemit : CEv.emit (some (.env (.drainDev l))) = [.drainDev l] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_drainDev href l

/-- The reference invariant after any prefix of the emitted run of a free-start
    `p_mem` run. -/
theorem memRefInvFree_after_take_emitted {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, MemInvFree base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    ∀ {n : Nat}, n ≤ (emitted CEv.emit es).length →
    MemRefInv (s.ref.after ((emitted CEv.emit es).take n)) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    intro n hn
    simp only [emitted, List.flatMap_nil, List.length_nil] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    exact hs.1
  | cons e hstep _ ih =>
    intro n hn
    obtain ⟨hinv, hev, -⟩ := cstep_memFree_class F hf hc hs hstep
    simp only [emitted, List.flatMap_cons, List.length_append] at hn
    simp only [emitted, List.flatMap_cons] at ⊢
    by_cases hn1 : n ≤ (CEv.emit e).length
    · rw [mem_take_append_of_le hn1]
      exact memRefInvFree_after_emit_take hs hev hn1
    · have hn_eq : n = (CEv.emit e).length + (n - (CEv.emit e).length) := by omega
      rw [hn_eq]
      rw [mem_take_append_length_add, mem_after_append, ← ref_after_emit hstep]
      exact ih hinv (by simp only [emitted]; omega)

end Gabbro.Core.Goal.M1.Inout
