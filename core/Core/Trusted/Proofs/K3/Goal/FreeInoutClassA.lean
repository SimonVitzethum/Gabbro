module

public import Core.Trusted.Proofs.K3.Goal.FreeInoutStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step and reachable-state classification for the ask-once family from a free start,
  and the two state-reading guarantees (ask-once, ask provenance) by induction on the run.
-/

/-- Step classification for the ask-once family from a free start. -/
theorem cstep_inout_class_free {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : InoutInvFree base u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code txt) (M.decl txt) h u e v) :
    InoutInvFree base v ∧ @InoutEvFormFree base u e ∧
      (∀ st ∈ CEv.emit e, AllowedStepInoutFree st) := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := inout_ctx_eq_zero_free hu0 hstarted
    subst hc0
    exact cstep_inout_act_free F hf hc hu0 hout hstarted hended hinstr hexec
  | env houtStep =>
    rcases outsideStep_inout_class_free F hf href houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
    · subst hc0
      have href2 : InoutRefInvFree (Step.apply u.ref (.recv 0 m)) :=
        inoutRefInvFree_recv href hl hp
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, ?_, ?_, ?_, ?_, hsendCorr⟩, ?_,
        allowed_emit_inout_free (base := base) (u := u) ?_⟩
      · intro hbase
        have hb := hbaseCorr hbase
        exact ⟨by
          show (Step.apply u.ref (.recv 0 m)).askedBy = []
          exact hb.1, by
          show (Step.apply u.ref (.recv 0 m)).asked = []
          exact hb.2.1, hb.2.2.1, hb.2.2.2⟩
      · intro hle
        exact haftInv hle
      · have hlen : (Step.apply u.ref (.recv 0 m)).received.length =
            u.ref.received.length + 1 := by
          simp only [Step.apply, List.length_append, List.length_cons, List.length_nil]
        show (u.ctl 0).taken 1 ≤ (Step.apply u.ref (.recv 0 m)).received.length
        omega
      · intro m' hm'
        exact List.mem_append_left _ (hmsgMem m' hm')
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))))
    · have href2 : InoutRefInvFree (Step.apply u.ref .crash) := inoutRefInvFree_crash href
      refine ⟨⟨href2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        allowed_emit_inout_free (base := base) (u := u) ?_⟩
      · refine Or.inl ?_
        show (Ctl.init (M.code txt) 0).pc = base
        simp only [Ctl.init, F.entryEq 0]
      · intro c _
        refine ⟨?_, ctlZeroInvFree_init⟩
        show (Ctl.init (M.code txt) c).pc = base
        simp only [Ctl.init, F.entryEq c]
      · refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
          fun r _ => rfl, ?_, fun r _ => rfl⟩
        intro m hm
        change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
        simp only [Ctl.init] at hm
        cases hm
      · intro _
        exact ⟨rfl, rfl, rfl, rfl⟩
      · intro hle
        change base + 1 ≤ (Ctl.init (M.code txt) 0).pc at hle
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · exact Nat.zero_le _
      · intro m hm
        change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
        simp only [Ctl.init] at hm
        cases hm
      · intro hbad
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        rcases hbad with hbad | hbad
        · change (Ctl.init (M.code txt) 0).pc = base + 3 at hbad
          omega
        · change (Ctl.init (M.code txt) 0).pc = base + 4 at hbad
          omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · have href2 : InoutRefInvFree (Step.apply u.ref (.writeBack l)) :=
        inoutRefInvFree_writeBack href l
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, ?_, ?_, hsendCorr⟩,
        ?_, allowed_emit_inout_free (base := base) (u := u) ?_⟩
      · exact htakenLe
      · exact hmsgMem
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))
    · have href2 : InoutRefInvFree (Step.apply u.ref (.drainDev l)) :=
        inoutRefInvFree_drainDev href l
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, ?_, ?_, hsendCorr⟩,
        ?_, allowed_emit_inout_free (base := base) (u := u) ?_⟩
      · exact htakenLe
      · exact hmsgMem
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨l, rfl⟩)))))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨l, rfl⟩)))))))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := inout_ctx_eq_zero_free hu0 hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, htakenLe, hmsgMem,
      hsendCorr⟩, ?_, allowed_emit_inout_free (base := base) (u := u) ?_⟩
    · exact inoutRefInvFree_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, ?_⟩))))))))
      rw [hpcEq]
      exact hpcInv
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, ?_⟩))))))))
      rw [hpcEq]
      exact hpcInv
  | noise htouches =>
    refine ⟨hu0, ?_, allowed_emit_inout_free (base := base) (u := u) ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, _, rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, _, rfl⟩)))))))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Reachable-state classification for the ask-once family from a free start. -/
theorem a_class_inout_free {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InoutInvFree base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    InoutInvFree base u ∧ (∀ e ∈ es, ∃ s, @InoutEvFormFree base s e) ∧
      (∀ st ∈ emitted CEv.emit es, AllowedStepInoutFree st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_inout_class_free F hf hc hs hstep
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

/-- A per-step predicate proved at every event of a free-start ask-once run holds on the
    emitted run. -/
theorem allSteps_reaches_inout_free {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {P : State → Step → Prop}
    (hP : ∀ {u e v}, InoutInvFree base u → CStep (M.code txt) (M.decl txt) h u e v →
      InoutInvFree base v ∧ AllSteps u.ref (CEv.emit e) P) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InoutInvFree base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    InoutInvFree base u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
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

/-- The asked question is asked at most once unanswered in a free-start ask-once run. -/
theorem askOnceRun_inout_free {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s0 : CSys} (hinit : InoutInvFree base s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) s0 es u) :
    AskOnceRun s0.ref (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_inout_free F hf hc
    (P := fun s r => match r with
      | .ask c q => s.askedBy.count (c, q) ≤
          s.received.countP (fun p => p.1 == c && p.2.qid == q)
      | _ => True)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_inout_class_free F hf hc hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨q, d, cell, w, rfl, hpc⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨q, vv, d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 q)) true d cell w false)) =
            [.ask 0 q, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        refine allSteps_cons ?_ (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
        show u.ref.askedBy.count (0, q) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == q)
        rw [(hu.2.2.2.2.1 hpc).1]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 none false d cell w true)) =
            [.tick 0 d true, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨q, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨q, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.drainDev l))) = [.drainDev l] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil)
    hinit hr).2
  exact hall

/-- Ask provenance in a free-start ask-once run. -/
theorem askProvenance_inout_free {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s0 : CSys} (hinit : InoutInvFree base s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) s0 es u) :
    AskProvenance s0.ref (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_inout_free F hf hc
    (P := fun s r => askProvenanceAt s r)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_inout_class_free F hf hc hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨q, d, cell, w, rfl, hpc⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨q, vv, d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 q)) true d cell w false)) =
            [.ask 0 q, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        refine allSteps_cons ?_ (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
        show u.ref.askedBy.count (0, q) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == q)
        rw [(hu.2.2.2.2.1 hpc).1]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 none false d cell w true)) =
            [.tick 0 d true, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨q, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨q, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.drainDev l))) = [.drainDev l] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil)
    hinit hr).2
  exact hall

end Gabbro.Core.Goal.M1.Inout
