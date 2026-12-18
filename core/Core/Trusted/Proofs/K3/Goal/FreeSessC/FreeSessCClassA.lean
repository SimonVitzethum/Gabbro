module

public import Core.Trusted.Proofs.K3.Goal.FreeSessC.FreeSessCActA
public import Core.Trusted.Proofs.K3.M1.Conc.Session2.Rows
public import Core.Trusted.Proofs.K3.M1.Conc.Session.AllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification for `p_sessC` from a free start, and the two state-reading
  guarantees (ask-once, ask provenance): no ask step is ever emitted, so both
  hold by the per-event forms.
-/

/-- Step classification for the generalised session body over machine A. -/
theorem cstep_sessGenFree_class {M : CodeModel} {txt : String}
    (F : SessGenFacts true M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInvFree u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code txt) (M.decl txt) h u e v) :
    SessGenInvFree v ∧ SessGenEvFormFree u e ∧
    (∀ st ∈ CEv.emit e, AllowedStepSessCFree st) := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
  have hctlInvFull : SessCtlInvFree (u.ctl 0) := hctlInv
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := sessGen_ctx_eq_zero_free hu0 hstarted
    subst hc0
    exact cstep_sessGenFree_act F hf hc hu0 hout hstarted hended hinstr hexec
  | env houtStep =>
    rcases outsideStep_sessGen_class F hf href houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      have href2 : SessGenRefInv true (Step.apply u.ref (.recv 0 m)) :=
        sessGenRefInv_recv href hl hp
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, ?_, ?_, ?_, ?_, hsendCorr⟩, ?_,
        allowed_emit_sessGenFree (u := u) ?_⟩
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
    · have href2 : SessGenRefInv true (Step.apply u.ref .crash) :=
        sessGenRefInv_crash href
      have hctlInit : ∀ c, Inout.CtlZeroInvFree (Ctl.init (M.code txt) c) :=
        fun c => Inout.ctlZeroInvFree_init
      refine ⟨⟨href2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        allowed_emit_sessGenFree (u := u) ?_⟩
      · refine Or.inl ?_
        show (Ctl.init (M.code txt) 0).pc = 4
        simp only [Ctl.init, F.entryEq 0]
      · intro c _
        refine ⟨?_, hctlInit c⟩
        show (Ctl.init (M.code txt) c).pc = 4
        simp only [Ctl.init, F.entryEq c]
      · refine ⟨True.intro, True.intro, fun _ => rfl, fun _ => rfl, True.intro,
          fun _ => rfl, fun _ => rfl, rfl, fun r _ => rfl, ?_, fun r _ => rfl⟩
        intro m hm
        change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
        simp only [Ctl.init] at hm
        cases hm
      · intro _
        exact ⟨rfl, rfl, rfl, rfl⟩
      · intro hle
        change 5 ≤ (Ctl.init (M.code txt) 0).pc at hle
        have hpcv : (Ctl.init (M.code txt) 0).pc = 4 := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · exact Nat.zero_le _
      · intro m hm
        change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
        simp only [Ctl.init] at hm
        cases hm
      · intro hbad
        have hpcv : (Ctl.init (M.code txt) 0).pc = 4 := by
          simp only [Ctl.init, F.entryEq 0]
        rcases hbad with hbad | hbad
        · change (Ctl.init (M.code txt) 0).pc = 7 at hbad
          omega
        · change (Ctl.init (M.code txt) 0).pc = 8 at hbad
          omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · have href2 : SessGenRefInv true (Step.apply u.ref (.writeBack l)) :=
        sessGenRefInv_writeBack href l
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, ?_, ?_, hsendCorr⟩,
        ?_, allowed_emit_sessGenFree (u := u) ?_⟩
      · exact htakenLe
      · exact hmsgMem
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨l, rfl⟩)))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨l, rfl⟩)))))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := sessGen_ctx_eq_zero_free hu0 hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, htakenLe, hmsgMem,
      hsendCorr⟩, ?_, allowed_emit_sessGenFree (u := u) ?_⟩
    · exact sessGenRefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcInv⟩))))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcInv⟩))))))))
  | noise htouches =>
    refine ⟨hu0, ?_, allowed_emit_sessGenFree (u := u) ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨_, _, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨_, _, rfl⟩))))))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Reachable-state classification for the generalised session body over
    machine A. -/
theorem a_class_sessGenFree {M : CodeModel} {txt : String}
    (F : SessGenFacts true M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, SessGenInvFree s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    SessGenInvFree u ∧ (∀ e ∈ es, ∃ s, SessGenEvFormFree s e) ∧
    (∀ st ∈ emitted CEv.emit es, AllowedStepSessCFree st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_sessGenFree_class F hf hc hs hstep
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


/-- A per-step predicate proved at every event of a free-start `p_sessC` run holds
    on the emitted run. -/
theorem allSteps_reaches_sessGenFree {M : CodeModel} {txt : String}
    (F : SessGenFacts true M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {P : State → Step → Prop}
    (hP : ∀ {u e v}, SessGenInvFree u → CStep (M.code txt) (M.decl txt) h u e v →
      SessGenInvFree v ∧ AllSteps u.ref (CEv.emit e) P) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, SessGenInvFree s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    SessGenInvFree u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    exact ⟨hs, Session.allSteps_nil⟩
  | cons e hstep _ ih =>
    obtain ⟨hinv, hstepP⟩ := hP hs hstep
    obtain ⟨ihinv, ihall⟩ := ih hinv
    refine ⟨ihinv, ?_⟩
    have hafter := Session.ref_after_emit hstep
    rw [hafter] at ihall
    simp only [emitted, List.flatMap_cons]
    exact Session.allSteps_append hstepP ihall

/-- No question is asked in a free-start `p_sessC` run. -/
theorem askOnceRun_sessGenFree {M : CodeModel} {txt : String}
    (F : SessGenFacts true M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s0 : CSys} (hinit : SessGenInvFree s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) s0 es u) :
    AskOnceRun s0.ref (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_sessGenFree F hf hc
    (P := fun s r => match r with
      | .ask c q => s.askedBy.count (c, q) ≤
          s.received.countP (fun p => p.1 == c && p.2.qid == q)
      | _ => True)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_sessGenFree_class F hf hc hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨q, vv, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨q, vv, d, cell, w, rfl, -, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨q, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨q, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          (Session.allSteps_cons True.intro Session.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w true)) =
            [.tick 0 d true, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨q, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨q, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          (Session.allSteps_cons True.intro Session.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil)
    hinit hr).2
  exact hall

/-- Ask provenance in a free-start `p_sessC` run: no ask step is emitted. -/
theorem askProvenance_sessGenFree {M : CodeModel} {txt : String}
    (F : SessGenFacts true M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s0 : CSys} (hinit : SessGenInvFree s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) s0 es u) :
    AskProvenance s0.ref (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_sessGenFree F hf hc
    (P := fun s r => askProvenanceAt s r)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_sessGenFree_class F hf hc hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨q, vv, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨q, vv, d, cell, w, rfl, -, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨q, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨q, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          (Session.allSteps_cons True.intro Session.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w true)) =
            [.tick 0 d true, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨q, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨q, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          (Session.allSteps_cons True.intro Session.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil)
    hinit hr).2
  exact hall

end Gabbro.Core.Goal.M1.Session2
