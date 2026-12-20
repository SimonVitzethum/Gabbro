module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.GenActA
public import Core.Trusted.Proofs.K3.M1.Conc.Session2.Rows
public import Core.Trusted.Proofs.K3.M1.Conc.Session.StepsExistA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification and acting steps of the generalised session body over
  machine A (assignment K3-W5 r4): from an invariant state a step is the ask
  or the first send at the head, a take, payload read, send or jump of the
  loop, an environment receive, crash or write-back, a transient run at a body
  address, or noise; the invariant is preserved. The acting steps exist from
  every invariant state at their address (the ask and the first send by the
  parameter), with the invariant kept.
-/

/-- Step classification for the generalised session body over machine A. -/
theorem cstep_sessGen_class {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv outFirst base u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code txt) (M.decl txt) h u e v) :
    SessGenInv outFirst base v ∧ SessGenEvForm outFirst base u e ∧
    (∀ st ∈ CEv.emit e, Session.AllowedStepSess st) := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
  have hctlInvFull : Session.SessCtlInv (u.ctl 0) := hctlInv
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := sessGen_ctx_eq_zero hu0 hstarted
    subst hc0
    exact cstep_sessGen_act F hf hc hu0 hout hstarted hended hinstr hexec
  | env houtStep =>
    rcases outsideStep_sessGen_class F hf href houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      have href2 : SessGenRefInv outFirst (Step.apply u.ref (.recv 0 m)) :=
        sessGenRefInv_recv href hl hp
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, ?_, ?_, ?_, ?_, hsendCorr⟩, ?_,
        allowed_emit_sessGen (outFirst := outFirst) (u := u) ?_⟩
      · intro hbase
        have hb := hbaseCorr hbase
        exact ⟨by
          show (Step.apply u.ref (.recv 0 m)).askedBy = []
          exact hb.1, by
          show (Step.apply u.ref (.recv 0 m)).asked = []
          exact hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
      · intro hle
        exact haftInv hle
      · have hlen : (Step.apply u.ref (.recv 0 m)).received.length =
            u.ref.received.length + 1 := by
          simp only [Step.apply, List.length_append, List.length_cons, List.length_nil]
        show (u.ctl 0).taken 1 ≤ (Step.apply u.ref (.recv 0 m)).received.length
        omega
      · intro m' hm'
        exact List.mem_append_left _ (hmsgMem m' hm')
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))))))
    · have href2 : SessGenRefInv outFirst (Step.apply u.ref .crash) :=
        sessGenRefInv_crash href
      have hctlInit : ∀ c, Session.SessCtlZeroInv (Ctl.init (M.code txt) c) :=
        fun c => Session.sessCtlZeroInv_init
      refine ⟨⟨href2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
        allowed_emit_sessGen (outFirst := outFirst) (u := u) ?_⟩
      · refine Or.inl ?_
        show (Ctl.init (M.code txt) 0).pc = base
        simp only [Ctl.init, F.entryEq 0]
      · intro c _
        refine ⟨?_, hctlInit c⟩
        show (Ctl.init (M.code txt) c).pc = base
        simp only [Ctl.init, F.entryEq c]
      · refine ⟨fun r _ => rfl, pow_pos (show (0 : Nat) < 2 by omega) 64, fun _ => rfl,
          fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun r _ => rfl,
          ?_, fun r _ => rfl⟩
        intro m hm
        change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
        simp only [Ctl.init] at hm
        cases hm
      · intro _
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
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
        rcases hbad with (hbad | hbad) | ⟨-, hbad⟩
        · change (Ctl.init (M.code txt) 0).pc = base + 3 at hbad
          omega
        · change (Ctl.init (M.code txt) 0).pc = base + 4 at hbad
          omega
        · change (Ctl.init (M.code txt) 0).pc = base at hbad
          rfl
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · have href2 : SessGenRefInv outFirst (Step.apply u.ref (.writeBack l)) :=
        sessGenRefInv_writeBack href l
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, ?_, ?_, hsendCorr⟩,
        ?_, allowed_emit_sessGen (outFirst := outFirst) (u := u) ?_⟩
      · exact htakenLe
      · exact hmsgMem
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨l, rfl⟩))))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨l, rfl⟩))))))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := sessGen_ctx_eq_zero hu0 hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, htakenLe, hmsgMem,
      hsendCorr⟩, ?_, allowed_emit_sessGen (outFirst := outFirst) (u := u) ?_⟩
    · exact sessGenRefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcInv⟩)))))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcInv⟩)))))))))
  | noise htouches =>
    refine ⟨hu0, ?_, allowed_emit_sessGen (outFirst := outFirst) (u := u) ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨_, _, rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨_, _, rfl⟩)))))))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Reachable-state classification for the generalised session body over
    machine A. -/
theorem a_class_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, SessGenInv outFirst base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    SessGenInv outFirst base u ∧ (∀ e ∈ es, ∃ s, SessGenEvForm outFirst base s e) ∧
    (∀ st ∈ emitted CEv.emit es, Session.AllowedStepSess st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_sessGen_class F hf hc hs hstep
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

/-- Reachable-state classification at `p_sessC` under hardware satisfying its
    rows, for a model elaborating by `elaborateText`. -/
theorem a_class_pSessC {M : CodeModel} {base : Nat} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessC h) {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (M.step p_sessC h) (M.init p_sessC) es u) :
    SessOutInv base u ∧ (∀ e ∈ es, ∃ s, SessOutEvForm base s e) ∧
    (∀ st ∈ emitted CEv.emit es, Session.AllowedStepSess st) := by
  have F := sessGenFacts_p_sessC hE
  obtain ⟨hf, hc⟩ := pSessC_rowsHold_faultfree hE hr
  exact a_class_sessGen F hf hc (sessGenInv_init F) hreach

/-- The acting step at an instruction, from its execution, in a generalised
    invariant state. -/
theorem act_step_of_exec_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv outFirst base u) {ins : Instr} {r : Option Step} {l : Ctl}
    (hinstr : (M.code txt).instr (u.ctl 0).pc = some ins)
    (hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
      (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
      u.wallTimeline ins r l) :
    ∃ v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 r (visibleTo u.ref r)
        (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
        (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) ins (touchOf (u.ctl 0) l ins))
        ins.readsArrival)) v ∧ SessGenInv outFirst base v ∧ (v.ctl 0).pc = l.pc := by
  have hstarted0 : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hstep : CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 r (visibleTo u.ref r)
        (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
        (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) ins (touchOf (u.ctl 0) l ins))
        ins.readsArrival))
      ⟨Step.apply (applyOpt u.ref r)
          (.tick 0 (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) ins)) ins.readsArrival),
        upd u.ctl 0 l,
        upd u.uarch (h.timingCell (u.ref.dom 0))
          (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) ins (touchOf (u.ctl 0) l ins)),
        u.timeline ++ [(0, (applyOpt u.ref r).dom 0,
          h.dur ins (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) ins))]⟩ :=
    CStep.act (not_codeFinal_sessGen F hu) (F.outsideF 0) hstarted0 (hu.1.2.1 0) hinstr hexec
  refine ⟨_, hstep, (cstep_sessGen_class F hf hc hu hstep).1, rfl⟩

/-- The register and label facts of an invariant control at the join, for the
    generalised invariant. -/
theorem sessGenAtJoinFacts {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool} {u : CSys}
    (hu : SessGenInv outFirst base u) :
    ((u.ctl 0).atJoin (M.code txt)).reg 0 = 0 ∧
    ((u.ctl 0).atJoin (M.code txt)).lab 0 = 0 ∧
    ((u.ctl 0).atJoin (M.code txt)).lab 2 = 0 ∧
    ((u.ctl 0).atJoin (M.code txt)).rel 2 = false ∧
    ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 ∧
    ((u.ctl 0).pc = base ∨ (u.ctl 0).pc = base + 1 ∨ (u.ctl 0).pc = base + 2 ∨
      (u.ctl 0).pc = base + 3 ∨ (u.ctl 0).pc = base + 4) := by
  have hpcInv := hu.2.1
  obtain ⟨-, -, -, hctlInv, -, -, -, -, -⟩ := hu
  obtain ⟨hregInv, -, hlabInv, hrelInv, -, -, -, hctlInv0, -, -, -⟩ := hctlInv
  have haj := ctl_atJoin_fields hctlInv0 (M.code txt)
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ hpcInv))))
  · rw [haj.2.1 0]
    exact hregInv 0 (fun h => Nat.succ_ne_zero 1 h.symm)
  · rw [haj.2.2.1 0]
    exact hlabInv 0
  · rw [haj.2.2.1 2]
    exact hlabInv 2
  · rw [haj.2.2.2.1 2]
    exact hrelInv 2
  · simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]

/-- The ask step of the session body from the head address `1`, with the ask
    first. -/
theorem ask_step_sessGen {M : CodeModel} {txt : String} {base : Nat}
    (F : SessGenFacts false base M txt) {h : Hw} {u : CSys} (hu : SessGenInv false base u)
    (hpc : (u.ctl 0).pc = base) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.ask 0 0)) true d cell w false)) v ∧
      SessGenInv false base v ∧ Session.SessAskFacts u v := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
  have hctlInvFull : Session.SessCtlInv (u.ctl 0) := hctlInv
  obtain ⟨hregInv, hreg2Inv, hlabInv, hrelInv, hcapInv, hcapLabInv, hmsgLabInv, hctlInv0,
    hmsgInv, hmsg1Inv, htakenInv⟩ := hctlInv
  have haj := ctl_atJoin_fields hctlInv0 (M.code txt)
  have hregA : ∀ r, ((u.ctl 0).atJoin (M.code txt)).reg r = (u.ctl 0).reg r := haj.2.1
  have hlabA : ∀ r, ((u.ctl 0).atJoin (M.code txt)).lab r = (u.ctl 0).lab r := haj.2.2.1
  have hregA0 : ((u.ctl 0).atJoin (M.code txt)).reg 0 = 0 := by
    rw [hregA 0]
    exact hregInv 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.ask 0) := by
    rw [hpc]
    exact F.instrFirst
  have hexec := @Exec.ask h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.ask 0)))
    u.wallTimeline 0
  rw [hregA0] at hexec
  have hstarted0 : u.ref.started 0 = true := by
    rw [href.1 0]
    rfl
  have hstep : CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.ask 0 0)) true
        (h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.ask 0)))
        (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.ask 0)
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next) (.ask 0))) false))
      ⟨Step.apply (applyOpt u.ref (some (.ask 0 0)))
          (.tick 0 (h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.ask 0))) false),
        upd u.ctl 0 (((u.ctl 0).atJoin (M.code txt)).next),
        upd u.uarch (h.timingCell (u.ref.dom 0))
          (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.ask 0)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next) (.ask 0))),
        u.timeline ++ [(0, (applyOpt u.ref (some (.ask 0 0))).dom 0,
          h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.ask 0)))]⟩ :=
    CStep.act (not_codeFinal_sessGen F hu0) (F.outsideF 0) hstarted0 (href.2.1 0)
      hinstr hexec
  refine ⟨_, _, _, _, hstep, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact sessGenRefInv_tick (sessGenRefInv_ask href
      ⟨(hbaseCorr hpc).2.1, (hbaseCorr hpc).1⟩) _ _ false
  · refine Or.inr (Or.inl ?_)
    show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
    rw [haj.1, hpc]
  · intro c hcne
    simp only [upd, hcne, ↓reduceIte]
    exact hpcOther c hcne
  · exact sessGenCtlInv_atJoin_next hctlInvFull (M.code txt)
  · intro hbad
    change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 4 at hbad
    rw [haj.1, hpc] at hbad
    omega
  · intro _
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · show u.ref.askedBy ++ [(0, 0)] = [(0, 0)]
      rw [(hbaseCorr hpc).1]
      rfl
    · show u.ref.asked ++ [0] = [0]
      rw [(hbaseCorr hpc).2.1]
      rfl
  · exact htakenLe
  · exact hmsgMem
  · intro hbad
    rcases hbad with (hbad | hbad) | ⟨ho3, -⟩
    · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3 at hbad
      rw [haj.1, hpc] at hbad
      omega
    · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4 at hbad
      rw [haj.1, hpc] at hbad
      omega
    · cases ho3
  · show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
    rw [haj.1, hpc]
  · rfl
  · show ((u.ctl 0).atJoin (M.code txt)).reg 0 = 0
    exact hregA0
  · show ((u.ctl 0).atJoin (M.code txt)).msg 1 = (u.ctl 0).msg 1
    exact haj.2.2.2.2.2.1 1

/-- The first send step of the session body from the head address `1`, with
    the send first. -/
theorem send1_step_sessGen {M : CodeModel} {txt : String} {base : Nat}
    (F : SessGenFacts true base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv true base u) (hpc : (u.ctl 0).pc = base) :
    ∃ vv d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w false)) v ∧
      SessGenInv true base v ∧ (v.ctl 0).pc = base + 1 ∧ vv < 2 ^ 64 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.send 0 2 0 0 false none) := by
    rw [hpc]
    exact F.instrFirst
  have hexec := @Exec.send h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.send 0 2 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 2 0 0 false none))) u.wallTimeline 0 2 0 0 false none
  obtain ⟨hregA0, hlabA0, hlabA2, hrelA2, hctlLabA, -⟩ := sessGenAtJoinFacts hu
  have hreg2lt : ((u.ctl 0).atJoin (M.code txt)).reg 2 < 2 ^ 64 :=
    hu.2.2.2.1.2.1
  rw [hregA0, hlabA0, hlabA2, hrelA2, hctlLabA] at hexec
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel_zero_zero,
    authMsg] at hexec
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec_sessGen F hf hc hu hinstr hexec
  refine ⟨(u.ctl 0).reg 2, _, _, _, v, hstep, hinv, ?_, hu.2.2.2.1.2.1⟩
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
  rw [haj.1, hpc]

/-- The take step of the generalised session body from the loop head. -/
theorem take_step_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv outFirst base u) (hpc : (u.ctl 0).pc = base + 1) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w true)) v ∧
      SessGenInv outFirst base v ∧ (v.ctl 0).pc = base + 2 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.take 1 0) := by
    rw [hpc]
    exact F.instrTake
  have hexec := @Exec.take h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.take 1 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.take 1 0))) u.wallTimeline 1 0
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec_sessGen F hf hc hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [haj.1, hpc]

/-- The payload-read step of the generalised session body. -/
theorem msgPayload_step_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv outFirst base u) (hpc : (u.ctl 0).pc = base + 2) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      SessGenInv outFirst base v ∧ (v.ctl 0).pc = base + 3 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
    rw [hpc]
    exact F.instrMsg
  have hexec := @Exec.msgPayload h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.msgPayload 2 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.msgPayload 2 1))) u.wallTimeline 2 1
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec_sessGen F hf hc hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [haj.1, hpc]

/-- The loop send step of the generalised session body. -/
theorem send_step_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv outFirst base u) (hpc : (u.ctl 0).pc = base + 3) :
    ∃ vv d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w false)) v ∧
      SessGenInv outFirst base v ∧ (v.ctl 0).pc = base + 4 ∧ vv < 2 ^ 64 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.send 0 2 0 0 false none) := by
    rw [hpc]
    exact F.instrSend
  have hexec := @Exec.send h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.send 0 2 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 2 0 0 false none))) u.wallTimeline 0 2 0 0 false none
  obtain ⟨hregA0, hlabA0, hlabA2, hrelA2, hctlLabA, -⟩ := sessGenAtJoinFacts hu
  have hreg2lt : ((u.ctl 0).atJoin (M.code txt)).reg 2 < 2 ^ 64 :=
    hu.2.2.2.1.2.1
  rw [hregA0, hlabA0, hlabA2, hrelA2, hctlLabA] at hexec
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel_zero_zero,
    authMsg] at hexec
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec_sessGen F hf hc hu hinstr hexec
  refine ⟨(u.ctl 0).reg 2, _, _, _, v, hstep, hinv, ?_, hu.2.2.2.1.2.1⟩
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4
  rw [haj.1, hpc]

/-- The jump step of the generalised session body. -/
theorem jump_step_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv outFirst base u) (hpc : (u.ctl 0).pc = base + 4) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      SessGenInv outFirst base v ∧ (v.ctl 0).pc = base + 1 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.jump (base + 1)) := by
    rw [hpc]
    exact F.instrJump
  have hexec := @Exec.jump h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.jump (base + 1)) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump (base + 1)))) u.wallTimeline 5
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec_sessGen F hf hc hu hinstr hexec
  exact ⟨_, _, _, v, hstep, hinv, hpcv⟩

end Gabbro.Core.Goal.M1.Session2
