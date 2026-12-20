module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.RunsA
public import Core.Trusted.Proofs.K3.M1.Conc.Session.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting and environment steps of the session body over machine A (assignment K3-W5):
  the ask step at the head address `1` and the environment receive step, each from an
  invariant state, with the invariant kept and the address advancing one body line
  (the ask) or standing (the receive). These are the steps the waiting group reads.
-/

/-- The address, received-list, register and message facts of an ask step. -/
structure SessAskFacts (base : Nat) (u v : CSys) : Prop where
  pcEq : (v.ctl 0).pc = base + 1
  recEq : v.ref.received = u.ref.received
  regEq : (v.ctl 0).reg 0 = 0
  msgEq : (v.ctl 0).msg 1 = (u.ctl 0).msg 1

/-- The ask step of the session body from the head address `1`. -/
theorem ask_step_sess {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} {u : CSys} (hu : SessInv base u)
    (hpc : (u.ctl 0).pc = base) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.ask 0 0)) true d cell w false)) v ∧
      SessInv base v ∧ SessAskFacts base u v := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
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
    exact F.instrAsk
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
    CStep.act (not_codeFinal_sess F hu0) (F.outsideF 0) hstarted0 (href.2.1 0)
      hinstr hexec
  refine ⟨_, _, _, _, hstep, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact sessRefInv_tick (sessRefInv_ask href
      ⟨(hbaseCorr hpc).2.1, (hbaseCorr hpc).1⟩) _ _ false
  · refine Or.inr (Or.inl ?_)
    show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
    rw [haj.1, hpc]
  · intro c hcne
    simp only [upd, hcne, ↓reduceIte]
    exact hpcOther c hcne
  · refine ⟨fun r hr => by
      show ((u.ctl 0).atJoin (M.code txt)).reg r = 0
      rw [hregA r]; exact hregInv r hr,
      by show ((u.ctl 0).atJoin (M.code txt)).reg 2 < 2 ^ 64
         rw [hregA 2]; exact hreg2Inv,
      fun r => by show ((u.ctl 0).atJoin (M.code txt)).lab r = 0
                  rw [hlabA r]; exact hlabInv r,
      fun r => by show ((u.ctl 0).atJoin (M.code txt)).rel r = false
                  rw [haj.2.2.2.1 r]; exact hrelInv r,
      fun r => by show ((u.ctl 0).atJoin (M.code txt)).cap r = noCap
                  rw [haj.2.2.2.2.1 r]; exact hcapInv r,
      fun r => hcapLabInv r, fun r => hmsgLabInv r, haj.2.2.2.2.2.2,
      fun r hr => by show ((u.ctl 0).atJoin (M.code txt)).msg r = none
                     rw [haj.2.2.2.2.2.1 r]; exact hmsgInv r hr,
      fun m hm => hmsg1Inv m (by rw [← haj.2.2.2.2.2.1 1]; exact hm),
      fun r hr => htakenInv r hr⟩
  · intro hbad
    change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 4 at hbad
    rw [haj.1, hpc] at hbad
    omega
  · intro _
    refine ⟨?_, ?_⟩
    · show u.ref.askedBy ++ [(0, 0)] = [(0, 0)]
      rw [(hbaseCorr hpc).1]
      rfl
    · show u.ref.asked ++ [0] = [0]
      rw [(hbaseCorr hpc).2.1]
      rfl
  · exact htakenLe
  · exact hmsgMem
  · intro hbad
    rcases hbad with hbad | hbad
    · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3 at hbad
      rw [haj.1, hpc] at hbad
      omega
    · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4 at hbad
      rw [haj.1, hpc] at hbad
      omega
  · show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
    rw [haj.1, hpc]
  · rfl
  · show ((u.ctl 0).atJoin (M.code txt)).reg 0 = 0
    exact hregA0
  · show ((u.ctl 0).atJoin (M.code txt)).msg 1 = (u.ctl 0).msg 1
    exact haj.2.2.2.2.2.1 1

/-- The environment receive step of the session body. -/
theorem recv_step_sess {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (hf : h.faults = false)
    {u : CSys} (hu : SessInv base u) {m : Msg} (hl : m.label = 0)
    (hp : m.payload < 2 ^ 64) :
    ∃ v, CStep (M.code txt) (M.decl txt) h u (some (.env (.recv 0 m))) v ∧
      SessInv base v ∧ (v.ctl 0).pc = (u.ctl 0).pc := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
  have hfin : ¬ CodeFinal (M.decl txt) u ∨ Step.recv 0 m = Step.crash ∨
      ∃ c m0, Step.recv 0 m = Step.recv c m0 := by
    refine Or.inr (Or.inr ⟨0, m, rfl⟩)
  have hout : OutsideStep (M.decl txt) h h.confined h.faults h.crashes u.ref (.recv 0 m) := by
    refine ⟨?_, ?_, hp⟩
    · rw [href.1 0]
      rfl
    · show m.label = (M.decl txt).qlabel m.qid
      rw [hl, F.qlabelF]
  have hstep : CStep (M.code txt) (M.decl txt) h u (some (.env (.recv 0 m)))
      ⟨Step.apply u.ref (.recv 0 m), afterOutside (M.code txt) (.recv 0 m) u.ctl,
        u.uarch, u.timeline⟩ :=
    CStep.env hout
  refine ⟨_, hstep, ⟨sessRefInv_recv href hl hp, hpcInv, hpcOther, hctlInv, ?_, ?_, ?_, ?_,
    hsendCorr⟩, rfl⟩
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

/-- The ask step of `p_sessA` from its start state, under a fault-free hardware choice. -/
theorem ask_step_pSessA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    {u : CSys} (hu : SessInv pSessAD.length u) (hpc : (u.ctl 0).pc = pSessAD.length) :
    ∃ d cell w v, CStep (M.code p_sessA) (M.decl p_sessA) h u
      (some (.act 0 (some (.ask 0 0)) true d cell w false)) v ∧
      SessInv pSessAD.length v ∧ SessAskFacts pSessAD.length u v :=
  ask_step_sess (sessFacts_p_sessA hE) hu hpc

/-- The acting step at an instruction, from its execution. -/
theorem act_step_of_exec_sess {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessInv base u) {ins : Instr} {r : Option Step} {l : Ctl}
    (hinstr : (M.code txt).instr (u.ctl 0).pc = some ins)
    (hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
      (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
      u.wallTimeline ins r l) :
    ∃ v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 r (visibleTo u.ref r)
        (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
        (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) ins (touchOf (u.ctl 0) l ins))
        ins.readsArrival)) v ∧ SessInv base v ∧ (v.ctl 0).pc = l.pc := by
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
          h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))]⟩ :=
    CStep.act (not_codeFinal_sess F hu) (F.outsideF 0) hstarted0 (hu.1.2.1 0) hinstr hexec
  refine ⟨_, hstep, (cstep_sess_class F hf hc hu hstep).1, rfl⟩

/-- The register and label facts of an invariant control at the join. -/
theorem sessAtJoinFacts {M : CodeModel} {txt : String} {u : CSys}
    (hu : SessInv base u) :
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

/-- The take step of the session body from the loop head. -/
theorem take_step_sess {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessInv base u) (hpc : (u.ctl 0).pc = base + 1) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w true)) v ∧
      SessInv base v ∧ (v.ctl 0).pc = base + 2 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.take 1 0) := by
    rw [hpc]
    exact F.instrTake
  have hexec := @Exec.take h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.take 1 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.take 1 0))) u.wallTimeline 1 0
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec_sess F hf hc hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [haj.1, hpc]

/-- The payload-read step of the session body. -/
theorem msgPayload_step_sess {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessInv base u) (hpc : (u.ctl 0).pc = base + 2) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      SessInv base v ∧ (v.ctl 0).pc = base + 3 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
    rw [hpc]
    exact F.instrMsg
  have hexec := @Exec.msgPayload h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.msgPayload 2 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.msgPayload 2 1))) u.wallTimeline 2 1
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec_sess F hf hc hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [haj.1, hpc]

/-- The send step of the session body. -/
theorem send_step_sess {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessInv base u) (hpc : (u.ctl 0).pc = base + 3) :
    ∃ vv d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w false)) v ∧
      SessInv base v ∧ (v.ctl 0).pc = base + 4 ∧ vv < 2 ^ 64 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.send 0 2 0 0 false none) := by
    rw [hpc]
    exact F.instrSend
  have hexec := @Exec.send h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.send 0 2 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 2 0 0 false none))) u.wallTimeline 0 2 0 0 false none
  obtain ⟨hregA0, hlabA0, hlabA2, hrelA2, hctlLabA, -⟩ := sessAtJoinFacts hu
  have hreg2lt : ((u.ctl 0).atJoin (M.code txt)).reg 2 < 2 ^ 64 :=
    hu.2.2.2.1.2.1
  rw [hregA0, hlabA0, hlabA2, hrelA2, hctlLabA] at hexec
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel_zero_zero,
    authMsg] at hexec
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec_sess F hf hc hu hinstr hexec
  refine ⟨(u.ctl 0).reg 2, _, _, _, v, hstep, hinv, ?_, hu.2.2.2.1.2.1⟩
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4
  rw [haj.1, hpc]

/-- The jump step of the session body. -/
theorem jump_step_sess {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessInv base u) (hpc : (u.ctl 0).pc = base + 4) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      SessInv base v ∧ (v.ctl 0).pc = base + 1 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.jump (base + 1)) := by
    rw [hpc]
    exact F.instrJump
  have hexec := @Exec.jump h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.jump (base + 1)) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump (base + 1)))) u.wallTimeline (base + 1)
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec_sess F hf hc hu hinstr hexec
  exact ⟨_, _, _, v, hstep, hinv, hpcv⟩

/-- The ask step of `p_sessB` from its start state. -/
theorem ask_step_pSessB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    {u : CSys} (hu : SessInv pSessBD.length u) (hpc : (u.ctl 0).pc = pSessBD.length) :
    ∃ d cell w v, CStep (M.code p_sessB) (M.decl p_sessB) h u
      (some (.act 0 (some (.ask 0 0)) true d cell w false)) v ∧
      SessInv pSessBD.length v ∧ SessAskFacts pSessBD.length u v :=
  ask_step_sess (sessFacts_p_sessB hE) hu hpc

end Gabbro.Core.Goal.M1.Session
