module

public import Core.Trusted.Proofs.K3.M1.Inout.SecureProbB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting steps of the ask-once family over machine A (assignment K3-W2): from every
  invariant state the instruction at context `0` executes, with the invariant kept
  and the address advancing one body line (the jump to the loop head), plus the
  environment receive and crash steps. These are the steps the occurrence witnesses
  and the continuation arguments read.
-/

/-- The acting step at an instruction, from its execution. -/
theorem act_step_of_exec {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {u : CSys} (hu : InoutInv base u) {ins : Instr} {r : Option Step} {l : Ctl}
    (hinstr : (M.code txt).instr (u.ctl 0).pc = some ins)
    (hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
      (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
      u.wallTimeline ins r l) :
    ∃ v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 r (visibleTo u.ref r)
        (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
        (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) ins (touchOf (u.ctl 0) l ins))
        ins.readsArrival)) v ∧ InoutInv base v ∧ (v.ctl 0).pc = l.pc := by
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
    CStep.act (not_codeFinal_inout F hu) (F.outsideF 0) hstarted0 (hu.1.2.1 0) hinstr hexec
  refine ⟨_, hstep, (cstep_inout_class F hf hc hstable hu hstep).1, rfl⟩

/-- The register and label facts of an invariant control at the join. -/
theorem atJoinFacts {M : CodeModel} {txt : String} {base : Nat} {u : CSys}
    (hu : InoutInv base u) :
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

/-- The ask step of the ask-once family from the head address. -/
theorem ask_step_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {u : CSys} (hu : InoutInv base u) (hpc : (u.ctl 0).pc = base) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.ask 0 0)) true d cell w false)) v ∧
      InoutInv base v ∧ (v.ctl 0).pc = base + 1 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.ask 0) := by
    rw [hpc]
    exact F.instrAsk
  have hexec := @Exec.ask h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.ask 0)))
    u.wallTimeline 0
  rw [(atJoinFacts hu).1] at hexec
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec F hf hc hstable hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [haj.1, hpc]

/-- The take step of the ask-once family from the loop head. -/
theorem take_step_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {u : CSys} (hu : InoutInv base u) (hpc : (u.ctl 0).pc = base + 1) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w true)) v ∧
      InoutInv base v ∧ (v.ctl 0).pc = base + 2 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.take 1 0) := by
    rw [hpc]
    exact F.instrTake
  have hexec := @Exec.take h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.take 1 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.take 1 0))) u.wallTimeline 1 0
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec F hf hc hstable hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [haj.1, hpc]

/-- The payload-read step of the ask-once family. -/
theorem msgPayload_step_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {u : CSys} (hu : InoutInv base u) (hpc : (u.ctl 0).pc = base + 2) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      InoutInv base v ∧ (v.ctl 0).pc = base + 3 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
    rw [hpc]
    exact F.instrMsg
  have hexec := @Exec.msgPayload h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.msgPayload 2 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.msgPayload 2 1))) u.wallTimeline 2 1
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec F hf hc hstable hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [haj.1, hpc]

/-- The send step of the ask-once family. -/
theorem send_step_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {u : CSys} (hu : InoutInv base u) (hpc : (u.ctl 0).pc = base + 3) :
    ∃ vv d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w false)) v ∧
      InoutInv base v ∧ (v.ctl 0).pc = base + 4 ∧ vv < 2 ^ 64 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.send 0 2 0 0 false none) := by
    rw [hpc]
    exact F.instrSend
  have hexec := @Exec.send h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.send 0 2 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 2 0 0 false none))) u.wallTimeline 0 2 0 0 false none
  obtain ⟨hregA0, hlabA0, hlabA2, hrelA2, hctlLabA, -⟩ := atJoinFacts hu
  have hreg2lt : ((u.ctl 0).atJoin (M.code txt)).reg 2 < 2 ^ 64 :=
    hu.2.2.2.1.2.1
  rw [hregA0, hlabA0, hlabA2, hrelA2, hctlLabA] at hexec
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel_zero_zero,
    authMsg] at hexec
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec F hf hc hstable hu hinstr hexec
  refine ⟨(u.ctl 0).reg 2, _, _, _, v, hstep, hinv, ?_, hu.2.2.2.1.2.1⟩
  have haj := ctl_atJoin_fields (hu.2.2.2.1).2.2.2.2.2.2.2.1 (M.code txt)
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4
  rw [haj.1, hpc]

/-- The jump step of the ask-once family. -/
theorem jump_step_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {u : CSys} (hu : InoutInv base u) (hpc : (u.ctl 0).pc = base + 4) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      InoutInv base v ∧ (v.ctl 0).pc = base + 1 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.jump (base + 1)) := by
    rw [hpc]
    exact F.instrJump
  have hexec := @Exec.jump h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.jump (base + 1)) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump (base + 1)))) u.wallTimeline (base + 1)
  obtain ⟨v, hstep, hinv, hpcv⟩ := act_step_of_exec F hf hc hstable hu hinstr hexec
  exact ⟨_, _, _, v, hstep, hinv, hpcv⟩

/-- The environment receive step of the ask-once family. -/
theorem recv_step_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {u : CSys} (hu : InoutInv base u) {m : Msg} (hl : m.label = 0)
    (hp : m.payload < 2 ^ 64) :
    ∃ v, CStep (M.code txt) (M.decl txt) h u (some (.env (.recv 0 m))) v ∧
      InoutInv base v ∧ (v.ctl 0).pc = (u.ctl 0).pc := by
  have hfin : ¬ CodeFinal (M.decl txt) u ∨ Step.recv 0 m = Step.crash ∨
      ∃ c m0, Step.recv 0 m = Step.recv c m0 := by
    refine Or.inr (Or.inr ⟨0, m, rfl⟩)
  have hout : OutsideStep (M.decl txt) h h.confined h.faults h.crashes u.ref (.recv 0 m) := by
    refine ⟨?_, ?_, hp⟩
    · rw [hu.1.1 0]
      rfl
    · show m.label = (M.decl txt).qlabel m.qid
      rw [hl, F.qlabelF]
  have hstep : CStep (M.code txt) (M.decl txt) h u (some (.env (.recv 0 m)))
      ⟨Step.apply u.ref (.recv 0 m), afterOutside (M.code txt) (.recv 0 m) u.ctl,
        u.uarch, u.timeline⟩ :=
    CStep.env hout
  refine ⟨_, hstep, (cstep_inout_class F hf hc hstable hu hstep).1, rfl⟩

/-- The environment crash step of the ask-once family. -/
theorem crash_step_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} {u : CSys} (hu : InoutInv base u)
    (hcrash : h.crashes = true) :
    ∃ v, CStep (M.code txt) (M.decl txt) h u (some (.env .crash)) v ∧
      InoutInv base v ∧ (v.ctl 0).pc = base := by
  have hfin : ¬ CodeFinal (M.decl txt) u ∨ Step.crash = Step.crash ∨
      ∃ c m0, Step.crash = Step.recv c m0 :=
    Or.inr (Or.inl rfl)
  have hout : OutsideStep (M.decl txt) h h.confined h.faults h.crashes u.ref .crash := by
    show h.crashes = true
    exact hcrash
  have hstep : CStep (M.code txt) (M.decl txt) h u (some (.env .crash))
      ⟨Step.apply u.ref .crash, afterOutside (M.code txt) .crash u.ctl,
        u.uarch, u.timeline⟩ :=
    CStep.env hout
  refine ⟨_, hstep, ?_, ?_⟩
  · obtain ⟨href, -, -, -, -, -, -, -, -⟩ := hu
    refine ⟨inoutRefInv_crash href, Or.inl ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (Ctl.init (M.code txt) 0).pc = base
      exact F.entryEq 0
    · intro c _
      refine ⟨?_, ctlZeroInv_init⟩
      show (Ctl.init (M.code txt) c).pc = base
      exact F.entryEq c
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
      have hpcv : (Ctl.init (M.code txt) 0).pc = base := F.entryEq 0
      omega
    · exact Nat.zero_le _
    · intro m hm
      change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
      simp only [Ctl.init] at hm
      cases hm
    · intro hbad
      have hpcv : (Ctl.init (M.code txt) 0).pc = base := F.entryEq 0
      rcases hbad with hbad | hbad
      · change (Ctl.init (M.code txt) 0).pc = base + 3 at hbad
        omega
      · change (Ctl.init (M.code txt) 0).pc = base + 4 at hbad
        omega
  · show (Ctl.init (M.code txt) 0).pc = base
    exact F.entryEq 0

end Gabbro.Core.Goal.M1.Inout
