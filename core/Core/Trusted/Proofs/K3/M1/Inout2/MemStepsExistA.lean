module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemSecureProbA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting steps of `p_mem` over machine A (assignment K3-W2b): from every invariant
  state the instruction at context `0` executes, with the invariant kept and the
  address advancing one body line (the jump to the send). The allocation at base
  `0` always admits the 512-word cell in an invariant state: every cell present
  is freed at the allocation address, no cell is live, and no durable region is
  declared. These are the steps the occurrence witnesses, the continuation and
  the progress arguments read.
-/

/-- No run is final in an invariant state of `p_mem`. -/
theorem not_codeFinal_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {u : CSys} (hu : MemInv base u) :
    ¬ CodeFinal (M.decl txt) u := by
  intro hfin
  have hstarted0 : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hended := hfin 0 hstarted0 (F.outsideF 0)
  rw [hu.1.2.1 0] at hended
  cases hended

/-- The acting step at an instruction, from its execution. -/
theorem act_step_of_exec_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {ins : Instr} {r : Option Step} {l : Ctl}
    (hinstr : (M.code txt).instr (u.ctl 0).pc = some ins)
    (hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
      (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
      u.wallTimeline ins r l) :
    ∃ v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 r (visibleTo u.ref r)
        (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
        (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) ins (touchOf (u.ctl 0) l ins))
        ins.readsArrival)) v ∧ MemInv base v ∧ (v.ctl 0).pc = l.pc ∧ (v.ctl 0) = l := by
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
    CStep.act (not_codeFinal_mem F hu) (F.outsideF 0) hstarted0 (hu.1.2.1 0) hinstr hexec
  refine ⟨_, hstep, (cstep_mem_class F hf hc hu hstep).1, rfl, ?_⟩
  show upd u.ctl 0 l 0 = l
  rw [updAtSelf]

/-- The first constant step of `p_mem`, at the head address. -/
theorem const0_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      MemInv base v ∧ (v.ctl 0).pc = base + 1 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.const 0 512) := by
    rw [hpc]
    exact F.instrConst0
  have hexec := @Exec.const h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.const 0 512) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 0 512))) u.wallTimeline 0 512
  obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  rw [haj.1, hpc]

/-- The allocation step of `p_mem`: the cell is created at base `0`. -/
theorem alloc_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 1) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.alloc 0 0 512 0 .data 0 d (fun _ => some (0, 1)) false
          (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
            (((u.ctl 0).atJoin (M.code txt)).ctlLab))))
        (visibleTo u.ref (some (.alloc 0 0 512 0 .data 0 d (fun _ => some (0, 1)) false
          (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
            (((u.ctl 0).atJoin (M.code txt)).ctlLab)))))
        d cell w false)) v ∧
      MemInv base v ∧ (v.ctl 0).pc = base + 2 ∧ (v.ctl 0).reg 8 = 1 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc =
      some (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc]
    exact F.instrAlloc
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hpcbase, hreg0, hreg2a, hreg2b, hreg3a,
    hreg3b, hreg3c, hfreed, hcellInv⟩ := hu
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctlList, hcapO, hcapLab, hreg4, hreg1,
    hregO⟩ := hctlInv
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  have hreg0A : ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512 := by
    rw [haj.2.1 0]
    exact hreg0 (by omega)
  have hpos : 0 < ((u.ctl 0).atJoin (M.code txt)).reg 0 := by
    rw [hreg0A]
    omega
  have halign : 0 < ((u.ctl 0).atJoin (M.code txt)).reg 0 →
      ((u.ctl 0).atJoin (M.code txt)).reg 0 % h.pageWords = 0 →
      0 % h.pageWords = 0 := fun _ _ => Nat.zero_mod _
  have hoverlap : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
      b + cell.size ≤ 0 ∨ 0 + ((u.ctl 0).atJoin (M.code txt)).reg 0 ≤ b := by
    intro b cell hc hne
    exact (hne (hfreed (Or.inr hpc) b cell hc)).elim
  have hfreed0 : ∀ cell, u.ref.cells 0 = some cell → cell.state = .freed :=
    fun cell hc => hfreed (Or.inr hpc) 0 cell hc
  have hbound : 0 + ((u.ctl 0).atJoin (M.code txt)).reg 0 ≤ 2 ^ 64 := by
    rw [hreg0A]
    omega
  have hdur : ∀ b n, u.ref.durRegion = some (b, n) →
      0 + ((u.ctl 0).atJoin (M.code txt)).reg 0 ≤ b ∨ b + n ≤ 0 ∨
      (0 = b ∧ ((u.ctl 0).atJoin (M.code txt)).reg 0 = n) := by
    intro b n hd
    rw [href.2.2.2.2.1] at hd
    cases hd
  have hexec := @Exec.allocS h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)
      (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)))
    u.wallTimeline 1 8 0 0 0 0 (fun _ => some (0, 1)) false 0
    hpos halign hoverlap hfreed0 hbound hdur
  rw [hreg0A] at hexec
  have huFull : MemInv base u := ⟨href, hpcInv, hpcOther,
    ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctlList, hcapO, hcapLab, hreg4, hreg1, hregO⟩,
    hpcbase, hreg0, hreg2a, hreg2b, hreg3a, hreg3b, hreg3c, hfreed, hcellInv⟩
  obtain ⟨v, hstep, hinv, hpcv, hctlv⟩ := act_step_of_exec_mem F hf hc huFull hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_, ?_⟩
  · rw [hpcv]
    show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
    rw [haj.1, hpc]
  · rw [hctlv]
    show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (1 % 2 ^ 64) 8 = 1
    rw [updAtSelf]

/-- The second constant step of `p_mem`. -/
theorem const2_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 4) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      MemInv base v ∧ (v.ctl 0).pc = base + 5 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.const 2 7) := by
    rw [hpc]
    exact F.instrConst2
  have hexec := @Exec.const h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.const 2 7) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 2 7))) u.wallTimeline 2 7
  obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 5
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  rw [haj.1, hpc]

/-- The offset constant step of `p_mem`. -/
theorem const4_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 5) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      MemInv base v ∧ (v.ctl 0).pc = base + 6 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.const 4 0) := by
    rw [hpc]
    exact F.instrConst4
  have hexec := @Exec.const h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.const 4 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 4 0))) u.wallTimeline 4 0
  obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 6
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  rw [haj.1, hpc]

/-- The store step of `p_mem`. -/
theorem store_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 6) :
    ∃ hh ea au dd cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.access 0 hh ea au dd))
        (visibleTo u.ref (some (.access 0 hh ea au dd))) dd cell w false)) v ∧
      MemInv base v ∧ (v.ctl 0).pc = base + 7 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.store 1 4 2 .sc 0 1 none) := by
    rw [hpc]
    exact F.instrStore
  have hexec := @Exec.store h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.store 1 4 2 .sc 0 1 none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.store 1 4 2 .sc 0 1 none))) u.wallTimeline 1 4 2 .sc 0 1 none
  obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc hu hinstr hexec
  refine ⟨_, _, _, _, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 7
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  rw [haj.1, hpc]

/-- The load step of `p_mem`. -/
theorem load_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 7) :
    ∃ hh ea au dd cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.access 0 hh ea au dd))
        (visibleTo u.ref (some (.access 0 hh ea au dd))) dd cell w false)) v ∧
      MemInv base v ∧ (v.ctl 0).pc = base + 8 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.load 3 1 4 .sc 0 1) := by
    rw [hpc]
    exact F.instrLoad
  have hexec := @Exec.load h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.load 3 1 4 .sc 0 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.load 3 1 4 .sc 0 1))) u.wallTimeline 3 1 4 .sc 0 1
  obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc hu hinstr hexec
  refine ⟨_, _, _, _, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 8
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  rw [haj.1, hpc]

/-- The addition step of `p_mem`. -/
theorem arith_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 8) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      MemInv base v ∧ (v.ctl 0).pc = base + 9 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.arith .add 3 3 2) := by
    rw [hpc]
    exact F.instrArith
  have hexec := @Exec.arith h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.arith .add 3 3 2) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.arith .add 3 3 2))) u.wallTimeline .add 3 3 2
  obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc hu hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 9
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  rw [haj.1, hpc]

/-- The send step of `p_mem`, carrying the size register at label `0`. -/
theorem send_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 9) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 (some (.send 0 ⟨512, 0, 512⟩ 0 false none)) true d cell w false)) v ∧
      MemInv base v ∧ (v.ctl 0).pc = base + 10 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.send 0 0 0 0 false none) := by
    rw [hpc]
    exact F.instrSend
  have hexec := @Exec.send h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 0 0 0 false none))) u.wallTimeline 0 0 0 0 false none
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hpcbase, hreg0, hreg2a, hreg2b, hreg3a,
    hreg3b, hreg3c, hfreed, hcellInv⟩ := hu
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctlList, hcapO, hcapLab, hreg4, hreg1,
    hregO⟩ := hctlInv
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  have hreg0A : ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512 := by
    rw [haj.2.1 0]
    exact hreg0 (by omega)
  have hlab0A : ((u.ctl 0).atJoin (M.code txt)).lab 0 = 0 := by
    rw [haj.2.2.1 0]
    exact hlab 0
  have hctlLabA : ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 :=
    memCtlLab_eq_zero (memCtlInv_atJoin
      (⟨hlab, hrel, hmsg, hmsgLab, htaken, hctlList, hcapO, hcapLab, hreg4, hreg1,
        hregO⟩ : MemCtlInv (u.ctl 0)) (M.code txt)).2.2.2.2.2.1
  rw [hreg0A, hlab0A, hctlLabA] at hexec
  simp only [Bool.false_and, ↓reduceIte, joinLabel_zero_zero, authMsg] at hexec
  have huFull : MemInv base u := ⟨href, hpcInv, hpcOther,
    ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctlList, hcapO, hcapLab, hreg4, hreg1, hregO⟩,
    hpcbase, hreg0, hreg2a, hreg2b, hreg3a, hreg3b, hreg3c, hfreed, hcellInv⟩
  obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc huFull hinstr hexec
  refine ⟨_, _, _, v, hstep, hinv, ?_⟩
  rw [hpcv]
  show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 10
  rw [haj.1, hpc]

/-- The jump step of `p_mem`, back to the send. -/
theorem jump_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 10) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      MemInv base v ∧ (v.ctl 0).pc = base + 9 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.jump (base + 9)) := by
    rw [hpc]
    exact F.instrJump
  have hexec := @Exec.jump h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.jump (base + 9)) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump (base + 9)))) u.wallTimeline (base + 9)
  obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc hu hinstr hexec
  exact ⟨_, _, _, v, hstep, hinv, hpcv⟩

/-- The failure jump of `p_mem`, at the head address after the branch, back to the
    send. -/
theorem jumpFail_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 3) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
      (some (.act 0 none false d cell w false)) v ∧
      MemInv base v ∧ (v.ctl 0).pc = base + 9 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.jump (base + 9)) := by
    rw [hpc]
    exact F.instrJumpFail
  have hexec := @Exec.jump h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.jump (base + 9)) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump (base + 9)))) u.wallTimeline (base + 9)
  obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc hu hinstr hexec
  exact ⟨_, _, _, v, hstep, hinv, hpcv⟩

/-- The branch on the allocation status of `p_mem`: taken to the second constant on
    the success path, falling through to the failure jump on the failure path. -/
theorem branch_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 2) :
    (∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
        (some (.act 0 none false d cell w false)) v ∧
        MemInv base v ∧ (v.ctl 0).pc = base + 4) ∨
      (∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
        (some (.act 0 none false d cell w false)) v ∧
        MemInv base v ∧ (v.ctl 0).pc = base + 3) := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.branch 8 (base + 4)) := by
    rw [hpc]
    exact F.instrBranch
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hpcbase, hreg0, hreg2a, hreg2b, hreg3a,
    hreg3b, hreg3c, hfreed, hcellInv⟩ := hu
  have huFull : MemInv base u := ⟨href, hpcInv, hpcOther, hctlInv, hpcbase, hreg0,
    hreg2a, hreg2b, hreg3a, hreg3b, hreg3c, hfreed, hcellInv⟩
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  have hle : base + 2 ≤ (u.ctl 0).pc := by rw [hpc]
  rcases hcellInv.2 hle with hsucc | hfail
  · obtain ⟨b, g, -, -, -, -, hreg8, -, -⟩ := hsucc
    have hne : ((u.ctl 0).atJoin (M.code txt)).reg 8 ≠ 0 := by
      rw [haj.2.1 8, hreg8]
      exact Nat.one_ne_zero
    have hexec := @Exec.branchTaken h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
      (h.dur (.branch 8 (base + 4)) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.branch 8 (base + 4)))) u.wallTimeline 8 (base + 4) hne
    obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc huFull hinstr hexec
    exact Or.inl ⟨_, _, _, v, hstep, hinv, hpcv⟩
  · obtain ⟨-, hreg8, -, -, -, -⟩ := hfail
    have heq : ((u.ctl 0).atJoin (M.code txt)).reg 8 = 0 := by
      rw [haj.2.1 8, hreg8]
    have hexec := @Exec.branchNext h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
      (h.dur (.branch 8 (base + 4)) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.branch 8 (base + 4)))) u.wallTimeline 8 (base + 4) heq
    obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc huFull hinstr hexec
    exact Or.inr ⟨_, _, _, v, hstep, hinv, by
      rw [hpcv]
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3
      rw [haj.1, hpc]⟩

/-- The taken branch on the allocation status of `p_mem`, when the status
    register holds `1` (as after the successful allocation step). -/
theorem branchTaken_step_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) (hpc : (u.ctl 0).pc = base + 2)
    (hreg8 : (u.ctl 0).reg 8 = 1) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h u
        (some (.act 0 none false d cell w false)) v ∧
        MemInv base v ∧ (v.ctl 0).pc = base + 4 := by
  have hinstr : (M.code txt).instr (u.ctl 0).pc = some (.branch 8 (base + 4)) := by
    rw [hpc]
    exact F.instrBranch
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hpcbase, hreg0, hreg2a, hreg2b, hreg3a,
    hreg3b, hreg3c, hfreed, hcellInv⟩ := hu
  have huFull : MemInv base u := ⟨href, hpcInv, hpcOther, hctlInv, hpcbase, hreg0,
    hreg2a, hreg2b, hreg3a, hreg3b, hreg3c, hfreed, hcellInv⟩
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  have hne : ((u.ctl 0).atJoin (M.code txt)).reg 8 ≠ 0 := by
    rw [haj.2.1 8, hreg8]
    exact Nat.one_ne_zero
  have hexec := @Exec.branchTaken h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
    (h.dur (.branch 8 (base + 4)) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.branch 8 (base + 4)))) u.wallTimeline 8 (base + 4) hne
  obtain ⟨v, hstep, hinv, hpcv, -⟩ := act_step_of_exec_mem F hf hc huFull hinstr hexec
  exact ⟨_, _, _, v, hstep, hinv, hpcv⟩

end Gabbro.Core.Goal.M1.Inout
