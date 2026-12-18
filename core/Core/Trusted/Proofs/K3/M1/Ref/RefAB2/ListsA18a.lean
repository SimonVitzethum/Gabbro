module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA17

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB


theorem cStep_act_ctl_other {code : Code} {decl : Decl} {hw : Hw} {u v : CSys} {c : Ctx}
    {r : Option Step} {vis : Bool} {d cell w : Nat} {rd : Bool}
    (hstep : CStep code decl hw u (some (.act c r vis d cell w rd)) v) :
    ∀ c', c' ≠ c → v.ctl c' = u.ctl c' := by
  intro c' hc'
  cases hstep
  exact updAtOther _ _ hc'

/-- The first part of the race run (context `0` through its spawn of context `1`),
    reaching state `a4` with context `1` started. -/
theorem r10_run_a1 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hpage : h.pageWords = 512) :
    ∃ es1 dC cellC wC visA dA cellA wA visBr dBr cellBr wBr dC3 cellC3 wC3 visSp dSp cellSp
        wSp, ∃ (a1 a2 aB a3 a4 : CSys),
      ReachesBy (M.step r10 h) (M.init r10) es1 a4 ∧
      es1 = List.take 5 (r10Evs1 dC cellC wC visA dA cellA wA visBr dBr cellBr wBr dC3 cellC3
        wC3 visSp dSp cellSp wSp 0 0 0 false 0 0 0 0 0 0) ∧
      emitted CEv.emit es1 =
        [            (.tick 0 (h.dur (.const 0 512) ((M.init r10).uarch (h.timingCell ((M.init r10).ref.dom 0)))
              (ctlView ((M.init r10).ctl 0) (.const 0 512))) false),
            (.touch 0 cellC wC), (.alloc 0 0 512 0 .data 0 dA (fun _ => some (0, 1)) false 0),
            (.tick 0 dA (Instr.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival), (.touch 0 cellA wA),
            (.tick 0 (h.dur (.branch 7 5) (a2.uarch (h.timingCell (a2.ref.dom 0)))
              (ctlView (a2.ctl 0) (.branch 7 5))) (Instr.branch 7 5).readsArrival),
            (.touch 0 (h.timingCell (a2.ref.dom 0)) (h.touch (a2.uarch (h.timingCell (a2.ref.dom 0))) (.branch 7 5)
                (touchOf (a2.ctl 0) (((a2.ctl 0).atJoin (M.code r10)).branched 7 5)
                  (.branch 7 5)))),
            (.tick 0 (h.dur (.const 3 1) (aB.uarch (h.timingCell (aB.ref.dom 0)))
              (ctlView (aB.ctl 0) (.const 3 1))) (Instr.const 3 1).readsArrival),
            (.touch 0 (h.timingCell (aB.ref.dom 0)) (h.touch (aB.uarch (h.timingCell (aB.ref.dom 0))) (.const 3 1)
                (touchOf (aB.ctl 0) ((((aB.ctl 0).atJoin (M.code r10)).set 3 1
                      (((aB.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 3 1)))), (.spawn 0 1 0),
            (.tick 0 (h.dur (.spawn 3 0) (a3.uarch (h.timingCell (a3.ref.dom 0)))
              (ctlView (a3.ctl 0) (.spawn 3 0))) (Instr.spawn 3 0).readsArrival),
            (.touch 0 (h.timingCell (a3.ref.dom 0)) (h.touch (a3.uarch (h.timingCell (a3.ref.dom 0))) (.spawn 3 0)
                (touchOf (a3.ctl 0) (((a3.ctl 0).atJoin (M.code r10)).next) (.spawn 3 0))))] ∧
      (M.start r10).after (emitted CEv.emit es1) = a4.ref ∧
      (M.decl r10).outside 0 = false ∧ (M.code r10).joinAt 3 = some 15 ∧
      (∀ l : Ctl, (l.atJoin (M.code r10)).ctl = [(0, 3)] →
        (l.atJoin (M.code r10)).ctlLab = 0) ∧
      (a4.ctl 0).pc = 7 ∧ ((a4.ctl 0).atJoin (M.code r10)).ctl = [(0, 3)] ∧
      a4.ref.started 0 = true ∧ a4.ref.ended 0 = false ∧
      a4.ref.ended 1 = false ∧ a4.ref.started 1 = true ∧
      (a4.ctl 1) = Ctl.init (M.code r10) 1 ∧ a1.ref.shapeLab = 0 ∧
      a1.ref = Step.apply (M.start r10)
        (.tick 0 (h.dur (.const 0 512) ((M.init r10).uarch
          (h.timingCell ((M.init r10).ref.dom 0)))
          (ctlView ((M.init r10).ctl 0) (.const 0 512))) false) ∧
      a2.ref = Step.apply (Step.apply a1.ref
        (.alloc 0 0 512 0 .data 0
          (h.dur (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false)
            (a1.uarch (h.timingCell (a1.ref.dom 0)))
            (ctlView (a1.ctl 0) (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false)))
          (fun _ => some (0, 1)) false 0))
        (.tick 0 (h.dur (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false)
            (a1.uarch (h.timingCell (a1.ref.dom 0)))
            (ctlView (a1.ctl 0) (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false)))
          (Instr.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival) ∧
      aB.ref = Step.apply a2.ref (.tick 0 (h.dur (.branch 7 5) (a2.uarch (h.timingCell (a2.ref.dom 0)))
          (ctlView (a2.ctl 0) (.branch 7 5))) (Instr.branch 7 5).readsArrival) ∧
      a3.ref = Step.apply aB.ref (.tick 0 (h.dur (.const 3 1) (aB.uarch (h.timingCell (aB.ref.dom 0)))
          (ctlView (aB.ctl 0) (.const 3 1))) (Instr.const 3 1).readsArrival) ∧
      a4.ref = Step.apply (Step.apply a3.ref (.spawn 0 1 0))
        (.tick 0 (h.dur (.spawn 3 0) (a3.uarch (h.timingCell (a3.ref.dom 0)))
          (ctlView (a3.ctl 0) (.spawn 3 0))) (Instr.spawn 3 0).readsArrival) ∧
      (∀ k, (a1.ctl 0).reg k = if k = 0 then 512 % 2 ^ 64 else 0) ∧
      (∀ k, (a1.ctl 0).lab k = 0) ∧ (a1.ctl 0).ctl = [] ∧
      (∀ r, (a2.ctl 0).reg r =
        if r = 7 then 1 % 2 ^ 64 else ((a1.ctl 0).atJoin (M.code r10)).reg r) ∧
      (∀ r, (a2.ctl 0).lab r =
        if r = 7 then joinLabel (joinLabel (((a1.ctl 0).atJoin (M.code r10)).lab 0)
          (((a1.ctl 0).atJoin (M.code r10)).ctlLab)) a1.ref.shapeLab
        else ((a1.ctl 0).atJoin (M.code r10)).lab r) ∧
      (a2.ctl 0).capLab 1 = joinLabel (joinLabel (((a1.ctl 0).atJoin (M.code r10)).lab 0)
        (((a1.ctl 0).atJoin (M.code r10)).ctlLab)) a1.ref.shapeLab ∧
      (∀ r, (aB.ctl 0).reg r = ((a2.ctl 0).atJoin (M.code r10)).reg r) ∧
      (∀ r, (aB.ctl 0).lab r = ((a2.ctl 0).atJoin (M.code r10)).lab r) ∧
      (∀ r, (aB.ctl 0).capLab r = ((a2.ctl 0).atJoin (M.code r10)).capLab r) ∧
      (a2.ctl 0).cap 1 = ⟨0, 0, true⟩ ∧
      (∀ r, (aB.ctl 0).cap r = ((a2.ctl 0).atJoin (M.code r10)).cap r) ∧
      (a3.ctl 0) = ((((aB.ctl 0).atJoin (M.code r10)).set 3 1
        (((aB.ctl 0).atJoin (M.code r10)).ctlLab)).next) ∧
      (a4.ctl 0) = (((a3.ctl 0).atJoin (M.code r10))).next ∧
      dC = h.dur (.const 0 512) ((M.init r10).uarch (h.timingCell ((M.init r10).ref.dom 0)))
        (ctlView ((M.init r10).ctl 0) (.const 0 512)) ∧
      dBr = h.dur (.branch 7 5) (a2.uarch (h.timingCell (a2.ref.dom 0)))
        (ctlView (a2.ctl 0) (.branch 7 5)) ∧
      dC3 = h.dur (.const 3 1) (aB.uarch (h.timingCell (aB.ref.dom 0)))
        (ctlView (aB.ctl 0) (.const 3 1)) ∧
      dSp = h.dur (.spawn 3 0) (a3.uarch (h.timingCell (a3.ref.dom 0)))
        (ctlView (a3.ctl 0) (.spawn 3 0)) ∧
      cellBr = h.timingCell (a2.ref.dom 0) ∧
      wBr = h.touch (a2.uarch (h.timingCell (a2.ref.dom 0))) (.branch 7 5)
        (touchOf (a2.ctl 0) (((a2.ctl 0).atJoin (M.code r10)).branched 7 5) (.branch 7 5)) ∧
      cellC3 = h.timingCell (aB.ref.dom 0) ∧
      wC3 = h.touch (aB.uarch (h.timingCell (aB.ref.dom 0))) (.const 3 1)
        (touchOf (aB.ctl 0) ((((aB.ctl 0).atJoin (M.code r10)).set 3 1
          (((aB.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 3 1)) ∧
      cellSp = h.timingCell (a3.ref.dom 0) ∧
      wSp = h.touch (a3.uarch (h.timingCell (a3.ref.dom 0))) (.spawn 3 0)
        (touchOf (a3.ctl 0) (((a3.ctl 0).atJoin (M.code r10)).next) (.spawn 3 0)) := by
  have hout0 : (M.decl r10).outside 0 = false := by
    show (Decl.ofText (printTextOf r10D r10S)).outside 0 = false
    rw [decl_outside_printTextOf r10_declPrintable r10_textOk r10_ne]
    rfl
  have hcode : M.code r10 = elaborateText r10 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r10D r10S) = []
      rw [devicesOfText_printTextOf r10_declPrintable r10_textOk r10_ne]
      rfl)
  have hpc0 : ((M.init r10).ctl 0).pc = 1 := by
    have h1 : ((M.init r10).ctl 0).pc = (M.code r10).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default r10_declPrintable r10_textOk r10_ne 0 (by
      simp only [r10D, List.filterMap_cons, List.filterMap_nil, List.find?_cons,
        show ((1 : Nat) == 0) = false from rfl, ↓reduceIte, List.find?_nil])
  have hinstr0 : (M.code r10).instr 1 = some (.const 0 512) := by
    have h0 := r10_instr hE (i := 0) (s := .const (.num 0) 512)
      (by simp only [r10S, List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, show r10D.length + 0 = 1 from rfl] using h0

  obtain ⟨a1, cellC, wC, hstep1, hpc1, hreg1, hcap1, hlab1, hmsg1, hctl1, href1⟩ :=
    const_act_from_init (M := M) (p := r10) (h := h)
      (not_codeFinal_of rfl rfl hout0) hout0 hpc0 hinstr0
  have hpc1' : (a1.ctl 0).pc = 2 := by
    simpa only [show (1 : Nat) + 1 = 2 from rfl] using hpc1
  have hinstr1 : (M.code r10).instr 2 = some (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false) := by
    have h0 := r10_instr hE (i := 1) (s := .allocS (.num 1) (.num 7) (.num 0) 0 0 0 false)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, show r10D.length + 1 = 2 from rfl] using h0

  have hstart1 : a1.ref.started 0 = true := by
    rw [href1]
    rfl
  have hend1 : a1.ref.ended 0 = false := by
    rw [href1]
    rfl
  have hend1_1 : a1.ref.ended 1 = false := by
    rw [href1]
    rfl
  have hreg01 : ((a1.ctl 0).atJoin (M.code r10)).reg 0 = 512 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.1 0 |>.trans (by
      have h1 := hreg1 0
      simpa only [↓reduceIte,
        show (512 : Nat) % 2 ^ 64 = 512 from Nat.mod_eq_of_lt (by
          have h22 := pow64_ge_22; omega)] using h1)
  have hcells1 : a1.ref.cells = fun _ => none := by
    rw [href1, (apply_tick_fields _ 0 _ _).1]
    rfl
  have hdurn : (M.init r10).ref.durRegion = none := by
    show durableOfText (printTextOf r10D r10S) = none
    rw [durableOfText_printTextOf r10_declPrintable r10_textOk r10_ne]
    rfl
  have hdurR1 : a1.ref.durRegion = none := by
    rw [href1]
    exact hdurn
  set dA := h.dur (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false)
      (a1.uarch (h.timingCell (a1.ref.dom 0)))
      (ctlView (a1.ctl 0) (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false)) with hdAdef
  obtain ⟨a2, cellA, wA, hstep2, hcap2, hpc2, hctl2, hreg2all, hlab2all, hcapLab2,
    href2⟩ :=
    allocS_act (M := M) (p := r10) (h := h) (u := a1) (entry := 2) (label := 0) (st := 7)
      hout0 (not_codeFinal_of hstart1 hend1 hout0) hstart1 hend1 hpc1' hctl1
      hinstr1 hreg01 hpage hcells1 hdurR1
  have hshapeLab1 : a1.ref.shapeLab = 0 := by rw [href1]; rfl
  have hshape0 : joinLabel (((a1.ctl 0).atJoin (M.code r10)).lab 0) (((a1.ctl 0).atJoin (M.code r10)).ctlLab) = 0 := by
    rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.2.1 0 |>.trans (hlab1 0),
      (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.2.2.2.2.2.2.2.2.2, joinLabel_zero_left]
  rw [hshape0] at hstep2 href2
  have hpc2' : (a2.ctl 0).pc = 3 := by
    simpa only [show (2 : Nat) + 1 = 3 from rfl] using hpc2
  have hlab7a2 : (a2.ctl 0).lab 7 = 0 := by
    rw [hlab2all 7]
    simp only [↓reduceIte, (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.2.1 0 |>.trans (hlab1 0),
      (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.2.2.2.2.2.2.2.2.2,
      hshapeLab1, joinLabel_zero_right, joinLabel_zero_left]
  have hreg7ne : ((a2.ctl 0).atJoin (M.code r10)).reg 7 ≠ 0 := by
    rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 7, hreg2all 7]
    simp only [↓reduceIte]
    omega
  have hinstrB : (M.code r10).instr 3 = some (.branch 7 5) := by
    have h0 := r10_instr hE (i := 2) (s := .branch (.num 7) 5)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, show r10D.length + 2 = 3 from rfl] using h0
  have hstart2 : a2.ref.started 0 = true := by rw [href2]; exact hstart1
  have hend2 : a2.ref.ended 0 = false := by rw [href2]; exact hend1
  have hend2_1 : a2.ref.ended 1 = false := by rw [href2]; exact hend1_1
  obtain ⟨aB, hstepB, hpcB, hctlB, hregB, hlabB, hcapB, -, hcapLabB, -, -, -, hrefB⟩ :=
    branch_act (M := M) (p := r10) (h := h) (u := a2) (entry := 3) (st := 7) (tgt := 5)
      hout0 (not_codeFinal_of hstart2 hend2 hout0) hstart2 hend2 hpc2' hctl2
      hinstrB hreg7ne
  have hstartB : aB.ref.started 0 = true := by rw [hrefB]; exact hstart2
  have hendB : aB.ref.ended 0 = false := by rw [hrefB]; exact hend2
  have hendB_1 : aB.ref.ended 1 = false := by rw [hrefB]; exact hend2_1
  have hj3 : (M.code r10).joinAt 3 = some 15 := by rw [hcode]; exact r10_joinAt3
  have hctlB' : (aB.ctl 0).ctl = [(0, 3)] := by
    rw [hctlB, (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.1 7, hlab7a2]
    simp only [Nat.or_zero]
  have hatJoinBctl : ((aB.ctl 0).atJoin (M.code r10)).ctl = [(0, 3)] := by
    show List.filter (fun e => (M.code r10).joinAt e.2 != some (aB.ctl 0).pc) (aB.ctl 0).ctl = [(0, 3)]
    simp only [hctlB', List.filter_cons, List.filter_nil, hj3, hpcB]; rfl
  have hctlLab_of : ∀ l : Ctl, (l.atJoin (M.code r10)).ctl = [(0, 3)] →
      (l.atJoin (M.code r10)).ctlLab = 0 := by
    intro l hl
    show List.foldl (fun a e => a ||| e.1) 0 (((l.atJoin (M.code r10))).ctl) = 0
    rw [hl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]
  have hinstr2 : (M.code r10).instr 5 = some (.const 3 1) := by
    have h0 := r10_instr hE (i := 4) (s := .const (.num 3) 1)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, show r10D.length + 4 = 5 from rfl] using h0
  have hexec3 : Exec h aB.ref 0 ((aB.ctl 0).atJoin (M.code r10))
      (h.dur (.const 3 1) (aB.uarch (h.timingCell (aB.ref.dom 0)))
        (ctlView (aB.ctl 0) (.const 3 1)))
      aB.wallTimeline (.const 3 1) none
      ((((aB.ctl 0).atJoin (M.code r10)).set 3 1
        (((aB.ctl 0).atJoin (M.code r10)).ctlLab)).next) :=
    Exec.const 3 1
  obtain ⟨a3, hstep3, hvctl3, hoth3, href3⟩ := act_from (M := M) (p := r10) (h := h)
    (u := aB) (c := 0) (instr := .const 3 1) (r := none)
    (l := ((((aB.ctl 0).atJoin (M.code r10)).set 3 1
      (((aB.ctl 0).atJoin (M.code r10)).ctlLab)).next))
    (not_codeFinal_of hstartB hendB hout0) hout0 hstartB hendB (by rw [hpcB]; exact hinstr2) hexec3
  have hpc3 : (a3.ctl 0).pc = 6 := by
    rw [hvctl3]; show ((aB.ctl 0).atJoin (M.code r10)).pc + 1 = 6
    rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).1, hpcB]
  have hctl3 : (a3.ctl 0).ctl = [(0, 3)] := by rw [hvctl3]; exact hatJoinBctl
  have hatJoinA3ctl : ((a3.ctl 0).atJoin (M.code r10)).ctl = [(0, 3)] := by
    show List.filter (fun e => (M.code r10).joinAt e.2 != some (a3.ctl 0).pc) (a3.ctl 0).ctl = [(0, 3)]
    simp only [hctl3, List.filter_cons, List.filter_nil, hj3, hpc3]; rfl
  have hreg3a3 : (a3.ctl 0).reg 3 = 1 := by
    rw [hvctl3]; show upd ((aB.ctl 0).atJoin (M.code r10)).reg 3 (1 % 2 ^ 64) 3 = 1
    rw [updAtSelf]
  have hstart3 : a3.ref.started 0 = true := by rw [href3]; exact hstartB
  have hend3 : a3.ref.ended 0 = false := by rw [href3]; exact hendB
  have hend3_1 : a3.ref.ended 1 = false := by rw [href3]; exact hendB_1
  have hctl1_3 : (a3.ctl 1) = (aB.ctl 1) := hoth3 1 (show (1 : Nat) ≠ 0 by omega)
  have hinstr3 : (M.code r10).instr 6 = some (.spawn 3 0) := by
    have h0 := r10_instr hE (i := 5) (s := .spawn (.num 3) 0)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, show r10D.length + 5 = 6 from rfl] using h0 
  have hreg3atJoin : ((a3.ctl 0).atJoin (M.code r10)).reg 3 = 1 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 3 |>.trans hreg3a3
  have hexec4 : Exec h a3.ref 0 ((a3.ctl 0).atJoin (M.code r10))
      (h.dur (.spawn 3 0) (a3.uarch (h.timingCell (a3.ref.dom 0)))
        (ctlView (a3.ctl 0) (.spawn 3 0)))
      a3.wallTimeline (.spawn 3 0) (some (.spawn 0 1 0))
      ((((a3.ctl 0).atJoin (M.code r10))).next) := by
    have h0 := Exec.spawn (hw := h) (s := a3.ref) (c := 0)
      (l := (a3.ctl 0).atJoin (M.code r10))
      (d := h.dur (.spawn 3 0) (a3.uarch (h.timingCell (a3.ref.dom 0)))
        (ctlView (a3.ctl 0) (.spawn 3 0)))
      (tl := a3.wallTimeline) 3 0
    simp only [hreg3atJoin] at h0
    exact h0
  obtain ⟨a4, hstep4, hvctl4, hoth4, href4⟩ := act_from (M := M) (p := r10) (h := h)
    (u := a3) (c := 0) (instr := .spawn 3 0) (r := some (.spawn 0 1 0))
    (l := (((a3.ctl 0).atJoin (M.code r10))).next)
    (not_codeFinal_of hstart3 hend3 hout0) hout0 hstart3 hend3 (by rw [hpc3]; exact hinstr3) hexec4
  have hpc4 : (a4.ctl 0).pc = 7 := by
    rw [hvctl4]; show ((a3.ctl 0).atJoin (M.code r10)).pc + 1 = 7
    rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).1, hpc3]
  have hctl4 : (a4.ctl 0).ctl = [(0, 3)] := by rw [hvctl4]; exact hatJoinA3ctl
  have hatJoinA4ctl : ((a4.ctl 0).atJoin (M.code r10)).ctl = [(0, 3)] := by
    show List.filter (fun e => (M.code r10).joinAt e.2 != some (a4.ctl 0).pc) (a4.ctl 0).ctl = [(0, 3)]
    simp only [hctl4, List.filter_cons, List.filter_nil, hj3, hpc4]; rfl
  have hstart4 : a4.ref.started 0 = true := by rw [href4]; exact hstart3
  have hend4 : a4.ref.ended 0 = false := by rw [href4]; exact hend3
  have hend4_1 : a4.ref.ended 1 = false := by rw [href4]; exact hend3_1
  have hstart4_1 : a4.ref.started 1 = true := by
    rw [href4]
    show (Step.apply (Step.apply a3.ref (.spawn 0 1 0)) (.tick 0 _ _)).started 1 = true
    show (upd a3.ref.started 1 true) 1 = true
    rw [updAtSelf]
  have hctl1_4 : (a4.ctl 1) = (a3.ctl 1) := hoth4 1 (show (1 : Nat) ≠ 0 by omega)
  have href1' : a1.ref = Step.apply (M.start r10) (.tick 0 (h.dur (.const 0 512) ((M.init r10).uarch
        (h.timingCell ((M.init r10).ref.dom 0))) (ctlView ((M.init r10).ctl 0) (.const 0 512))) false) := href1
  have hrefB' : aB.ref = Step.apply a2.ref (.tick 0 (h.dur (.branch 7 5) (a2.uarch (h.timingCell (a2.ref.dom 0)))
        (ctlView (a2.ctl 0) (.branch 7 5))) (Instr.branch 7 5).readsArrival) := hrefB
  have href3' : a3.ref = Step.apply aB.ref (.tick 0 (h.dur (.const 3 1) (aB.uarch (h.timingCell (aB.ref.dom 0)))
        (ctlView (aB.ctl 0) (.const 3 1))) (Instr.const 3 1).readsArrival) := href3
  have href4' : a4.ref = Step.apply (Step.apply a3.ref (.spawn 0 1 0))
      (.tick 0 (h.dur (.spawn 3 0) (a3.uarch (h.timingCell (a3.ref.dom 0)))
        (ctlView (a3.ctl 0) (.spawn 3 0))) (Instr.spawn 3 0).readsArrival) := href4
  have href2' : a2.ref = Step.apply (Step.apply a1.ref
        (.alloc 0 0 512 0 .data 0
          (h.dur (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false)
            (a1.uarch (h.timingCell (a1.ref.dom 0)))
            (ctlView (a1.ctl 0) (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false)))
          (fun _ => some (0, 1)) false 0))
        (.tick 0 (h.dur (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false)
            (a1.uarch (h.timingCell (a1.ref.dom 0)))
            (ctlView (a1.ctl 0) (.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false)))
          (Instr.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival) := href2
  have hctl1a2 : (a2.ctl 1) = Ctl.init (M.code r10) 1 := by
    have h1 := cStep_act_ctl_other hstep2 1 (show (1 : Nat) ≠ 0 by omega)
    have h2 := cStep_act_ctl_other hstep1 1 (show (1 : Nat) ≠ 0 by omega)
    rw [h1, h2]
    rfl
  have hctl1a4 : (a4.ctl 1) = Ctl.init (M.code r10) 1 := by
    rw [hoth4 1 (show (1 : Nat) ≠ 0 by omega), hoth3 1 (show (1 : Nat) ≠ 0 by omega),
      cStep_act_ctl_other hstepB 1 (show (1 : Nat) ≠ 0 by omega)]
    exact hctl1a2
  have hafter1 : ∀ es : List (Option CEv), emitted CEv.emit es =
        [            (.tick 0 (h.dur (.const 0 512) ((M.init r10).uarch (h.timingCell ((M.init r10).ref.dom 0)))
              (ctlView ((M.init r10).ctl 0) (.const 0 512))) false),
            (.touch 0 cellC wC), (.alloc 0 0 512 0 .data 0 dA (fun _ => some (0, 1)) false 0),
            (.tick 0 dA (Instr.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival), (.touch 0 cellA wA),
            (.tick 0 (h.dur (.branch 7 5) (a2.uarch (h.timingCell (a2.ref.dom 0)))
              (ctlView (a2.ctl 0) (.branch 7 5))) (Instr.branch 7 5).readsArrival),
            (.touch 0 (h.timingCell (a2.ref.dom 0)) (h.touch (a2.uarch (h.timingCell (a2.ref.dom 0))) (.branch 7 5)
                (touchOf (a2.ctl 0) (((a2.ctl 0).atJoin (M.code r10)).branched 7 5)
                  (.branch 7 5)))),
            (.tick 0 (h.dur (.const 3 1) (aB.uarch (h.timingCell (aB.ref.dom 0)))
              (ctlView (aB.ctl 0) (.const 3 1))) (Instr.const 3 1).readsArrival),
            (.touch 0 (h.timingCell (aB.ref.dom 0)) (h.touch (aB.uarch (h.timingCell (aB.ref.dom 0))) (.const 3 1)
                (touchOf (aB.ctl 0) ((((aB.ctl 0).atJoin (M.code r10)).set 3 1
                      (((aB.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 3 1)))), (.spawn 0 1 0),
            (.tick 0 (h.dur (.spawn 3 0) (a3.uarch (h.timingCell (a3.ref.dom 0)))
              (ctlView (a3.ctl 0) (.spawn 3 0))) (Instr.spawn 3 0).readsArrival),
            (.touch 0 (h.timingCell (a3.ref.dom 0)) (h.touch (a3.uarch (h.timingCell (a3.ref.dom 0))) (.spawn 3 0)
                (touchOf (a3.ctl 0) (((a3.ctl 0).atJoin (M.code r10)).next) (.spawn 3 0))))] →
      (M.start r10).after (emitted CEv.emit es) = a4.ref := by
    intro es hes
    rw [hes]
    simp only [State.after, List.foldl_cons, List.foldl_nil]
    repeat (rw [apply_touch])
    rw [← href1', ← href2', ← hrefB', ← href3', ← href4']
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a1, a2, aB, a3, a4,
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.cons _ hstepB
      (ReachesBy.cons _ hstep3 (ReachesBy.cons _ hstep4 (ReachesBy.refl a4))))), rfl, rfl,
    hafter1 _ rfl, hout0, hj3, hctlLab_of, hpc4, hatJoinA4ctl, hstart4, hend4, hend4_1,
    hstart4_1, hctl1a4, hshapeLab1, href1', href2', hrefB', href3', href4', hreg1, hlab1,
    hctl1, hreg2all, hlab2all, hcapLab2, hregB, hlabB, hcapLabB, hcap2, hcapB, hvctl3, hvctl4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Goal.M1.RefAB2
