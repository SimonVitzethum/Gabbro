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

/-- The first half of the race run (context `0` through its second constant),
    reaching state `a7` with context `1` started and holding the handle. -/
theorem r10_run_a {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hpage : h.pageWords = 512) :
    ∃ es dC cellC wC visA dA cellA wA visBr dBr cellBr wBr dC3 cellC3 wC3 visSp dSp cellSp
        wSp dC4 cellC4 wC4 visG dG cellG wG dC2 cellC2 wC2 a7,
      ReachesBy (M.step r10 h) (M.init r10) es a7 ∧
      es = r10Evs1 dC cellC wC visA dA cellA wA visBr dBr cellBr wBr dC3 cellC3 wC3 visSp
        dSp cellSp wSp dC4 cellC4 wC4 visG dG cellG wG dC2 cellC2 wC2 ∧
      (emitted CEv.emit es).length = 19 ∧
      (M.start r10).after (emitted CEv.emit es) = a7.ref ∧
      (a7.ctl 0).pc = 10 ∧ (a7.ctl 0).ctl = [(0, 3)] ∧
      a7.ref.started 0 = true ∧ a7.ref.ended 0 = false ∧
      a7.ref.started 1 = true ∧ a7.ref.ended 1 = false ∧
      a7.ref.held 1 = [⟨0, 0, true⟩] ∧
      ((a7.ctl 0).atJoin (M.code r10)).cap 1 = ⟨0, 0, true⟩ ∧
      ((a7.ctl 0).atJoin (M.code r10)).reg 2 = 1 ∧
      ((a7.ctl 0).atJoin (M.code r10)).reg 6 = 0 ∧
      ((a7.ctl 0).atJoin (M.code r10)).lab 2 = 0 ∧
      ((a7.ctl 0).atJoin (M.code r10)).lab 6 = 0 ∧
      ((a7.ctl 0).atJoin (M.code r10)).capLab 1 = 0 ∧
      ((a7.ctl 0).atJoin (M.code r10)).ctlLab = 0 ∧
      a7.ref.dom 0 = 0 ∧ a7.ref.secretWrites = [] ∧
      (a7.ctl 1) = Ctl.init (M.code r10) 1 := by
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
  have hinstr4 : (M.code r10).instr 7 = some (.const 4 1) := by
    have h0 := r10_instr hE (i := 6) (s := .const (.num 4) 1)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, show r10D.length + 6 = 7 from rfl] using h0 
  have hexec5 : Exec h a4.ref 0 ((a4.ctl 0).atJoin (M.code r10))
      (h.dur (.const 4 1) (a4.uarch (h.timingCell (a4.ref.dom 0)))
        (ctlView (a4.ctl 0) (.const 4 1)))
      a4.wallTimeline (.const 4 1) none
      ((((a4.ctl 0).atJoin (M.code r10)).set 4 1
        (((a4.ctl 0).atJoin (M.code r10)).ctlLab)).next) :=
    Exec.const 4 1
  obtain ⟨a5, hstep5, hvctl5, hoth5, href5⟩ := act_from (M := M) (p := r10) (h := h)
    (u := a4) (c := 0) (instr := .const 4 1) (r := none)
    (l := ((((a4.ctl 0).atJoin (M.code r10)).set 4 1
      (((a4.ctl 0).atJoin (M.code r10)).ctlLab)).next))
    (not_codeFinal_of hstart4 hend4 hout0) hout0 hstart4 hend4 (by rw [hpc4]; exact hinstr4) hexec5
  have hpc5 : (a5.ctl 0).pc = 8 := by
    rw [hvctl5]; show ((a4.ctl 0).atJoin (M.code r10)).pc + 1 = 8
    rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).1, hpc4]
  have hctl5 : (a5.ctl 0).ctl = [(0, 3)] := by rw [hvctl5]; exact hatJoinA4ctl
  have hatJoinA5ctl : ((a5.ctl 0).atJoin (M.code r10)).ctl = [(0, 3)] := by
    show List.filter (fun e => (M.code r10).joinAt e.2 != some (a5.ctl 0).pc) (a5.ctl 0).ctl = [(0, 3)]
    simp only [hctl5, List.filter_cons, List.filter_nil, hj3, hpc5]; rfl
  have hreg4a5 : (a5.ctl 0).reg 4 = 1 := by
    rw [hvctl5]; show upd ((a4.ctl 0).atJoin (M.code r10)).reg 4 (1 % 2 ^ 64) 4 = 1
    rw [updAtSelf]
  have hstart5' : a5.ref.started 0 = true := by rw [href5]; exact hstart4
  have hend5' : a5.ref.ended 0 = false := by rw [href5]; exact hend4
  have hend5_1' : a5.ref.ended 1 = false := by rw [href5]; exact hend4_1
  have hstart5_1' : a5.ref.started 1 = true := by rw [href5]; exact hstart4_1
  have hctl1_5 : (a5.ctl 1) = (a4.ctl 1) := hoth5 1 (show (1 : Nat) ≠ 0 by omega)
  have hinstr5 : (M.code r10).instr 8 = some (.grant 1 4 none) := by
    have h0 := r10_instr hE (i := 7) (s := .grant (.num 1) (.num 4) none)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, Option.map_none, show r10D.length + 7 = 8 from rfl] using h0

  have hreg4atJoin : ((a5.ctl 0).atJoin (M.code r10)).reg 4 = 1 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 4 |>.trans hreg4a5
  have hcap1atJoin5 : ((a5.ctl 0).atJoin (M.code r10)).cap 1 = ⟨0, 0, true⟩ :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.1 1 |>.trans (by
      rw [hvctl5]
      exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.1 1 |>.trans (by
        rw [hvctl4, hvctl3]
        exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.1 1 |>.trans (by
          exact hcapB 1 |>.trans
            ((Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (l := a2.ctl 0)
              (M.code r10)).2.2.2.1 1 |>.trans hcap2))))
  have hcapLab1a5 : ((a5.ctl 0).atJoin (M.code r10)).capLab 1 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.2.2.2.1 1 |>.trans (by
      rw [hvctl5]
      exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.2.2.2.1 1 |>.trans
        (by
          rw [hvctl4, hvctl3]
          exact hcapLabB 1 |>.trans
            ((Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (l := a2.ctl 0)
              (M.code r10)).2.2.2.2.2.2.1 1 |>.trans (by
              rw [hcapLab2,
                (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.2.1 0 |>.trans
                  (hlab1 0),
                (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.2.2.2.2.2.2.2.2.2,
                hshapeLab1, joinLabel_zero_right, joinLabel_zero_left]))))
  have hctlLaba5 : ((a5.ctl 0).atJoin (M.code r10)).ctlLab = 0 :=
    hctlLab_of _ hatJoinA5ctl
  have hcellsA5 : a5.ref.cells 0 =
      some ⟨512, a1.ref.dom 0, 0, 0, .data, 0, .live, (fun _ => some (0, 1)), false⟩ := by
    have h5 : a5.ref.cells = a4.ref.cells := by
      rw [href5]; exact (apply_tick_fields _ _ _ _).1
    have h4 : a4.ref.cells = a3.ref.cells := by
      rw [href4]; exact rfl
    have h3 : a3.ref.cells = aB.ref.cells := by
      rw [href3]; exact (apply_tick_fields _ _ _ _).1
    have hB : aB.ref.cells = a2.ref.cells := by
      rw [hrefB]; exact rfl
    have h1 : a1.ref.cells = (M.start r10).cells := by
      rw [href1]; exact (apply_tick_fields _ _ _ _).1
    rw [h5, h4, h3, hB, href2]
    show (Step.apply (Step.apply a1.ref (.alloc 0 0 512 0 .data 0 _ (fun _ => some (0, 1)) false 0))
      (.tick 0 _ _)).cells 0 =
      some ⟨512, a1.ref.dom 0, 0, 0, .data, 0, .live, (fun _ => some (0, 1)), false⟩
    rw [(apply_tick_fields _ _ _ _).1,
      (apply_alloc_fields _ 0 0 512 0 .data 0 _ (fun _ => some (0, 1)) false 0).1,
      updAtSelf, h1]
    rfl
  have hcellLabela5 : cellLabel a5.ref ⟨0, 0, true⟩ = 0 := by
    unfold cellLabel
    rw [hcellsA5]
    dsimp only
    rw [if_pos ⟨rfl, by decide⟩]
  have hexec6 : Exec h a5.ref 0 ((a5.ctl 0).atJoin (M.code r10))
      (h.dur (.grant 1 4 none) (a5.uarch (h.timingCell (a5.ref.dom 0)))
        (ctlView (a5.ctl 0) (.grant 1 4 none)))
      a5.wallTimeline (.grant 1 4 none)
      (some (.grant 0 1 ⟨0, 0, true⟩ none 0))
      ((((a5.ctl 0).atJoin (M.code r10))).next) := by
    have h0 := Exec.grant (hw := h) (s := a5.ref) (c := 0)
      (l := (a5.ctl 0).atJoin (M.code r10))
      (d := h.dur (.grant 1 4 none) (a5.uarch (h.timingCell (a5.ref.dom 0)))
        (ctlView (a5.ctl 0) (.grant 1 4 none)))
      (tl := a5.wallTimeline) 1 4 none
    simp only [hreg4atJoin, hcap1atJoin5, authMsg, hcellLabela5, hcapLab1a5, hctlLaba5,
      joinLabel_zero_zero] at h0
    exact h0
  obtain ⟨a6, hstep6, hvctl6, hoth6, href6⟩ := act_from (M := M) (p := r10) (h := h)
    (u := a5) (c := 0) (instr := .grant 1 4 none)
    (r := some (.grant 0 1 ⟨0, 0, true⟩ none 0))
    (l := (((a5.ctl 0).atJoin (M.code r10))).next)
    (not_codeFinal_of hstart5' hend5' hout0) hout0 hstart5' hend5' (by rw [hpc5]; exact hinstr5) hexec6
  have hpc6 : (a6.ctl 0).pc = 9 := by
    rw [hvctl6]; show ((a5.ctl 0).atJoin (M.code r10)).pc + 1 = 9
    rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).1, hpc5]
  have hctl6 : (a6.ctl 0).ctl = [(0, 3)] := by rw [hvctl6]; exact hatJoinA5ctl
  have hatJoinA6ctl : ((a6.ctl 0).atJoin (M.code r10)).ctl = [(0, 3)] := by
    show List.filter (fun e => (M.code r10).joinAt e.2 != some (a6.ctl 0).pc) (a6.ctl 0).ctl = [(0, 3)]
    simp only [hctl6, List.filter_cons, List.filter_nil, hj3, hpc6]; rfl
  have hctlLabA6 : ((a6.ctl 0).atJoin (M.code r10)).ctlLab = 0 :=
    hctlLab_of _ hatJoinA6ctl
  have hstart6 : a6.ref.started 0 = true := by rw [href6]; exact hstart5'
  have hend6 : a6.ref.ended 0 = false := by rw [href6]; exact hend5'
  have hend6_1 : a6.ref.ended 1 = false := by rw [href6]; exact hend5_1'
  have hstart6_1 : a6.ref.started 1 = true := by rw [href6]; exact hstart5_1'
  have hheld5 : a5.ref.held 1 = [] := by
    rw [href5, href4, href3, hrefB, href2, href1]
    rfl
  have hheld6 : a6.ref.held 1 = [⟨0, 0, true⟩] := by
    rw [href6]
    show (Step.apply a5.ref (.grant 0 1 ⟨0, 0, true⟩ none 0)).held 1 =
      [⟨0, 0, true⟩]
    rw [(apply_grant_fields a5.ref 0 1 ⟨0, 0, true⟩ none 0).1, updAtSelf, hheld5]
  have hctl1_6 : (a6.ctl 1) = (a5.ctl 1) := hoth6 1 (show (1 : Nat) ≠ 0 by omega)
  have hinstr6 : (M.code r10).instr 9 = some (.const 2 1) := by
    have h0 := r10_instr hE (i := 8) (s := .const (.num 2) 1)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, show r10D.length + 8 = 9 from rfl] using h0 
  have hexec7 : Exec h a6.ref 0 ((a6.ctl 0).atJoin (M.code r10))
      (h.dur (.const 2 1) (a6.uarch (h.timingCell (a6.ref.dom 0)))
        (ctlView (a6.ctl 0) (.const 2 1)))
      a6.wallTimeline (.const 2 1) none
      ((((a6.ctl 0).atJoin (M.code r10)).set 2 1
        (((a6.ctl 0).atJoin (M.code r10)).ctlLab)).next) :=
    Exec.const 2 1
  obtain ⟨a7, hstep7, hvctl7, hoth7, href7⟩ := act_from (M := M) (p := r10) (h := h)
    (u := a6) (c := 0) (instr := .const 2 1) (r := none)
    (l := ((((a6.ctl 0).atJoin (M.code r10)).set 2 1
      (((a6.ctl 0).atJoin (M.code r10)).ctlLab)).next))
    (not_codeFinal_of hstart6 hend6 hout0) hout0 hstart6 hend6 (by rw [hpc6]; exact hinstr6) hexec7
  have hpc7 : (a7.ctl 0).pc = 10 := by
    rw [hvctl7]; show ((a6.ctl 0).atJoin (M.code r10)).pc + 1 = 10
    rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).1, hpc6]
  have hctl7 : (a7.ctl 0).ctl = [(0, 3)] := by rw [hvctl7]; exact hatJoinA6ctl
  have hatJoinA7ctl : ((a7.ctl 0).atJoin (M.code r10)).ctl = [(0, 3)] := by
    show List.filter (fun e => (M.code r10).joinAt e.2 != some (a7.ctl 0).pc) (a7.ctl 0).ctl = [(0, 3)]
    simp only [hctl7, List.filter_cons, List.filter_nil, hj3, hpc7]; rfl
  have hreg2a7 : (a7.ctl 0).reg 2 = 1 := by
    rw [hvctl7]; show upd ((a6.ctl 0).atJoin (M.code r10)).reg 2 (1 % 2 ^ 64) 2 = 1
    rw [updAtSelf]
  have hstart7 : a7.ref.started 0 = true := by rw [href7]; exact hstart6
  have hend7 : a7.ref.ended 0 = false := by rw [href7]; exact hend6
  have hend7_1 : a7.ref.ended 1 = false := by rw [href7]; exact hend6_1
  have hstart7_1 : a7.ref.started 1 = true := by rw [href7]; exact hstart6_1
  have hheld7 : a7.ref.held 1 = [⟨0, 0, true⟩] := by
    rw [href7]
    exact hheld6
  have hcap1a7 : ((a7.ctl 0).atJoin (M.code r10)).cap 1 = ⟨0, 0, true⟩ :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.1 1 |>.trans (by
      rw [hvctl7, hvctl6]
      exact hcap1atJoin5)
  have hreg6a7 : ((a7.ctl 0).atJoin (M.code r10)).reg 6 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 6 |>.trans (by
      rw [hvctl7]; show upd ((a6.ctl 0).atJoin (M.code r10)).reg 2 (1 % 2 ^ 64) 6 = 0
      rw [updAtOther _ _ (show (6 : Nat) ≠ 2 by omega)]
      exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 6 |>.trans (by
        rw [hvctl6, hvctl5]
        show upd ((a4.ctl 0).atJoin (M.code r10)).reg 4 (1 % 2 ^ 64) 6 = 0
        rw [updAtOther _ _ (show (6 : Nat) ≠ 4 by omega)]
        exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 6 |>.trans (by
          rw [hvctl4, hvctl3]
          show upd ((aB.ctl 0).atJoin (M.code r10)).reg 3 (1 % 2 ^ 64) 6 = 0
          rw [updAtOther _ _ (show (6 : Nat) ≠ 3 by omega)]
          exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 6 |>.trans (by
            rw [hregB 6, (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (l := a2.ctl 0)
              (M.code r10)).2.1 6, hreg2all 6]
            simp only [show ¬ ((6 : Nat) = 7) from by omega, ↓reduceIte]
            exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.1 6 |>.trans (by
              have h1 := hreg1 6
              simpa only [show ¬ ((6 : Nat) = 0) from by omega, ↓reduceIte]
                using h1)))))
  have hlab2a7 : ((a7.ctl 0).atJoin (M.code r10)).lab 2 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.1 2 |>.trans (by
      rw [hvctl7]; show upd ((a6.ctl 0).atJoin (M.code r10)).lab 2
          (((a6.ctl 0).atJoin (M.code r10)).ctlLab) 2 = 0
      rw [updAtSelf]
      exact hctlLabA6)
  have hlab6a7 : ((a7.ctl 0).atJoin (M.code r10)).lab 6 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.1 6 |>.trans (by
      rw [hvctl7]; show upd ((a6.ctl 0).atJoin (M.code r10)).lab 2
          (((a6.ctl 0).atJoin (M.code r10)).ctlLab) 6 = 0
      rw [updAtOther _ _ (show (6 : Nat) ≠ 2 by omega)]
      exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.1 6 |>.trans (by
        rw [hvctl6, hvctl5]
        show upd ((a4.ctl 0).atJoin (M.code r10)).lab 4
            (((a4.ctl 0).atJoin (M.code r10)).ctlLab) 6 = 0
        rw [updAtOther _ _ (show (6 : Nat) ≠ 4 by omega)]
        exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.1 6 |>.trans (by
          rw [hvctl4, hvctl3]
          show upd ((aB.ctl 0).atJoin (M.code r10)).lab 3
              (((aB.ctl 0).atJoin (M.code r10)).ctlLab) 6 = 0
          rw [updAtOther _ _ (show (6 : Nat) ≠ 3 by omega)]
          exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.1 6 |>.trans (by
            rw [hlabB 6, (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (l := a2.ctl 0)
              (M.code r10)).2.2.1 6, hlab2all 6]
            simp only [show ¬ ((6 : Nat) = 7) from by omega, ↓reduceIte]
            exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.2.1 6 |>.trans
              (hlab1 6)))))
  have hcapLab1a7 : ((a7.ctl 0).atJoin (M.code r10)).capLab 1 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.2.2.2.1 1 |>.trans (by
      rw [hvctl7, hvctl6]
      exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.2.2.2.1 1 |>.trans (by
        rw [hvctl5]
        exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.2.2.2.1 1 |>.trans (by
          rw [hvctl4, hvctl3]
          exact hcapLabB 1 |>.trans
            ((Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (l := a2.ctl 0)
              (M.code r10)).2.2.2.2.2.2.1 1 |>.trans (by
              rw [hcapLab2,
                (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.2.1 0 |>.trans (hlab1 0),
                (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r10)).2.2.2.2.2.2.2.2.2.2,
                hshapeLab1, joinLabel_zero_right, joinLabel_zero_left])))))
  have hctlLab7 : ((a7.ctl 0).atJoin (M.code r10)).ctlLab = 0 :=
    hctlLab_of _ hatJoinA7ctl
  have hdom7 : a7.ref.dom 0 = 0 := by
    rw [href7, href6, href5, href4, href3, hrefB, href2, href1]
    show domainsOfText (printTextOf r10D r10S) 0 = 0
    rw [domainsOfText_printTextOf r10_declPrintable r10_textOk r10_ne]
    rfl
  have hsw7 : a7.ref.secretWrites = [] := by rw [href7, href6, href5, href4, href3, hrefB, href2, href1]; rfl
  have hctl1a2 : (a2.ctl 1) = Ctl.init (M.code r10) 1 := by
    have h1 := cStep_act_ctl_other hstep2 1 (show (1 : Nat) ≠ 0 by omega)
    have h2 := cStep_act_ctl_other hstep1 1 (show (1 : Nat) ≠ 0 by omega)
    rw [h1, h2]
    rfl
  have hctl1a7 : (a7.ctl 1) = Ctl.init (M.code r10) 1 := by
    rw [hoth7 1 (show (1 : Nat) ≠ 0 by omega), hoth6 1 (show (1 : Nat) ≠ 0 by omega),
      hoth5 1 (show (1 : Nat) ≠ 0 by omega), hoth4 1 (show (1 : Nat) ≠ 0 by omega),
      hoth3 1 (show (1 : Nat) ≠ 0 by omega),
      cStep_act_ctl_other hstepB 1 (show (1 : Nat) ≠ 0 by omega)]
    exact hctl1a2
  have href1' : a1.ref = Step.apply (M.start r10) (.tick 0 (h.dur (.const 0 512) ((M.init r10).uarch
        (h.timingCell ((M.init r10).ref.dom 0))) (ctlView ((M.init r10).ctl 0) (.const 0 512))) false) := href1
  have hrefB' : aB.ref = Step.apply a2.ref (.tick 0 (h.dur (.branch 7 5) (a2.uarch (h.timingCell (a2.ref.dom 0)))
        (ctlView (a2.ctl 0) (.branch 7 5))) (Instr.branch 7 5).readsArrival) := hrefB
  have href3' : a3.ref = Step.apply aB.ref (.tick 0 (h.dur (.const 3 1) (aB.uarch (h.timingCell (aB.ref.dom 0)))
        (ctlView (aB.ctl 0) (.const 3 1))) (Instr.const 3 1).readsArrival) := href3
  have href4' : a4.ref = Step.apply (Step.apply a3.ref (.spawn 0 1 0))
      (.tick 0 (h.dur (.spawn 3 0) (a3.uarch (h.timingCell (a3.ref.dom 0)))
        (ctlView (a3.ctl 0) (.spawn 3 0))) (Instr.spawn 3 0).readsArrival) := href4
  have href5' : a5.ref = Step.apply a4.ref (.tick 0 (h.dur (.const 4 1) (a4.uarch (h.timingCell (a4.ref.dom 0)))
        (ctlView (a4.ctl 0) (.const 4 1))) (Instr.const 4 1).readsArrival) := href5
  have href6' : a6.ref = Step.apply (Step.apply a5.ref (.grant 0 1 ⟨0, 0, true⟩ none 0))
      (.tick 0 (h.dur (.grant 1 4 none) (a5.uarch (h.timingCell (a5.ref.dom 0)))
        (ctlView (a5.ctl 0) (.grant 1 4 none))) (Instr.grant 1 4 none).readsArrival) := href6
  have href7' : a7.ref = Step.apply a6.ref (.tick 0 (h.dur (.const 2 1) (a6.uarch (h.timingCell (a6.ref.dom 0)))
        (ctlView (a6.ctl 0) (.const 2 1))) (Instr.const 2 1).readsArrival) := href7
  have hafter : ∀ es : List (Option CEv), emitted CEv.emit es =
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
                (touchOf (a3.ctl 0) (((a3.ctl 0).atJoin (M.code r10)).next) (.spawn 3 0)))),
            (.tick 0 (h.dur (.const 4 1) (a4.uarch (h.timingCell (a4.ref.dom 0)))
              (ctlView (a4.ctl 0) (.const 4 1))) (Instr.const 4 1).readsArrival),
            (.touch 0 (h.timingCell (a4.ref.dom 0))
              (h.touch (a4.uarch (h.timingCell (a4.ref.dom 0))) (.const 4 1)
                (touchOf (a4.ctl 0) ((((a4.ctl 0).atJoin (M.code r10)).set 4 1
                      (((a4.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 4 1)))),
            (.grant 0 1 ⟨0, 0, true⟩ none 0),
            (.tick 0 (h.dur (.grant 1 4 none) (a5.uarch (h.timingCell (a5.ref.dom 0)))
              (ctlView (a5.ctl 0) (.grant 1 4 none))) (Instr.grant 1 4 none).readsArrival),
            (.touch 0 (h.timingCell (a5.ref.dom 0)) (h.touch (a5.uarch (h.timingCell (a5.ref.dom 0))) (.grant 1 4 none)
                (touchOf (a5.ctl 0) (((a5.ctl 0).atJoin (M.code r10)).next) (.grant 1 4 none)))),
            (.tick 0 (h.dur (.const 2 1) (a6.uarch (h.timingCell (a6.ref.dom 0)))
              (ctlView (a6.ctl 0) (.const 2 1))) (Instr.const 2 1).readsArrival),
            (.touch 0 (h.timingCell (a6.ref.dom 0)) (h.touch (a6.uarch (h.timingCell (a6.ref.dom 0))) (.const 2 1)
                (touchOf (a6.ctl 0) ((((a6.ctl 0).atJoin (M.code r10)).set 2 1
                      (((a6.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 2 1))))] →
      (M.start r10).after (emitted CEv.emit es) = a7.ref := by
    intro es hes
    rw [hes]
    simp only [State.after, List.foldl_cons, List.foldl_nil]
    repeat (rw [apply_touch])
    rw [← href1', ← href2, ← hrefB', ← href3', ← href4', ← href5', ← href6', ← href7']
  refine ⟨r10Evs1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a7,
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.cons _ hstepB
      (ReachesBy.cons _ hstep3 (ReachesBy.cons _ hstep4 (ReachesBy.cons _ hstep5
        (ReachesBy.cons _ hstep6 (ReachesBy.cons _ hstep7 (ReachesBy.refl a7)))))))), rfl, by rfl, hafter _ rfl, hpc7,
    hctl7, hstart7, hend7, hstart7_1, hend7_1, hheld7, hcap1a7,
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 2 |>.trans hreg2a7, hreg6a7, hlab2a7,
    hlab6a7, hcapLab1a7, hctlLab7, hdom7, hsw7, hctl1a7⟩

end Gabbro.Core.Goal.M1.RefAB2
