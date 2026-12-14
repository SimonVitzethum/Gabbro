module

public import Core.Trusted.Proofs.K3.M1.RefAB.ListsA14

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem r5_run {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hpage : h.pageWords = 512) :
    ∃ dC cell1 w1 visA dA cell2 w2 visAsk dAsk cellAsk wAsk visTake dTake cellTake
        wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore visSw dSw
        cellSw wSw u,
      ReachesBy (M.step r5 h) (M.init r5)
        (r5Evs dC cell1 w1 visA dA cell2 w2 visAsk dAsk cellAsk wAsk visTake dTake
          cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
          visSw dSw cellSw wSw) u ∧
      (emitted CEv.emit
        (r5Evs dC cell1 w1 visA dA cell2 w2 visAsk dAsk cellAsk wAsk visTake dTake
          cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
          visSw dSw cellSw wSw))[16]? = some (.switchDomain 0 1) ∧
      ((M.start r5).after (List.take 16 (emitted CEv.emit
        (r5Evs dC cell1 w1 visA dA cell2 w2 visAsk dAsk cellAsk wAsk visTake dTake
          cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
          visSw dSw cellSw wSw)))).secretWrites = [(0, 7, 0, 0)] ∧
      ((M.start r5).after (List.take 16 (emitted CEv.emit
        (r5Evs dC cell1 w1 visA dA cell2 w2 visAsk dAsk cellAsk wAsk visTake dTake
          cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
          visSw dSw cellSw wSw)))).dom 0 = 0 ∧
      (M.decl r5).outside 0 = false ∧ (M.decl r5).qlabel 0 = 1 ∧
      M.code r5 = elaborateText r5 := by
  have hout0 : (M.decl r5).outside 0 = false := by
    show (Decl.ofText (printTextOf r5D r5S)).outside 0 = false
    rw [decl_outside_printTextOf r5_declPrintable r5_textOk r5_ne]
    rfl
  have hqlabel : (M.decl r5).qlabel 0 = 1 := by
    show labelOfText (printTextOf r5D r5S) 0 = 1
    rw [labelOfText_printTextOf r5_declPrintable r5_textOk r5_ne]
    rfl
  have hcode : M.code r5 = elaborateText r5 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r5D r5S) = []
      rw [devicesOfText_printTextOf r5_declPrintable r5_textOk r5_ne]
      rfl)
  have hpc0 : ((M.init r5).ctl 0).pc = 1 := by
    have h1 : ((M.init r5).ctl 0).pc = (M.code r5).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default r5_declPrintable r5_textOk r5_ne 0 (by
      simp only [r5D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr0 : (M.code r5).instr 1 = some (.const 0 512) := by
    rw [hcode]
    have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 0)
      (s := .const (.num 0) 512) (by simp only [r5S, List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand, List.length_nil,
      show r5D.length + 0 = 1 from rfl] using h0
  obtain ⟨v1, cell1, w1, hstep1, hpc1, hreg1, hcap1, hlab1, hmsg1, hctl1, href1⟩ :=
    const_act_from_init (M := M) (p := r5) (h := h)
      (not_codeFinal_of rfl rfl hout0) hout0 hpc0 hinstr0
  have hpc1' : (v1.ctl 0).pc = 2 := by
    simpa only [show (1 : Nat) + 1 = 2 from rfl] using hpc1
  have hinstr1 : (M.code r5).instr (v1.ctl 0).pc =
      some (.alloc 1 0 1 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1', hcode]
    have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 1)
      (s := .alloc (.num 1) (.num 0) 1 0 0 false)
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand,
      show r5D.length + 1 = 2 from rfl] using h0
  have hstart1 : v1.ref.started 0 = true := by
    rw [href1]
    rfl
  have hend1 : v1.ref.ended 0 = false := by
    rw [href1]
    rfl
  have hreg01 : ((v1.ctl 0).atJoin (M.code r5)).reg 0 = 512 :=
    (ctl_atJoin_fields hctl1 (M.code r5)).2.1 0 |>.trans (by
      have h1 := hreg1 0
      simpa only [↓reduceIte,
        show (512 : Nat) % 2 ^ 64 = 512 from Nat.mod_eq_of_lt (by
          have h22 := pow64_ge_22; omega)] using h1)
  have hreg31 : ((v1.ctl 0).atJoin (M.code r5)).reg 3 = 0 :=
    (ctl_atJoin_fields hctl1 (M.code r5)).2.1 3 |>.trans (by
      have h1 := hreg1 3
      simpa only [show ¬ ((3 : Nat) = 0) from by omega, ↓reduceIte] using h1)
  have hcells1 : v1.ref.cells = fun _ => none := by
    rw [href1, (apply_tick_fields _ 0 _ _).1]
    rfl
  have hdurn : (M.init r5).ref.durRegion = none := by
    show durableOfText (printTextOf r5D r5S) = none
    rw [durableOfText_printTextOf r5_declPrintable r5_textOk r5_ne]
    rfl
  have hdurR1 : v1.ref.durRegion = none := by
    rw [href1]
    exact hdurn
  set dA := h.dur (.alloc 1 0 1 0 0 (fun _ => some (0, 1)) false)
      (v1.uarch (h.timingCell (v1.ref.dom 0)))
      (ctlView (v1.ctl 0) (.alloc 1 0 1 0 0 (fun _ => some (0, 1)) false)) with hdAdef
  obtain ⟨v2, cell2, w2, hstep2, hcap2, hpc2, hctl2, hreg2all, hlab2all, hcapLab2, href2⟩ :=
    alloc_act (M := M) (p := r5) (h := h) (u := v1) (entry := 2) (label := 1)
      hout0 (not_codeFinal_of hstart1 hend1 hout0) hstart1 hend1 hpc1' hctl1
      (by rw [← hpc1']; exact hinstr1) hreg01 hpage hcells1 hdurR1
  have hpc2' : (v2.ctl 0).pc = 3 := by
    simpa only [show (2 : Nat) + 1 = 3 from rfl] using hpc2
  have hinstr2 : (M.code r5).instr (v2.ctl 0).pc = some (.ask 3) := by
    rw [hpc2', hcode]
    have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 2)
      (s := .ask (.num 3))
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand,
      show r5D.length + 2 = 3 from rfl] using h0
  have hreg32 : ((v2.ctl 0).atJoin (M.code r5)).reg 3 = 0 :=
    (ctl_atJoin_fields hctl2 (M.code r5)).2.1 3 |>.trans (by
      rw [hreg2all 3]
      exact hreg31)
  have hstart2 : v2.ref.started 0 = true := by
    rw [href2]
    exact hstart1
  have hend2 : v2.ref.ended 0 = false := by
    rw [href2]
    exact hend1
  have hexec2 : Exec h v2.ref 0 ((v2.ctl 0).atJoin (M.code r5))
      (h.dur (.ask 3) (v2.uarch (h.timingCell (v2.ref.dom 0)))
        (ctlView (v2.ctl 0) (.ask 3)))
      v2.wallTimeline (.ask 3) (some (.ask 0 0))
      ((((v2.ctl 0).atJoin (M.code r5))).next) := by
    have h0 : Exec h v2.ref 0 ((v2.ctl 0).atJoin (M.code r5))
        (h.dur (.ask 3) (v2.uarch (h.timingCell (v2.ref.dom 0)))
          (ctlView (v2.ctl 0) (.ask 3)))
        v2.wallTimeline (.ask 3)
        (some (.ask 0 (((v2.ctl 0).atJoin (M.code r5)).reg 3)))
        ((((v2.ctl 0).atJoin (M.code r5))).next) := Exec.ask 3
    rw [hreg32] at h0
    exact h0
  obtain ⟨v3, hstep3, hvctl3, -, href3⟩ := act_from (M := M) (p := r5) (h := h)
    (u := v2) (c := 0) (instr := .ask 3) (r := some (.ask 0 0))
    (l := (((v2.ctl 0).atJoin (M.code r5))).next)
    (not_codeFinal_of hstart2 hend2 hout0) hout0 hstart2 hend2 hinstr2 hexec2
  have hstart3 : v3.ref.started 0 = true := by
    rw [href3]
    exact hstart2
  have hend3 : v3.ref.ended 0 = false := by
    rw [href3]
    exact hend2
  obtain ⟨v4, hstep4, href4, hctl4eq, -⟩ := env_from (M := M) (p := r5) (h := h)
    (u := v3) (r := .recv 0 ⟨0, 1, 7⟩)
    (Or.inr (Or.inr ⟨0, ⟨0, 1, 7⟩, rfl⟩))
    ⟨hstart3, hqlabel.symm, show (7 : Nat) < 2 ^ 64 from by have h22 := pow64_ge_22; omega⟩
  have hpc3 : (v3.ctl 0).pc = 4 := by
    rw [hvctl3]
    show (((v2.ctl 0).atJoin (M.code r5))).pc + 1 = 4
    rw [(ctl_atJoin_fields hctl2 (M.code r5)).1, hpc2']
  have hctl3 : (v3.ctl 0).ctl = [] := by
    rw [hvctl3]
    exact (ctl_atJoin_fields hctl2 (M.code r5)).2.2.2.2.2.2.2.2.2.1
  have hctlv4 : (v4.ctl 0).ctl = [] := by
    rw [hctl4eq]
    exact hctl3
  have hpcv4 : (v4.ctl 0).pc = 4 := by
    rw [hctl4eq]
    exact hpc3
  have hstart4 : v4.ref.started 0 = true := by
    rw [href4]
    exact hstart3
  have hend4 : v4.ref.ended 0 = false := by
    rw [href4]
    exact hend3
  have hinstr3 : (M.code r5).instr (v4.ctl 0).pc = some (.take 4 3) := by
    rw [hpcv4, hcode]
    have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 3)
      (s := .take (.num 4) (.num 3))
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand,
      show r5D.length + 3 = 4 from rfl] using h0
  have hreg3v4 : ((v4.ctl 0).atJoin (M.code r5)).reg 3 = 0 :=
    (ctl_atJoin_fields hctlv4 (M.code r5)).2.1 3 |>.trans (by
      rw [hctl4eq]
      show (v3.ctl 0).reg 3 = 0
      rw [hvctl3]
      exact hreg32)
  have hrecvlist : v4.ref.received = [(0, (⟨0, 1, 7⟩ : Msg))] := by
    rw [href4, href3, href2, href1]
    rfl
  have hexec3 : ∃ l, Exec h v4.ref 0 ((v4.ctl 0).atJoin (M.code r5))
      (h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
        (ctlView (v4.ctl 0) (.take 4 3)))
      v4.wallTimeline (.take 4 3) none l := by
    have h0 := Exec.take (hw := h) (s := v4.ref) (c := 0)
      (l := (v4.ctl 0).atJoin (M.code r5))
      (d := h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
        (ctlView (v4.ctl 0) (.take 4 3)))
      (tl := v4.wallTimeline) 4 3
    exact ⟨_, h0⟩
  obtain ⟨l4, hexec3⟩ := hexec3
  have hexec3' := hexec3
  cases hexec3' with
  | take m q =>
    have hstart5 : v4.ref.started 0 = true := hstart4
    obtain ⟨v5, hstep5, hvctl5, -, href5⟩ := act_from (M := M) (p := r5) (h := h)
      (u := v4) (c := 0) (instr := .take 4 3) (r := none)
      (not_codeFinal_of hstart4 hend4 hout0) hout0 hstart4 hend4 hinstr3 hexec3
    have hpc5 : (v5.ctl 0).pc = 5 := by
      rw [hvctl5]
      show ((v4.ctl 0).atJoin (M.code r5)).pc + 1 = 5
      rw [(ctl_atJoin_fields hctlv4 (M.code r5)).1, hpcv4]
    have hctl5 : (v5.ctl 0).ctl = [] := by
      rw [hvctl5]
      exact (ctl_atJoin_fields hctlv4 (M.code r5)).2.2.2.2.2.2.2.2.2.1
    have hmsg5 : (v5.ctl 0).msg 4 = some ⟨0, 1, 7⟩ := by
      rw [hvctl5]
      show upd ((v4.ctl 0).atJoin (M.code r5)).msg 4
          (newestReceived v4.ref 0 (((v4.ctl 0).atJoin (M.code r5)).reg 3)) 4 =
        some ⟨0, 1, 7⟩
      rw [updAtSelf, hreg3v4]
      simp only [newestReceived, hrecvlist]
      rfl
    have hmsgLab5 : (v5.ctl 0).msgLab 4 = 0 := by
      rw [hvctl5]
      show upd ((v4.ctl 0).atJoin (M.code r5)).msgLab 4
          (joinLabel (((v4.ctl 0).atJoin (M.code r5)).lab 3)
            (((v4.ctl 0).atJoin (M.code r5)).ctlLab)) 4 = 0
      rw [updAtSelf,
        (ctl_atJoin_fields hctlv4 (M.code r5)).2.2.1 3 |>.trans
          ((congrArg (fun l : Ctl => l.lab 3) (congrFun hctl4eq 0)).trans
            ((congrArg (fun l : Ctl => l.lab 3) hvctl3).trans
              ((ctl_atJoin_fields hctl2 (M.code r5)).2.2.1 3 |>.trans
                ((hlab2all 3).trans
                  ((ctl_atJoin_fields hctl1 (M.code r5)).2.2.1 3 |>.trans
                    (hlab1 3)))))),
        (ctl_atJoin_fields hctlv4 (M.code r5)).2.2.2.2.2.2.2.2.2.2,
        joinLabel_zero_right]
    have hctlLab5 : (v5.ctl 0).ctlLab = 0 := by
      rw [hvctl5]
      exact (ctl_atJoin_fields hctlv4 (M.code r5)).2.2.2.2.2.2.2.2.2.2
    have hstart5' : v5.ref.started 0 = true := by
      rw [href5]
      exact hstart4
    have hend5 : v5.ref.ended 0 = false := by
      rw [href5]
      exact hend4
    have hinstr4 : (M.code r5).instr (v5.ctl 0).pc = some (.msgPayload 2 4) := by
      rw [hpc5, hcode]
      have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 4)
        (s := .msgPayload (.num 2) (.num 4))
        (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
      simpa only [r5, elaborateStmt, elaborateOperand,
        show r5D.length + 4 = 5 from rfl] using h0
    have hexec4 : ∃ l, Exec h v5.ref 0 ((v5.ctl 0).atJoin (M.code r5))
        (h.dur (.msgPayload 2 4) (v5.uarch (h.timingCell (v5.ref.dom 0)))
          (ctlView (v5.ctl 0) (.msgPayload 2 4)))
        v5.wallTimeline (.msgPayload 2 4) none l := by
      have h0 := Exec.msgPayload (hw := h) (s := v5.ref) (c := 0)
        (l := (v5.ctl 0).atJoin (M.code r5))
        (d := h.dur (.msgPayload 2 4) (v5.uarch (h.timingCell (v5.ref.dom 0)))
          (ctlView (v5.ctl 0) (.msgPayload 2 4)))
        (tl := v5.wallTimeline) 2 4
      exact ⟨_, h0⟩
    obtain ⟨l5, hexec4⟩ := hexec4
    have hexec4' := hexec4
    cases hexec4' with
    | msgPayload r m =>
      obtain ⟨v6, hstep6, hvctl6, -, href6⟩ := act_from (M := M) (p := r5) (h := h)
        (u := v5) (c := 0) (instr := .msgPayload 2 4) (r := none)
        (not_codeFinal_of hstart5' hend5 hout0) hout0 hstart5' hend5 hinstr4 hexec4
      have hmsgL : ((v5.ctl 0).atJoin (M.code r5)).msg 4 = some ⟨0, 1, 7⟩ :=
        (ctl_atJoin_fields hctl5 (M.code r5)).2.2.2.2.1 4 |>.trans hmsg5
      have hmsgLabL : ((v5.ctl 0).atJoin (M.code r5)).msgLab 4 = 0 :=
        (ctl_atJoin_fields hctl5 (M.code r5)).2.2.2.2.2.2.2.1 4 |>.trans hmsgLab5
      have hlab6 : (v6.ctl 0).lab 2 = 1 := by
        rw [hvctl6]
        show upd ((v5.ctl 0).atJoin (M.code r5)).lab 2
            (joinLabel (joinLabel
              ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.label)
              (((v5.ctl 0).atJoin (M.code r5)).msgLab 4))
              (((v5.ctl 0).atJoin (M.code r5)).ctlLab)) 2 = 1
        rw [updAtSelf, hmsgL, hmsgLabL,
          (ctl_atJoin_fields hctl5 (M.code r5)).2.2.2.2.2.2.2.2.2.2,
          joinLabel_zero_right, joinLabel_zero_right]
        rfl
      have hreg26 : (v6.ctl 0).reg 2 = 7 := by
        rw [hvctl6]
        show upd ((v5.ctl 0).atJoin (M.code r5)).reg 2
            ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.payload % 2 ^ 64) 2 = 7
        rw [updAtSelf, hmsgL]
        rfl
      have hpc6 : (v6.ctl 0).pc = 6 := by
        rw [hvctl6]
        show ((v5.ctl 0).atJoin (M.code r5)).pc + 1 = 6
        rw [(ctl_atJoin_fields hctl5 (M.code r5)).1, hpc5]
      have hctl6 : (v6.ctl 0).ctl = [] := by
        rw [hvctl6]
        exact (ctl_atJoin_fields hctl5 (M.code r5)).2.2.2.2.2.2.2.2.2.1
      have hstart6 : v6.ref.started 0 = true := by
        rw [href6]
        exact hstart5'
      have hend6 : v6.ref.ended 0 = false := by
        rw [href6]
        exact hend5
      have hinstr5 : (M.code r5).instr (v6.ctl 0).pc =
          some (.store 1 2 2 .sc 0 1 none) := by
        rw [hpc6, hcode]
        have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 5)
          (s := .store (.num 1) (.num 2) (.num 2) .sc 0 1 none)
          (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_zero])
        simpa only [r5, elaborateStmt, elaborateOperand, Option.map_none,
          show r5D.length + 5 = 6 from rfl] using h0
      have hexec5 : ∃ d, Exec h v6.ref 0 ((v6.ctl 0).atJoin (M.code r5))
          (h.dur (.store 1 2 2 .sc 0 1 none) (v6.uarch (h.timingCell (v6.ref.dom 0)))
            (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none)))
          v6.wallTimeline (.store 1 2 2 .sc 0 1 none)
          (some (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d))
          ((((v6.ctl 0).atJoin (M.code r5)).next)) := by
        refine ⟨h.dur (.store 1 2 2 .sc 0 1 none)
          (v6.uarch (h.timingCell (v6.ref.dom 0)))
          (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none)), ?_⟩
        have h0 := Exec.store (hw := h) (s := v6.ref) (c := 0)
          (l := (v6.ctl 0).atJoin (M.code r5))
          (d := h.dur (.store 1 2 2 .sc 0 1 none)
            (v6.uarch (h.timingCell (v6.ref.dom 0)))
            (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none)))
          (tl := v6.wallTimeline) 1 2 2 .sc 0 1 none
        have hcapL : ((v6.ctl 0).atJoin (M.code r5)).cap 1 = ⟨0, 0, true⟩ :=
          (ctl_atJoin_fields hctl6 (M.code r5)).2.2.2.1 1 |>.trans (by
            rw [hvctl6]
            exact (ctl_atJoin_fields hctl5 (M.code r5)).2.2.2.1 1 |>.trans (by
              rw [hvctl5]
              exact (ctl_atJoin_fields hctlv4 (M.code r5)).2.2.2.1 1 |>.trans (by
                rw [hctl4eq]
                show (v3.ctl 0).cap 1 = ⟨0, 0, true⟩
                rw [hvctl3]
                exact (ctl_atJoin_fields hctl2 (M.code r5)).2.2.2.1 1 |>.trans
                  hcap2)))
        have hreg2L : ((v6.ctl 0).atJoin (M.code r5)).reg 2 = 7 :=
          (ctl_atJoin_fields hctl6 (M.code r5)).2.1 2 |>.trans hreg26
        have hlab2L : ((v6.ctl 0).atJoin (M.code r5)).lab 2 = 1 :=
          (ctl_atJoin_fields hctl6 (M.code r5)).2.2.1 2 |>.trans hlab6
        have hcapLabL : ((v6.ctl 0).atJoin (M.code r5)).capLab 1 = 0 :=
          (ctl_atJoin_fields hctl6 (M.code r5)).2.2.2.2.2.2.1 1 |>.trans (by
            rw [hvctl6]
            exact (ctl_atJoin_fields hctl5 (M.code r5)).2.2.2.2.2.2.1 1 |>.trans (by
              rw [hvctl5]
              exact (ctl_atJoin_fields hctlv4 (M.code r5)).2.2.2.2.2.2.1 1 |>.trans (by
                rw [hctl4eq]
                show (v3.ctl 0).capLab 1 = 0
                rw [hvctl3]
                exact (ctl_atJoin_fields hctl2 (M.code r5)).2.2.2.2.2.2.1 1 |>.trans (by
                  rw [hcapLab2,
                    (ctl_atJoin_fields hctl1 (M.code r5)).2.2.1 0 |>.trans (hlab1 0),
                    (ctl_atJoin_fields hctl1 (M.code r5)).2.2.2.2.2.2.2.2.2.2,
                    joinLabel_zero_right]))))
        have hctlLabL : ((v6.ctl 0).atJoin (M.code r5)).ctlLab = 0 :=
          (ctl_atJoin_fields hctl6 (M.code r5)).2.2.2.2.2.2.2.2.2.2
        simp only [Ctl.addr, hcapL, hreg2L, hlab2L, hcapLabL,
          hctlLabL, authMsg, joinLabel_zero_right, joinLabel_zero_left,
          Nat.zero_add, Nat.zero_mod] at h0
        exact h0
      obtain ⟨d5, hexec5⟩ := hexec5
      have hstart7 : v6.ref.started 0 = true := hstart6
      obtain ⟨v7, hstep7, hvctl7, -, href7⟩ := act_from (M := M) (p := r5) (h := h)
        (u := v6) (c := 0) (instr := .store 1 2 2 .sc 0 1 none)
        (r := some (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5))
        (l := (((v6.ctl 0).atJoin (M.code r5)).next))
        (not_codeFinal_of hstart6 hend6 hout0) hout0 hstart6 hend6 hinstr5 hexec5
      have hstart7' : v7.ref.started 0 = true := by
        rw [href7]
        exact hstart6
      have hend7 : v7.ref.ended 0 = false := by
        rw [href7]
        exact hend6
      have hpc7 : (v7.ctl 0).pc = 7 := by
        rw [hvctl7]
        show ((v6.ctl 0).atJoin (M.code r5)).pc + 1 = 7
        rw [(ctl_atJoin_fields hctl6 (M.code r5)).1, hpc6]
      have hinstr6 : (M.code r5).instr (v7.ctl 0).pc = some (.switchDomain 1) := by
        rw [hpc7, hcode]
        have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 6)
          (s := .switchDomain 1)
          (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_zero])
        simpa only [r5, elaborateStmt, elaborateOperand,
          show r5D.length + 6 = 7 from rfl] using h0
      have hexec6 : Exec h v7.ref 0 ((v7.ctl 0).atJoin (M.code r5))
          (h.dur (.switchDomain 1) (v7.uarch (h.timingCell (v7.ref.dom 0)))
            (ctlView (v7.ctl 0) (.switchDomain 1)))
          v7.wallTimeline (.switchDomain 1) (some (.switchDomain 0 1))
          (((v7.ctl 0).atJoin (M.code r5)).cleared) :=
        Exec.switchDomain 1
      obtain ⟨v8, hstep8, -, -, -⟩ := act_from (M := M) (p := r5) (h := h)
        (u := v7) (c := 0) (instr := .switchDomain 1) (r := some (.switchDomain 0 1))
        (l := (((v7.ctl 0).atJoin (M.code r5)).cleared))
        (not_codeFinal_of hstart7' hend7 hout0) hout0 hstart7' hend7 hinstr6 hexec6
      have hdom6 : v6.ref.dom 0 = 0 := by
        rw [href6, href5, href4, href3, href2, href1]
        show domainsOfText (printTextOf r5D r5S) 0 = 0
        rw [domainsOfText_printTextOf r5_declPrintable r5_textOk r5_ne]
        rfl
      have hdom7 : v7.ref.dom 0 = 0 := by
        rw [href7]
        show (Step.apply (Step.apply v6.ref
          (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5))
          (.tick 0 _ _)).dom 0 = 0
        rw [(apply_tick_fields _ 0 _ _).2.2.2.2.1]
        show v6.ref.dom 0 = 0
        exact hdom6
      have hsw6 : v6.ref.secretWrites = [] := by
        rw [href6, href5, href4, href3, href2, href1]
        rfl
      have hsw7 : v7.ref.secretWrites = [(0, 7, 0, 0)] := by
        rw [href7]
        show (Step.apply (Step.apply v6.ref
          (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5))
          (.tick 0 _ _)).secretWrites = [(0, 7, 0, 0)]
        rw [apply_tick_secretWrites]
        show (v6.ref.dom 0, 7, 0, 0) :: v6.ref.secretWrites = [(0, 7, 0, 0)]
        rw [hdom6, hsw6]
      have hstate16 : (M.start r5).after (List.take 16 (emitted CEv.emit
          (r5Evs _ _ _ false _ _ _ false _ _ _ false _ _ _ false _ _ _ false d5
            (h.timingCell (v6.ref.dom 0))
            (h.touch (v6.uarch (h.timingCell (v6.ref.dom 0)))
              (.store 1 2 2 .sc 0 1 none)
              (touchOf (v6.ctl 0) (((v6.ctl 0).atJoin (M.code r5)).next)
                (.store 1 2 2 .sc 0 1 none))) false 0 0 0))) = v7.ref := by
        have href1' : v1.ref = Step.apply (M.start r5)
            (.tick 0 (h.dur (.const 0 512) ((M.init r5).uarch
              (h.timingCell ((M.init r5).ref.dom 0)))
              (ctlView ((M.init r5).ctl 0) (.const 0 512))) false) := href1
        have href3' : v3.ref = Step.apply (Step.apply v2.ref (.ask 0 0))
            (.tick 0 (h.dur (.ask 3) (v2.uarch (h.timingCell (v2.ref.dom 0)))
              (ctlView (v2.ctl 0) (.ask 3))) (Instr.ask 3).readsArrival) := href3
        have href5' : v5.ref = Step.apply v4.ref
            (.tick 0 (h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
              (ctlView (v4.ctl 0) (.take 4 3))) (Instr.take 4 3).readsArrival) :=
          href5
        have href6' : v6.ref = Step.apply v5.ref
            (.tick 0 (h.dur (.msgPayload 2 4) (v5.uarch
              (h.timingCell (v5.ref.dom 0)))
              (ctlView (v5.ctl 0) (.msgPayload 2 4)))
              (Instr.msgPayload 2 4).readsArrival) := href6
        have href7' : v7.ref = Step.apply (Step.apply v6.ref
            (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5))
            (.tick 0 (h.dur (.store 1 2 2 .sc 0 1 none)
              (v6.uarch (h.timingCell (v6.ref.dom 0)))
              (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none)))
              (Instr.store 1 2 2 .sc 0 1 none).readsArrival) := href7
        show Step.apply (Step.apply (Step.apply (Step.apply (Step.apply
            (Step.apply (Step.apply (Step.apply (Step.apply (Step.apply
            (Step.apply (Step.apply (Step.apply (Step.apply (Step.apply
            (M.start r5)
            (.tick 0 (h.dur (.const 0 512) ((M.init r5).uarch
              (h.timingCell ((M.init r5).ref.dom 0)))
              (ctlView ((M.init r5).ctl 0) (.const 0 512))) false))
            (.touch 0 cell1 w1))
            (.alloc 0 0 512 1 .data 0 dA (fun _ => some (0, 1)) false))
            (.tick 0 dA (Instr.alloc 1 0 1 0 0 (fun _ => some (0, 1))
              false).readsArrival))
            (.touch 0 cell2 w2))
            (.ask 0 0))
            (.tick 0 (h.dur (.ask 3) (v2.uarch (h.timingCell (v2.ref.dom 0)))
              (ctlView (v2.ctl 0) (.ask 3))) (Instr.ask 3).readsArrival))
            (.touch 0 (h.timingCell (v2.ref.dom 0))
              (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.ask 3)
                (touchOf (v2.ctl 0) (((v2.ctl 0).atJoin (M.code r5)).next)
                  (.ask 3)))))
            (.recv 0 (⟨0, 1, 7⟩ : Msg)))
            (.tick 0 (h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
              (ctlView (v4.ctl 0) (.take 4 3))) (Instr.take 4 3).readsArrival))
            (.touch 0 (h.timingCell (v4.ref.dom 0))
              (h.touch (v4.uarch (h.timingCell (v4.ref.dom 0))) (.take 4 3)
                (touchOf (v4.ctl 0) { ((v4.ctl 0).atJoin (M.code r5)) with
                  msg := upd ((v4.ctl 0).atJoin (M.code r5)).msg 4
                    (newestReceived v4.ref 0 (((v4.ctl 0).atJoin (M.code r5)).reg 3)),
                  msgLab := upd ((v4.ctl 0).atJoin (M.code r5)).msgLab 4
                    (joinLabel (((v4.ctl 0).atJoin (M.code r5)).lab 3)
                      (((v4.ctl 0).atJoin (M.code r5)).ctlLab)),
                  taken := upd ((v4.ctl 0).atJoin (M.code r5)).taken 4
                    v4.ref.received.length,
                  pc := ((v4.ctl 0).atJoin (M.code r5)).pc + 1 } (.take 4 3)))))
            (.tick 0 (h.dur (.msgPayload 2 4) (v5.uarch
              (h.timingCell (v5.ref.dom 0)))
              (ctlView (v5.ctl 0) (.msgPayload 2 4)))
              (Instr.msgPayload 2 4).readsArrival))
            (.touch 0 (h.timingCell (v5.ref.dom 0))
              (h.touch (v5.uarch (h.timingCell (v5.ref.dom 0)))
                (.msgPayload 2 4) (touchOf (v5.ctl 0)
                  ((((v5.ctl 0).atJoin (M.code r5))).set 2
                    ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.payload)
                    (joinLabel (joinLabel
                      ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.label)
                      (((v5.ctl 0).atJoin (M.code r5)).msgLab 4))
                      (((v5.ctl 0).atJoin (M.code r5)).ctlLab))).next
                  (.msgPayload 2 4)))))
            (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5)
            (.tick 0 (h.dur (.store 1 2 2 .sc 0 1 none)
              (v6.uarch (h.timingCell (v6.ref.dom 0)))
              (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none)))
              (Instr.store 1 2 2 .sc 0 1 none).readsArrival))
            (.touch 0 (h.timingCell (v6.ref.dom 0))
              (h.touch (v6.uarch (h.timingCell (v6.ref.dom 0)))
                (.store 1 2 2 .sc 0 1 none)
                (touchOf (v6.ctl 0) (((v6.ctl 0).atJoin (M.code r5)).next)
                  (.store 1 2 2 .sc 0 1 none)))) = v7.ref
        repeat (rw [apply_touch])
        rw [← href7', ← href6', ← href5', ← href4, ← href3', ← href2, ← href1']
      refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, v8, ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2
          (ReachesBy.cons _ hstep3 (ReachesBy.cons _ hstep4
            (ReachesBy.cons _ hstep5 (ReachesBy.cons _ hstep6
              (ReachesBy.cons _ hstep7 (ReachesBy.cons _ hstep8
                (ReachesBy.refl v8)))))))), by rfl,
        by rw [hstate16]; exact hsw7, by rw [hstate16]; exact hdom7,
        hout0, hqlabel, hcode⟩

end Gabbro.Core.Goal.M1.RefAB
