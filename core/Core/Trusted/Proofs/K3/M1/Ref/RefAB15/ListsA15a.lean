module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA14

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


/-- The first part of the `r5` run (through the take step), reaching state `v5`. -/
theorem r5_run_a {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hpage : h.pageWords = 512) :
    ∃ es1 dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk cellAsk wAsk visTake
        dTake cellTake wTake, ∃ (v1 v2 vb v3 v4 v5 : CSys),
      ReachesBy (M.step r5 h) (M.init r5) es1 v5 ∧
      es1 = List.take 6 (r5Evs dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk
        cellAsk wAsk visTake dTake cellTake wTake false 0 0 0 false 0 0 0 false 0 0 0 0) ∧
      emitted CEv.emit es1 =
        [            (.tick 0 (h.dur (.const 0 512) ((M.init r5).uarch (h.timingCell ((M.init r5).ref.dom 0)))
              (ctlView ((M.init r5).ctl 0) (.const 0 512))) false),
            (.touch 0 cell1 w1), (.alloc 0 0 512 1 .data 0 dA (fun _ => some (0, 1)) false 0),
            (.tick 0 dA (Instr.allocS 1 5 0 1 0 0 (fun _ => some (0, 1))
              false).readsArrival), (.touch 0 cell2 w2),
            (.tick 0 (h.dur (.branch 5 5) (v2.uarch (h.timingCell (v2.ref.dom 0)))
              (ctlView (v2.ctl 0) (.branch 5 5))) (Instr.branch 5 5).readsArrival),
            (.touch 0 (h.timingCell (v2.ref.dom 0))
              (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.branch 5 5)
                (touchOf (v2.ctl 0) (((v2.ctl 0).atJoin (M.code r5)).branched 5 5)
                  (.branch 5 5)))), (.ask 0 0),
            (.tick 0 (h.dur (.ask 3) (vb.uarch (h.timingCell (vb.ref.dom 0)))
              (ctlView (vb.ctl 0) (.ask 3))) (Instr.ask 3).readsArrival), (.touch 0 (h.timingCell (vb.ref.dom 0))
              (h.touch (vb.uarch (h.timingCell (vb.ref.dom 0))) (.ask 3)
                (touchOf (vb.ctl 0) (((vb.ctl 0).atJoin (M.code r5)).next)
                  (.ask 3)))), (.recv 0 (⟨0, 1, 7⟩ : Msg)),
            (.tick 0 (h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
              (ctlView (v4.ctl 0) (.take 4 3))) (Instr.take 4 3).readsArrival), (.touch 0 (h.timingCell (v4.ref.dom 0))
              (h.touch (v4.uarch (h.timingCell (v4.ref.dom 0))) (.take 4 3)
                (touchOf (v4.ctl 0) { ((v4.ctl 0).atJoin (M.code r5)) with
                  msg := upd ((v4.ctl 0).atJoin (M.code r5)).msg 4
                    (newestReceived v4.ref 0 (((v4.ctl 0).atJoin (M.code r5)).reg 3)),
                  msgLab := upd ((v4.ctl 0).atJoin (M.code r5)).msgLab 4
                    (joinLabel (((v4.ctl 0).atJoin (M.code r5)).lab 3)
                      (((v4.ctl 0).atJoin (M.code r5)).ctlLab)), taken := upd ((v4.ctl 0).atJoin (M.code r5)).taken 4
                    v4.ref.received.length, pc := ((v4.ctl 0).atJoin (M.code r5)).pc + 1 } (.take 4 3))))] ∧
      (M.start r5).after (emitted CEv.emit es1) = v5.ref ∧
      (M.decl r5).outside 0 = false ∧ (M.decl r5).qlabel 0 = 1 ∧
      M.code r5 = elaborateText r5 ∧ (M.code r5).joinAt 3 = some 10 ∧
      (∀ l : Ctl, (l.atJoin (M.code r5)).ctl = [(0, 3)] →
        (l.atJoin (M.code r5)).ctlLab = 0) ∧
      (v5.ctl 0).pc = 7 ∧ ((v4.ctl 0).atJoin (M.code r5)).ctl = [(0, 3)] ∧
      ((v4.ctl 0).atJoin (M.code r5)).ctlLab = 0 ∧
      ((v4.ctl 0).atJoin (M.code r5)).lab 3 = 0 ∧
      ((v4.ctl 0).atJoin (M.code r5)).reg 3 = 0 ∧
      v4.ref.received = [(0, (⟨0, 1, 7⟩ : Msg))] ∧
      v4.ref.started 0 = true ∧ v4.ref.ended 0 = false ∧
      (∃ l, Exec h v4.ref 0 ((v4.ctl 0).atJoin (M.code r5))
        (h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
          (ctlView (v4.ctl 0) (.take 4 3)))
        v4.wallTimeline (.take 4 3) none l) ∧
      dA = h.dur (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)
        (v1.uarch (h.timingCell (v1.ref.dom 0)))
        (ctlView (v1.ctl 0) (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)) ∧
      v1.ref = Step.apply (M.start r5)
          (.tick 0 (h.dur (.const 0 512) ((M.init r5).uarch
            (h.timingCell ((M.init r5).ref.dom 0)))
            (ctlView ((M.init r5).ctl 0) (.const 0 512))) false) ∧
      v2.ref = Step.apply (Step.apply v1.ref
          (.alloc 0 0 512 1 .data 0
            (h.dur (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)
              (v1.uarch (h.timingCell (v1.ref.dom 0)))
              (ctlView (v1.ctl 0) (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)))
            (fun _ => some (0, 1)) false 0))
          (.tick 0 (h.dur (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)
              (v1.uarch (h.timingCell (v1.ref.dom 0)))
              (ctlView (v1.ctl 0) (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)))
            (Instr.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false).readsArrival) ∧
      vb.ref = Step.apply v2.ref
          (.tick 0 (h.dur (.branch 5 5) (v2.uarch (h.timingCell (v2.ref.dom 0)))
            (ctlView (v2.ctl 0) (.branch 5 5))) (Instr.branch 5 5).readsArrival) ∧
      v3.ref = Step.apply (Step.apply vb.ref (.ask 0 0))
          (.tick 0 (h.dur (.ask 3) (vb.uarch (h.timingCell (vb.ref.dom 0)))
            (ctlView (vb.ctl 0) (.ask 3))) (Instr.ask 3).readsArrival) ∧
      v4.ref = Step.apply v3.ref (.recv 0 ⟨0, 1, 7⟩) ∧
      v5.ref = Step.apply v4.ref
          (.tick 0 (h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
            (ctlView (v4.ctl 0) (.take 4 3))) (Instr.take 4 3).readsArrival) ∧
      (v5.ctl 0) = { ((v4.ctl 0).atJoin (M.code r5)) with
        msg := upd ((v4.ctl 0).atJoin (M.code r5)).msg 4
          (newestReceived v4.ref 0 (((v4.ctl 0).atJoin (M.code r5)).reg 3)),
        msgLab := upd ((v4.ctl 0).atJoin (M.code r5)).msgLab 4
          (joinLabel (joinLabel (((v4.ctl 0).atJoin (M.code r5)).lab 3)
            ((newestReceived v4.ref 0 (((v4.ctl 0).atJoin (M.code r5)).reg 3)).elim 0
              Msg.label)) (((v4.ctl 0).atJoin (M.code r5)).ctlLab)),
        taken := upd ((v4.ctl 0).atJoin (M.code r5)).taken 4 v4.ref.received.length,
        pc := ((v4.ctl 0).atJoin (M.code r5)).pc + 1 } ∧
      v4.ctl = afterOutside (M.code r5) (.recv 0 ⟨0, 1, 7⟩) v3.ctl ∧
      (v3.ctl 0) = (((vb.ctl 0).atJoin (M.code r5))).next ∧
      (v2.ctl 0).cap 1 = ⟨0, 0, true⟩ ∧
      (∀ r, (vb.ctl 0).cap r = ((v2.ctl 0).atJoin (M.code r5)).cap r) ∧
      (v2.ctl 0).capLab 1 = joinLabel (joinLabel (((v1.ctl 0).atJoin (M.code r5)).lab 0)
        (((v1.ctl 0).atJoin (M.code r5)).ctlLab)) v1.ref.shapeLab ∧
      (∀ r, (vb.ctl 0).capLab r = ((v2.ctl 0).atJoin (M.code r5)).capLab r) ∧
      (v1.ctl 0).ctl = [] ∧ (∀ k, (v1.ctl 0).lab k = 0) ∧ v1.ref.shapeLab = 0 ∧
      dC = h.dur (.const 0 512) ((M.init r5).uarch (h.timingCell ((M.init r5).ref.dom 0)))
        (ctlView ((M.init r5).ctl 0) (.const 0 512)) ∧
      dBr = h.dur (.branch 5 5) (v2.uarch (h.timingCell (v2.ref.dom 0)))
        (ctlView (v2.ctl 0) (.branch 5 5)) ∧
      cellBr = h.timingCell (v2.ref.dom 0) ∧
      wBr = h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.branch 5 5)
        (touchOf (v2.ctl 0) (((v2.ctl 0).atJoin (M.code r5)).branched 5 5) (.branch 5 5)) ∧
      dAsk = h.dur (.ask 3) (vb.uarch (h.timingCell (vb.ref.dom 0)))
        (ctlView (vb.ctl 0) (.ask 3)) ∧
      cellAsk = h.timingCell (vb.ref.dom 0) ∧
      wAsk = h.touch (vb.uarch (h.timingCell (vb.ref.dom 0))) (.ask 3)
        (touchOf (vb.ctl 0) (((vb.ctl 0).atJoin (M.code r5)).next) (.ask 3)) ∧
      dTake = h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
        (ctlView (v4.ctl 0) (.take 4 3)) ∧
      cellTake = h.timingCell (v4.ref.dom 0) ∧
      wTake = h.touch (v4.uarch (h.timingCell (v4.ref.dom 0))) (.take 4 3)
        (touchOf (v4.ctl 0) { ((v4.ctl 0).atJoin (M.code r5)) with
          msg := upd ((v4.ctl 0).atJoin (M.code r5)).msg 4
            (newestReceived v4.ref 0 (((v4.ctl 0).atJoin (M.code r5)).reg 3)),
          msgLab := upd ((v4.ctl 0).atJoin (M.code r5)).msgLab 4
            (joinLabel (((v4.ctl 0).atJoin (M.code r5)).lab 3)
              (((v4.ctl 0).atJoin (M.code r5)).ctlLab)),
          taken := upd ((v4.ctl 0).atJoin (M.code r5)).taken 4 v4.ref.received.length,
          pc := ((v4.ctl 0).atJoin (M.code r5)).pc + 1 } (.take 4 3)) := by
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
    simpa only [r5, elaborateStmt, elaborateOperand, List.length_nil, show r5D.length + 0 = 1 from rfl] using h0
  obtain ⟨v1, cell1, w1, hstep1, hpc1, hreg1, hcap1, hlab1, hmsg1, hctl1, href1⟩ :=
    const_act_from_init (M := M) (p := r5) (h := h)
      (not_codeFinal_of rfl rfl hout0) hout0 hpc0 hinstr0
  have hpc1' : (v1.ctl 0).pc = 2 := by simpa only [show (1 : Nat) + 1 = 2 from rfl] using hpc1
  have hinstr1 : (M.code r5).instr (v1.ctl 0).pc =
      some (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1', hcode]
    have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 1)
      (s := .allocS (.num 1) (.num 5) (.num 0) 1 0 0 false)
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand, show r5D.length + 1 = 2 from rfl] using h0
  have hstart1 : v1.ref.started 0 = true := by rw [href1]; rfl
  have hend1 : v1.ref.ended 0 = false := by rw [href1]; rfl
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
  set dA := h.dur (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)
      (v1.uarch (h.timingCell (v1.ref.dom 0)))
      (ctlView (v1.ctl 0) (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)) with hdAdef
  obtain ⟨v2, cell2, w2, hstep2, hcap2, hpc2, hctl2, hreg2all, hlab2all, hcapLab2, href2⟩ :=
    allocS_act (M := M) (p := r5) (h := h) (u := v1) (entry := 2) (label := 1) (st := 5)
      hout0 (not_codeFinal_of hstart1 hend1 hout0) hstart1 hend1 hpc1' hctl1
      (by rw [← hpc1']; exact hinstr1) hreg01 hpage hcells1 hdurR1
  have hshapeLab1 : v1.ref.shapeLab = 0 := by rw [href1]; rfl
  have hshape0 : joinLabel (((v1.ctl 0).atJoin (M.code r5)).lab 0) (((v1.ctl 0).atJoin (M.code r5)).ctlLab) = 0 := by
    rw [(ctl_atJoin_fields hctl1 (M.code r5)).2.2.1 0 |>.trans (hlab1 0),
      (ctl_atJoin_fields hctl1 (M.code r5)).2.2.2.2.2.2.2.2.2.2, joinLabel_zero_left]
  rw [hshape0] at hstep2 href2
  have hpc2' : (v2.ctl 0).pc = 3 := by simpa only [show (2 : Nat) + 1 = 3 from rfl] using hpc2
  have hlab5v2 : (v2.ctl 0).lab 5 = 0 := by
    rw [hlab2all 5]
    simp only [↓reduceIte, (ctl_atJoin_fields hctl1 (M.code r5)).2.2.1 0 |>.trans (hlab1 0),
      (ctl_atJoin_fields hctl1 (M.code r5)).2.2.2.2.2.2.2.2.2.2, hshapeLab1, joinLabel_zero_right, joinLabel_zero_left]
  have hreg5ne : ((v2.ctl 0).atJoin (M.code r5)).reg 5 ≠ 0 := by
    rw [(ctl_atJoin_fields_gen (M.code r5)).2.1 5, hreg2all 5]
    simp only [↓reduceIte]
    omega
  have hinstrB : (M.code r5).instr (v2.ctl 0).pc = some (.branch 5 5) := by
    rw [hpc2', hcode]
    have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 2) (s := .branch (.num 5) 5)
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand, show r5D.length + 2 = 3 from rfl] using h0
  have hstart2 : v2.ref.started 0 = true := by rw [href2]; exact hstart1
  have hend2 : v2.ref.ended 0 = false := by rw [href2]; exact hend1
  obtain ⟨vb, hstepB, hpcB, hctlB, hregB, hlabB, hcapB, -, hcapLabB, -, -, -, hrefB⟩ :=
    branch_act (M := M) (p := r5) (h := h) (u := v2) (entry := 3) (st := 5) (tgt := 5)
      hout0 (not_codeFinal_of hstart2 hend2 hout0) hstart2 hend2 hpc2' hctl2
      (by have h := hinstrB; rw [hpc2'] at h; exact h) hreg5ne
  have hstartB : vb.ref.started 0 = true := by rw [hrefB]; exact hstart2
  have hendB : vb.ref.ended 0 = false := by rw [hrefB]; exact hend2
  have hj3 : (M.code r5).joinAt 3 = some 10 := by rw [hcode]; exact r5_joinAt3
  have hctlB' : (vb.ctl 0).ctl = [(0, 3)] := by
    rw [hctlB, (ctl_atJoin_fields_gen (M.code r5)).2.2.1 5, hlab5v2]
    simp only [Nat.or_zero]
  have hatJoinBctl : ((vb.ctl 0).atJoin (M.code r5)).ctl = [(0, 3)] := by
    show List.filter (fun e => (M.code r5).joinAt e.2 != some (vb.ctl 0).pc) (vb.ctl 0).ctl = [(0, 3)]
    simp only [hctlB', List.filter_cons, List.filter_nil, hj3, hpcB]; rfl
  have hctlLab_of : ∀ l : Ctl, (l.atJoin (M.code r5)).ctl = [(0, 3)] →
      (l.atJoin (M.code r5)).ctlLab = 0 := by
    intro l hl
    show List.foldl (fun a e => a ||| e.1) 0 (((l.atJoin (M.code r5))).ctl) = 0
    rw [hl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]
  have hinstr2 : (M.code r5).instr (vb.ctl 0).pc = some (.ask 3) := by
    rw [hpcB, hcode]
    have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 4) (s := .ask (.num 3))
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand, show r5D.length + 4 = 5 from rfl] using h0
  have hreg32 : ((vb.ctl 0).atJoin (M.code r5)).reg 3 = 0 :=
    (ctl_atJoin_fields_gen (M.code r5)).2.1 3 |>.trans (by
      rw [hregB 3, (ctl_atJoin_fields_gen (M.code r5)).2.1 3, hreg2all 3]
      simp only [show ¬ ((3 : Nat) = 5) from by omega, ↓reduceIte]
      exact hreg31)
  have hexec2 : Exec h vb.ref 0 ((vb.ctl 0).atJoin (M.code r5))
      (h.dur (.ask 3) (vb.uarch (h.timingCell (vb.ref.dom 0)))
        (ctlView (vb.ctl 0) (.ask 3)))
      vb.wallTimeline (.ask 3) (some (.ask 0 0))
      ((((vb.ctl 0).atJoin (M.code r5))).next) := by
    have h0 : Exec h vb.ref 0 ((vb.ctl 0).atJoin (M.code r5))
        (h.dur (.ask 3) (vb.uarch (h.timingCell (vb.ref.dom 0)))
          (ctlView (vb.ctl 0) (.ask 3)))
        vb.wallTimeline (.ask 3)
        (some (.ask 0 (((vb.ctl 0).atJoin (M.code r5)).reg 3)))
        ((((vb.ctl 0).atJoin (M.code r5))).next) := Exec.ask 3
    rw [hreg32] at h0
    exact h0
  obtain ⟨v3, hstep3, hvctl3, -, href3⟩ := act_from (M := M) (p := r5) (h := h)
    (u := vb) (c := 0) (instr := .ask 3) (r := some (.ask 0 0))
    (l := (((vb.ctl 0).atJoin (M.code r5))).next)
    (not_codeFinal_of hstartB hendB hout0) hout0 hstartB hendB hinstr2 hexec2
  have hstart3 : v3.ref.started 0 = true := by rw [href3]; exact hstartB
  have hend3 : v3.ref.ended 0 = false := by rw [href3]; exact hendB
  obtain ⟨v4, hstep4, href4, hctl4eq, -⟩ := env_from (M := M) (p := r5) (h := h)
    (u := v3) (r := .recv 0 ⟨0, 1, 7⟩)
    (Or.inr (Or.inr ⟨0, ⟨0, 1, 7⟩, rfl⟩))
    ⟨hstart3, hqlabel.symm, show (7 : Nat) < 2 ^ 64 from by have h22 := pow64_ge_22; omega⟩
  have hpc3 : (v3.ctl 0).pc = 6 := by
    rw [hvctl3]; show (((vb.ctl 0).atJoin (M.code r5))).pc + 1 = 6
    rw [(ctl_atJoin_fields_gen (M.code r5)).1, hpcB]
  have hctl3 : (v3.ctl 0).ctl = [(0, 3)] := by rw [hvctl3]; exact hatJoinBctl
  have hctlv4 : (v4.ctl 0).ctl = [(0, 3)] := by rw [hctl4eq]; exact hctl3
  have hpcv4 : (v4.ctl 0).pc = 6 := by rw [hctl4eq]; exact hpc3
  have hstart4 : v4.ref.started 0 = true := by rw [href4]; exact hstart3
  have hend4 : v4.ref.ended 0 = false := by rw [href4]; exact hend3
  have hatJoinV4ctl : ((v4.ctl 0).atJoin (M.code r5)).ctl = [(0, 3)] := by
    show List.filter (fun e => (M.code r5).joinAt e.2 != some (v4.ctl 0).pc) (v4.ctl 0).ctl = [(0, 3)]
    simp only [hctlv4, List.filter_cons, List.filter_nil, hj3, hpcv4]; rfl
  have hctlLabV4 : ((v4.ctl 0).atJoin (M.code r5)).ctlLab = 0 :=
    hctlLab_of _ hatJoinV4ctl
  have hlab3v4 : ((v4.ctl 0).atJoin (M.code r5)).lab 3 = 0 :=
    (ctl_atJoin_fields_gen (M.code r5)).2.2.1 3 |>.trans (by
      rw [hctl4eq]
      show (v3.ctl 0).lab 3 = 0
      rw [hvctl3]; show ((vb.ctl 0).atJoin (M.code r5)).lab 3 = 0
      rw [(ctl_atJoin_fields_gen (M.code r5)).2.2.1 3, hlabB 3,
        (ctl_atJoin_fields_gen (M.code r5)).2.2.1 3, hlab2all 3]
      simp only [show ¬ ((3 : Nat) = 5) from by omega, ↓reduceIte]
      exact (ctl_atJoin_fields hctl1 (M.code r5)).2.2.1 3 |>.trans (hlab1 3))
  have hinstr3 : (M.code r5).instr (v4.ctl 0).pc = some (.take 4 3) := by
    rw [hpcv4, hcode]
    have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 5) (s := .take (.num 4) (.num 3))
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand, show r5D.length + 5 = 6 from rfl] using h0
  have hreg3v4 : ((v4.ctl 0).atJoin (M.code r5)).reg 3 = 0 :=
    (ctl_atJoin_fields_gen (M.code r5)).2.1 3 |>.trans (by
      rw [hctl4eq]
      show (v3.ctl 0).reg 3 = 0
      rw [hvctl3]
      exact hreg32)
  have hrecvlist : v4.ref.received = [(0, (⟨0, 1, 7⟩ : Msg))] := by rw [href4, href3, hrefB, href2, href1]; rfl
  have hexec3 : ∃ l, Exec h v4.ref 0 ((v4.ctl 0).atJoin (M.code r5))
      (h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
        (ctlView (v4.ctl 0) (.take 4 3)))
      v4.wallTimeline (.take 4 3) none l := by
    have h0 := Exec.take (hw := h) (s := v4.ref) (c := 0) (l := (v4.ctl 0).atJoin (M.code r5))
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
    have hpc5 : (v5.ctl 0).pc = 7 := by
      rw [hvctl5]; show ((v4.ctl 0).atJoin (M.code r5)).pc + 1 = 7
      rw [(ctl_atJoin_fields_gen (M.code r5)).1, hpcv4]
    have href1' : v1.ref = Step.apply (M.start r5)
        (.tick 0 (h.dur (.const 0 512) ((M.init r5).uarch
          (h.timingCell ((M.init r5).ref.dom 0)))
          (ctlView ((M.init r5).ctl 0) (.const 0 512))) false) := href1
    have hrefB' : vb.ref = Step.apply v2.ref
        (.tick 0 (h.dur (.branch 5 5) (v2.uarch (h.timingCell (v2.ref.dom 0)))
          (ctlView (v2.ctl 0) (.branch 5 5))) (Instr.branch 5 5).readsArrival) := hrefB
    have href3' : v3.ref = Step.apply (Step.apply vb.ref (.ask 0 0))
        (.tick 0 (h.dur (.ask 3) (vb.uarch (h.timingCell (vb.ref.dom 0)))
          (ctlView (vb.ctl 0) (.ask 3))) (Instr.ask 3).readsArrival) := href3
    have href5' : v5.ref = Step.apply v4.ref
        (.tick 0 (h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
          (ctlView (v4.ctl 0) (.take 4 3))) (Instr.take 4 3).readsArrival) := href5
    have href2' : v2.ref = Step.apply (Step.apply v1.ref
          (.alloc 0 0 512 1 .data 0
            (h.dur (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)
              (v1.uarch (h.timingCell (v1.ref.dom 0)))
              (ctlView (v1.ctl 0) (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)))
            (fun _ => some (0, 1)) false 0))
          (.tick 0 (h.dur (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)
              (v1.uarch (h.timingCell (v1.ref.dom 0)))
              (ctlView (v1.ctl 0) (.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false)))
            (Instr.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false).readsArrival) := href2
    have href4' : v4.ref = Step.apply v3.ref (.recv 0 ⟨0, 1, 7⟩) := href4
    have hafter1 : ∀ es : List (Option CEv), emitted CEv.emit es =
          [            (.tick 0 (h.dur (.const 0 512) ((M.init r5).uarch (h.timingCell ((M.init r5).ref.dom 0)))
              (ctlView ((M.init r5).ctl 0) (.const 0 512))) false),
            (.touch 0 cell1 w1), (.alloc 0 0 512 1 .data 0 dA (fun _ => some (0, 1)) false 0),
            (.tick 0 dA (Instr.allocS 1 5 0 1 0 0 (fun _ => some (0, 1))
              false).readsArrival), (.touch 0 cell2 w2),
            (.tick 0 (h.dur (.branch 5 5) (v2.uarch (h.timingCell (v2.ref.dom 0)))
              (ctlView (v2.ctl 0) (.branch 5 5))) (Instr.branch 5 5).readsArrival),
            (.touch 0 (h.timingCell (v2.ref.dom 0))
              (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.branch 5 5)
                (touchOf (v2.ctl 0) (((v2.ctl 0).atJoin (M.code r5)).branched 5 5)
                  (.branch 5 5)))), (.ask 0 0),
            (.tick 0 (h.dur (.ask 3) (vb.uarch (h.timingCell (vb.ref.dom 0)))
              (ctlView (vb.ctl 0) (.ask 3))) (Instr.ask 3).readsArrival), (.touch 0 (h.timingCell (vb.ref.dom 0))
              (h.touch (vb.uarch (h.timingCell (vb.ref.dom 0))) (.ask 3)
                (touchOf (vb.ctl 0) (((vb.ctl 0).atJoin (M.code r5)).next)
                  (.ask 3)))), (.recv 0 (⟨0, 1, 7⟩ : Msg)),
            (.tick 0 (h.dur (.take 4 3) (v4.uarch (h.timingCell (v4.ref.dom 0)))
              (ctlView (v4.ctl 0) (.take 4 3))) (Instr.take 4 3).readsArrival), (.touch 0 (h.timingCell (v4.ref.dom 0))
              (h.touch (v4.uarch (h.timingCell (v4.ref.dom 0))) (.take 4 3)
                (touchOf (v4.ctl 0) { ((v4.ctl 0).atJoin (M.code r5)) with
                  msg := upd ((v4.ctl 0).atJoin (M.code r5)).msg 4
                    (newestReceived v4.ref 0 (((v4.ctl 0).atJoin (M.code r5)).reg 3)),
                  msgLab := upd ((v4.ctl 0).atJoin (M.code r5)).msgLab 4
                    (joinLabel (((v4.ctl 0).atJoin (M.code r5)).lab 3)
                      (((v4.ctl 0).atJoin (M.code r5)).ctlLab)), taken := upd ((v4.ctl 0).atJoin (M.code r5)).taken 4
                    v4.ref.received.length, pc := ((v4.ctl 0).atJoin (M.code r5)).pc + 1 } (.take 4 3))))] →
        (M.start r5).after (emitted CEv.emit es) = v5.ref := by
      intro es hes
      rw [hes]
      simp only [State.after, List.foldl_cons, List.foldl_nil]
      repeat (rw [apply_touch])
      rw [← href1', ← href2', ← hrefB', ← href3', ← href4', ← href5']
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      v1, v2, vb, v3, v4, v5,
      ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.cons _ hstepB
        (ReachesBy.cons _ hstep3 (ReachesBy.cons _ hstep4 (ReachesBy.cons _ hstep5
          (ReachesBy.refl v5)))))), rfl, rfl, hafter1 _ rfl,
      hout0, hqlabel, hcode, hj3, hctlLab_of, hpc5, hatJoinV4ctl, hctlLabV4, hlab3v4,
      hreg3v4, hrecvlist, hstart4, hend4, ⟨_, hexec3⟩, hdAdef, href1', href2', hrefB',
      href3', href4', href5', hvctl5, hctl4eq, hvctl3, hcap2, hcapB, hcapLab2, hcapLabB, hctl1, hlab1, hshapeLab1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Goal.M1.RefAB
