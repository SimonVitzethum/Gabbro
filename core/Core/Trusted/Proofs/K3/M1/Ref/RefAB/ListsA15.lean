module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB15.ListsA15a

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


theorem r5_run {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hpage : h.pageWords = 512) :
    ∃ dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk cellAsk wAsk visTake dTake cellTake
        wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore visSw dSw
        cellSw wSw shp u,
      ReachesBy (M.step r5 h) (M.init r5)
        (r5Evs dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk cellAsk wAsk visTake dTake
          cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
          visSw dSw cellSw wSw shp) u ∧
      (emitted CEv.emit
        (r5Evs dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk cellAsk wAsk visTake dTake
          cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
          visSw dSw cellSw wSw shp))[18]? = some (.switchDomain 0 1 shp) ∧
      ((M.start r5).after (List.take 18 (emitted CEv.emit
        (r5Evs dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk cellAsk wAsk visTake dTake
          cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
          visSw dSw cellSw wSw shp)))).secretWrites = [(0, 7, 0, 0)] ∧
      ((M.start r5).after (List.take 18 (emitted CEv.emit
        (r5Evs dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk cellAsk wAsk visTake dTake
          cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
          visSw dSw cellSw wSw shp)))).dom 0 = 0 ∧
      (M.decl r5).outside 0 = false ∧ (M.decl r5).qlabel 0 = 1 ∧
      M.code r5 = elaborateText r5 := by
  obtain ⟨es1, dC, cell1, w1, visA, dA, cell2, w2, visBr, dBr, cellBr, wBr, visAsk, dAsk,
      cellAsk, wAsk, visTake, dTake, cellTake, wTake, v1, v2, vb, v3, v4, v5, hreach1, hes1,
      hem, hafter1, hout0, hqlabel, hcode, hj3, hctlLab_of, hpc5, hatJoinV4ctl, hctlLabV4,
      hlab3v4, hreg3v4, hrecvlist, hstart4, hend4, hexec3ex, hdA, href1', href2', hrefB', href3',
      href4', href5', hvctl5, hctl4eq, hvctl3, hcap2, hcapB, hcapLab2, hcapLabB, hctl1, hlab1, hshapeLab1, hdC, hdBr, hcellBr, hwBr, hdAsk, hcellAsk, hwAsk, hdTake, hcellTake, hwTake⟩ := r5_run_a hE hpage
  obtain ⟨l4, hexec3⟩ := hexec3ex
  have hexec3' := hexec3
  cases hexec3' with
  | take m q =>
    have hctl5 : (v5.ctl 0).ctl = [(0, 3)] := by
      rw [hvctl5]
      exact hatJoinV4ctl
    have hatJoinV5ctl : ((v5.ctl 0).atJoin (M.code r5)).ctl = [(0, 3)] := by
      show List.filter (fun e => (M.code r5).joinAt e.2 != some (v5.ctl 0).pc) (v5.ctl 0).ctl = [(0, 3)]
      simp only [hctl5, List.filter_cons, List.filter_nil, hj3, hpc5]; rfl
    have hctlLabV5 : ((v5.ctl 0).atJoin (M.code r5)).ctlLab = 0 :=
      hctlLab_of _ hatJoinV5ctl
    have hmsg5 : (v5.ctl 0).msg 4 = some ⟨0, 1, 7⟩ := by
      rw [hvctl5]; show upd ((v4.ctl 0).atJoin (M.code r5)).msg 4
          (newestReceived v4.ref 0 (((v4.ctl 0).atJoin (M.code r5)).reg 3)) 4 =
        some ⟨0, 1, 7⟩
      rw [updAtSelf, hreg3v4]; simp only [newestReceived, hrecvlist]
      rfl
    have hmsgLab5 : (v5.ctl 0).msgLab 4 = 1 := by
      rw [hvctl5]; show upd ((v4.ctl 0).atJoin (M.code r5)).msgLab 4
          (joinLabel (joinLabel (((v4.ctl 0).atJoin (M.code r5)).lab 3)
            ((newestReceived v4.ref 0 (((v4.ctl 0).atJoin (M.code r5)).reg 3)).elim 0
              Msg.label)) (((v4.ctl 0).atJoin (M.code r5)).ctlLab)) 4 = 1
      rw [updAtSelf, hlab3v4, hctlLabV4, hreg3v4]
      simp only [newestReceived, hrecvlist]
      rfl
    have hstart5' : v5.ref.started 0 = true := by rw [href5']; exact hstart4
    have hend5 : v5.ref.ended 0 = false := by rw [href5']; exact hend4
    have hinstr4 : (M.code r5).instr (v5.ctl 0).pc = some (.msgPayload 2 4) := by
      rw [hpc5, hcode]
      have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 6) (s := .msgPayload (.num 2) (.num 4))
        (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_cons_succ, List.getElem?_cons_zero])
      simpa only [r5, elaborateStmt, elaborateOperand, show r5D.length + 6 = 7 from rfl] using h0
    have hexec4 : ∃ l, Exec h v5.ref 0 ((v5.ctl 0).atJoin (M.code r5))
        (h.dur (.msgPayload 2 4) (v5.uarch (h.timingCell (v5.ref.dom 0)))
          (ctlView (v5.ctl 0) (.msgPayload 2 4)))
        v5.wallTimeline (.msgPayload 2 4) none l := by
      have h0 := Exec.msgPayload (hw := h) (s := v5.ref) (c := 0) (l := (v5.ctl 0).atJoin (M.code r5))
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
        (ctl_atJoin_fields_gen (M.code r5)).2.2.2.2.1 4 |>.trans hmsg5
      have hmsgLabL : ((v5.ctl 0).atJoin (M.code r5)).msgLab 4 = 1 :=
        (ctl_atJoin_fields_gen (M.code r5)).2.2.2.2.2.2.2.1 4 |>.trans hmsgLab5
      have hlab6 : (v6.ctl 0).lab 2 = 1 := by
        rw [hvctl6]; show upd ((v5.ctl 0).atJoin (M.code r5)).lab 2
            (joinLabel (joinLabel
              ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.label)
              (((v5.ctl 0).atJoin (M.code r5)).msgLab 4))
              (((v5.ctl 0).atJoin (M.code r5)).ctlLab)) 2 = 1
        rw [updAtSelf, hmsgL, hmsgLabL, hctlLabV5]
        show joinLabel (joinLabel 1 1) 0 = 1
        rfl
      have hreg26 : (v6.ctl 0).reg 2 = 7 := by
        rw [hvctl6]; show upd ((v5.ctl 0).atJoin (M.code r5)).reg 2
            ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.payload % 2 ^ 64) 2 = 7
        rw [updAtSelf, hmsgL]; rfl
      have hpc6 : (v6.ctl 0).pc = 8 := by
        rw [hvctl6]; show ((v5.ctl 0).atJoin (M.code r5)).pc + 1 = 8
        rw [(ctl_atJoin_fields_gen (M.code r5)).1, hpc5]
      have hctl6 : (v6.ctl 0).ctl = [(0, 3)] := by
        rw [hvctl6]
        exact hatJoinV5ctl
      have hatJoinV6ctl : ((v6.ctl 0).atJoin (M.code r5)).ctl = [(0, 3)] := by
        show List.filter (fun e => (M.code r5).joinAt e.2 != some (v6.ctl 0).pc) (v6.ctl 0).ctl = [(0, 3)]
        simp only [hctl6, List.filter_cons, List.filter_nil, hj3, hpc6]; rfl
      have hctlLabV6 : ((v6.ctl 0).atJoin (M.code r5)).ctlLab = 0 :=
        hctlLab_of _ hatJoinV6ctl
      have hstart6 : v6.ref.started 0 = true := by rw [href6]; exact hstart5'
      have hend6 : v6.ref.ended 0 = false := by rw [href6]; exact hend5
      have hinstr5 : (M.code r5).instr (v6.ctl 0).pc =
          some (.store 1 2 2 .sc 0 1 none) := by
        rw [hpc6, hcode]
        have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 7)
          (s := .store (.num 1) (.num 2) (.num 2) .sc 0 1 none)
          (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_zero])
        simpa only [r5, elaborateStmt, elaborateOperand, Option.map_none, show r5D.length + 7 = 8 from rfl] using h0
      set d5 := (h.dur (.store 1 2 2 .sc 0 1 none) (v6.uarch (h.timingCell (v6.ref.dom 0)))
            (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none))) with hd5def
      have hexec5 : Exec h v6.ref 0 ((v6.ctl 0).atJoin (M.code r5))
          (h.dur (.store 1 2 2 .sc 0 1 none) (v6.uarch (h.timingCell (v6.ref.dom 0)))
            (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none)))
          v6.wallTimeline (.store 1 2 2 .sc 0 1 none)
          (some (.access 0 ⟨0, 0, true⟩
            ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5))
          ((((v6.ctl 0).atJoin (M.code r5)).next)) := by
        have h0 := Exec.store (hw := h) (s := v6.ref) (c := 0)
          (l := (v6.ctl 0).atJoin (M.code r5))
          (d := h.dur (.store 1 2 2 .sc 0 1 none)
            (v6.uarch (h.timingCell (v6.ref.dom 0)))
            (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none)))
          (tl := v6.wallTimeline) 1 2 2 .sc 0 1 none
        have hcapL : ((v6.ctl 0).atJoin (M.code r5)).cap 1 = ⟨0, 0, true⟩ :=
          (ctl_atJoin_fields_gen (M.code r5)).2.2.2.1 1 |>.trans (by
            rw [hvctl6]
            exact (ctl_atJoin_fields_gen (M.code r5)).2.2.2.1 1 |>.trans (by
              rw [hvctl5]
              exact (ctl_atJoin_fields_gen (M.code r5)).2.2.2.1 1 |>.trans (by
                rw [hctl4eq]
                show (v3.ctl 0).cap 1 = ⟨0, 0, true⟩
                rw [hvctl3]
                exact (ctl_atJoin_fields_gen (M.code r5)).2.2.2.1 1 |>.trans (by
                  show ((vb.ctl 0).atJoin (M.code r5)).cap 1 = ⟨0, 0, true⟩
                  rw [(ctl_atJoin_fields_gen (M.code r5)).2.2.2.1 1, hcapB 1,
                    (ctl_atJoin_fields_gen (M.code r5)).2.2.2.1 1]
                  exact hcap2))))
        have hreg2L : ((v6.ctl 0).atJoin (M.code r5)).reg 2 = 7 :=
          (ctl_atJoin_fields_gen (M.code r5)).2.1 2 |>.trans hreg26
        have hlab2L : ((v6.ctl 0).atJoin (M.code r5)).lab 2 = 1 :=
          (ctl_atJoin_fields_gen (M.code r5)).2.2.1 2 |>.trans hlab6
        have hcapLabL : ((v6.ctl 0).atJoin (M.code r5)).capLab 1 = 0 :=
          (ctl_atJoin_fields_gen (M.code r5)).2.2.2.2.2.2.1 1 |>.trans (by
            rw [hvctl6]
            exact (ctl_atJoin_fields_gen (M.code r5)).2.2.2.2.2.2.1 1 |>.trans (by
              rw [hvctl5]
              exact (ctl_atJoin_fields_gen (M.code r5)).2.2.2.2.2.2.1 1 |>.trans (by
                rw [hctl4eq]
                show (v3.ctl 0).capLab 1 = 0
                rw [hvctl3]
                exact (ctl_atJoin_fields_gen (M.code r5)).2.2.2.2.2.2.1 1 |>.trans (by
                  show ((vb.ctl 0).atJoin (M.code r5)).capLab 1 = 0
                  rw [(ctl_atJoin_fields_gen (M.code r5)).2.2.2.2.2.2.1 1, hcapLabB 1]
                  exact (ctl_atJoin_fields_gen (M.code r5)).2.2.2.2.2.2.1 1 |>.trans (by
                    simp only [hcapLab2,
                      (ctl_atJoin_fields hctl1 (M.code r5)).2.2.1 0 |>.trans (hlab1 0),
                      (ctl_atJoin_fields hctl1 (M.code r5)).2.2.2.2.2.2.2.2.2.2,
                      hshapeLab1, joinLabel_zero_right, joinLabel_zero_left])))))
        have hctlLabL : ((v6.ctl 0).atJoin (M.code r5)).ctlLab = 0 :=
          hctlLabV6
        simp only [Ctl.addr, hcapL, hreg2L, hlab2L, hcapLabL,
          hctlLabL, authMsg, joinLabel, Nat.zero_or, Nat.or_zero,
          Nat.or_assoc, Nat.or_self, Nat.zero_add, Nat.zero_mod] at h0
        exact h0
      have hstart7 : v6.ref.started 0 = true := hstart6
      obtain ⟨v7, hstep7, hvctl7, -, href7⟩ := act_from (M := M) (p := r5) (h := h)
        (u := v6) (c := 0) (instr := .store 1 2 2 .sc 0 1 none)
        (r := some (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5))
        (l := (((v6.ctl 0).atJoin (M.code r5)).next))
        (not_codeFinal_of hstart6 hend6 hout0) hout0 hstart6 hend6 hinstr5 hexec5
      have hstart7' : v7.ref.started 0 = true := by rw [href7]; exact hstart6
      have hend7 : v7.ref.ended 0 = false := by rw [href7]; exact hend6
      have hpc7 : (v7.ctl 0).pc = 9 := by
        rw [hvctl7]; show ((v6.ctl 0).atJoin (M.code r5)).pc + 1 = 9
        rw [(ctl_atJoin_fields_gen (M.code r5)).1, hpc6]
      have hinstr6 : (M.code r5).instr (v7.ctl 0).pc = some (.switchDomain 1) := by
        rw [hpc7, hcode]
        have h0 := elaborateText_printTextOf_instr r5_textOk r5_ne (i := 8) (s := .switchDomain 1)
          (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_zero])
        simpa only [r5, elaborateStmt, elaborateOperand, show r5D.length + 8 = 9 from rfl] using h0
      have hexec6 : Exec h v7.ref 0 ((v7.ctl 0).atJoin (M.code r5))
          (h.dur (.switchDomain 1) (v7.uarch (h.timingCell (v7.ref.dom 0)))
            (ctlView (v7.ctl 0) (.switchDomain 1)))
          v7.wallTimeline (.switchDomain 1) (some (.switchDomain 0 1 (((v7.ctl 0).atJoin (M.code r5)).ctlLab)))
          (((v7.ctl 0).atJoin (M.code r5)).cleared) :=
        Exec.switchDomain 1
      obtain ⟨v8, hstep8, -, -, -⟩ := act_from (M := M) (p := r5) (h := h)
        (u := v7) (c := 0) (instr := .switchDomain 1) (r := some (.switchDomain 0 1 (((v7.ctl 0).atJoin (M.code r5)).ctlLab)))
        (l := (((v7.ctl 0).atJoin (M.code r5)).cleared))
        (not_codeFinal_of hstart7' hend7 hout0) hout0 hstart7' hend7 hinstr6 hexec6
      have hdom6 : v6.ref.dom 0 = 0 := by
        rw [href6, href5', href4', href3', hrefB', href2', href1']
        show domainsOfText (printTextOf r5D r5S) 0 = 0
        rw [domainsOfText_printTextOf r5_declPrintable r5_textOk r5_ne]
        rfl
      have hdom7 : v7.ref.dom 0 = 0 := by
        rw [href7, (apply_tick_fields _ 0 _ _).2.2.2.2.1]; exact hdom6
      have hsw6 : v6.ref.secretWrites = [] := by rw [href6, href5', href4', href3', hrefB', href2', href1']; rfl
      have hsw7 : v7.ref.secretWrites = [(0, 7, 0, 0)] := by
        rw [href7]
        show (Step.apply (Step.apply v6.ref
          (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5))
          (.tick 0 _ _)).secretWrites = [(0, 7, 0, 0)]
        rw [apply_tick_secretWrites]
        show (v6.ref.dom 0, 7, 0, 0) :: v6.ref.secretWrites = [(0, 7, 0, 0)]
        rw [hdom6, hsw6]
      have href6' : v6.ref = Step.apply v5.ref
          (.tick 0 (h.dur (.msgPayload 2 4) (v5.uarch (h.timingCell (v5.ref.dom 0)))
            (ctlView (v5.ctl 0) (.msgPayload 2 4))) (Instr.msgPayload 2 4).readsArrival) := href6
      have href7' : v7.ref = Step.apply (Step.apply v6.ref
          (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5))
          (.tick 0 (h.dur (.store 1 2 2 .sc 0 1 none) (v6.uarch (h.timingCell (v6.ref.dom 0)))
            (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none)))
            (Instr.store 1 2 2 .sc 0 1 none).readsArrival) := href7
      have hstate : ∀ es : List (Option CEv), List.take 18 (emitted CEv.emit es) =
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
                    v4.ref.received.length, pc := ((v4.ctl 0).atJoin (M.code r5)).pc + 1 } (.take 4 3)))),
            (.tick 0 (h.dur (.msgPayload 2 4) (v5.uarch (h.timingCell (v5.ref.dom 0)))
              (ctlView (v5.ctl 0) (.msgPayload 2 4))) (Instr.msgPayload 2 4).readsArrival),
            (.touch 0 (h.timingCell (v5.ref.dom 0))
              (h.touch (v5.uarch (h.timingCell (v5.ref.dom 0)))
                (.msgPayload 2 4) (touchOf (v5.ctl 0)
                  ((((v5.ctl 0).atJoin (M.code r5))).set 2
                    ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.payload)
                    (joinLabel (joinLabel
                      ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.label)
                      (((v5.ctl 0).atJoin (M.code r5)).msgLab 4))
                      (((v5.ctl 0).atJoin (M.code r5)).ctlLab))).next
                  (.msgPayload 2 4)))), (.access 0 ⟨0, 0, true⟩
              ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5),
            (.tick 0 (h.dur (.store 1 2 2 .sc 0 1 none) (v6.uarch (h.timingCell (v6.ref.dom 0)))
              (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none))) (Instr.store 1 2 2 .sc 0 1 none).readsArrival),
            (.touch 0 (h.timingCell (v6.ref.dom 0))
              (h.touch (v6.uarch (h.timingCell (v6.ref.dom 0)))
                (.store 1 2 2 .sc 0 1 none)
                (touchOf (v6.ctl 0) (((v6.ctl 0).atJoin (M.code r5)).next)
                  (.store 1 2 2 .sc 0 1 none))))] →
          (M.start r5).after (List.take 18 (emitted CEv.emit es)) = v7.ref := by
        intro es hes
        rw [hes]
        have hsplit : [            (.tick 0 (h.dur (.const 0 512) ((M.init r5).uarch (h.timingCell ((M.init r5).ref.dom 0)))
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
                    v4.ref.received.length, pc := ((v4.ctl 0).atJoin (M.code r5)).pc + 1 } (.take 4 3)))),
            (.tick 0 (h.dur (.msgPayload 2 4) (v5.uarch (h.timingCell (v5.ref.dom 0)))
              (ctlView (v5.ctl 0) (.msgPayload 2 4))) (Instr.msgPayload 2 4).readsArrival),
            (.touch 0 (h.timingCell (v5.ref.dom 0))
              (h.touch (v5.uarch (h.timingCell (v5.ref.dom 0)))
                (.msgPayload 2 4) (touchOf (v5.ctl 0)
                  ((((v5.ctl 0).atJoin (M.code r5))).set 2
                    ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.payload)
                    (joinLabel (joinLabel
                      ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.label)
                      (((v5.ctl 0).atJoin (M.code r5)).msgLab 4))
                      (((v5.ctl 0).atJoin (M.code r5)).ctlLab))).next
                  (.msgPayload 2 4)))), (.access 0 ⟨0, 0, true⟩
              ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5),
            (.tick 0 (h.dur (.store 1 2 2 .sc 0 1 none) (v6.uarch (h.timingCell (v6.ref.dom 0)))
              (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none))) (Instr.store 1 2 2 .sc 0 1 none).readsArrival),
            (.touch 0 (h.timingCell (v6.ref.dom 0))
              (h.touch (v6.uarch (h.timingCell (v6.ref.dom 0)))
                (.store 1 2 2 .sc 0 1 none)
                (touchOf (v6.ctl 0) (((v6.ctl 0).atJoin (M.code r5)).next)
                  (.store 1 2 2 .sc 0 1 none))))] =
            emitted CEv.emit es1 ++
              [(.tick 0 (h.dur (.msgPayload 2 4) (v5.uarch (h.timingCell (v5.ref.dom 0)))
              (ctlView (v5.ctl 0) (.msgPayload 2 4))) (Instr.msgPayload 2 4).readsArrival),
            (.touch 0 (h.timingCell (v5.ref.dom 0))
              (h.touch (v5.uarch (h.timingCell (v5.ref.dom 0)))
                (.msgPayload 2 4) (touchOf (v5.ctl 0)
                  ((((v5.ctl 0).atJoin (M.code r5))).set 2
                    ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.payload)
                    (joinLabel (joinLabel
                      ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.label)
                      (((v5.ctl 0).atJoin (M.code r5)).msgLab 4))
                      (((v5.ctl 0).atJoin (M.code r5)).ctlLab))).next
                  (.msgPayload 2 4)))), (.access 0 ⟨0, 0, true⟩
              ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5),
            (.tick 0 (h.dur (.store 1 2 2 .sc 0 1 none) (v6.uarch (h.timingCell (v6.ref.dom 0)))
              (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none))) (Instr.store 1 2 2 .sc 0 1 none).readsArrival),
            (.touch 0 (h.timingCell (v6.ref.dom 0))
              (h.touch (v6.uarch (h.timingCell (v6.ref.dom 0)))
                (.store 1 2 2 .sc 0 1 none)
                (touchOf (v6.ctl 0) (((v6.ctl 0).atJoin (M.code r5)).next)
                  (.store 1 2 2 .sc 0 1 none))))] := by
          rw [hem]; rfl
        have happ : ∀ (s : State) (l1 l2 : Run), s.after (l1 ++ l2) = (s.after l1).after l2 :=
          fun s l1 l2 => List.foldl_append ..
        rw [hsplit, happ, hafter1]
        simp only [State.after, List.foldl_cons, List.foldl_nil]
        repeat (rw [apply_touch])
        rw [← href6', ← href7']
      have happR : ∀ {s t u : CSys} {l1 l2 : List (Option CEv)},
          ReachesBy (M.step r5 h) s l1 t → ReachesBy (M.step r5 h) t l2 u →
          ReachesBy (M.step r5 h) s (l1 ++ l2) u := by
        intro s t u l1 l2 h1 h2
        induction h1 with
        | refl => exact h2
        | cons e hstep _ ih => exact ReachesBy.cons _ hstep (ih h2)
      have hsplitR : ∀ (visMsg visStore visSw : Bool)
            (dMsg cellMsg wMsg dStore cellStore wStore dSw cellSw wSw shp : Nat),
          (r5Evs dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk cellAsk wAsk
            visTake dTake cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore
            wStore visSw dSw cellSw wSw shp) =
          es1 ++ [some (.act 0 none visMsg dMsg cellMsg wMsg (Instr.msgPayload 2 4).readsArrival),
            some (.act 0 (some (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none dStore))
              visStore dStore cellStore wStore (Instr.store 1 2 2 .sc 0 1 none).readsArrival),
            some (.act 0 (some (.switchDomain 0 1 shp)) visSw dSw cellSw wSw
              (Instr.switchDomain 1).readsArrival)] := by
        intro visMsg visStore visSw dMsg cellMsg wMsg dStore cellStore wStore dSw cellSw wSw shp
        rw [hes1]
        simp only [r5Evs]
        exact rfl
      refine ⟨
        dC, cell1, w1, visA, dA, cell2, w2, visBr, dBr, cellBr, wBr, visAsk, dAsk, cellAsk,
        wAsk, visTake, dTake, cellTake, wTake,
        (visibleTo v5.ref none),
        (h.dur (.msgPayload 2 4) (v5.uarch (h.timingCell (v5.ref.dom 0))) (ctlView (v5.ctl 0) (.msgPayload 2 4))),
        (h.timingCell (v5.ref.dom 0)), (h.touch (v5.uarch (h.timingCell (v5.ref.dom 0)))
                (.msgPayload 2 4) (touchOf (v5.ctl 0)
                  ((((v5.ctl 0).atJoin (M.code r5))).set 2
                    ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.payload)
                    (joinLabel (joinLabel
                      ((((v5.ctl 0).atJoin (M.code r5)).msg 4).elim 0 Msg.label)
                      (((v5.ctl 0).atJoin (M.code r5)).msgLab 4))
                      (((v5.ctl 0).atJoin (M.code r5)).ctlLab))).next
                  (.msgPayload 2 4))),
        (visibleTo v6.ref (some (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none d5))),
        (h.dur (.store 1 2 2 .sc 0 1 none) (v6.uarch (h.timingCell (v6.ref.dom 0))) (ctlView (v6.ctl 0) (.store 1 2 2 .sc 0 1 none))),
        (h.timingCell (v6.ref.dom 0)),
        (h.touch (v6.uarch (h.timingCell (v6.ref.dom 0))) (.store 1 2 2 .sc 0 1 none) (touchOf (v6.ctl 0) (((v6.ctl 0).atJoin (M.code r5)).next) (.store 1 2 2 .sc 0 1 none))),
        (visibleTo v7.ref (some (.switchDomain 0 1 (((v7.ctl 0).atJoin (M.code r5)).ctlLab)))),
        (h.dur (.switchDomain 1) (v7.uarch (h.timingCell (v7.ref.dom 0))) (ctlView (v7.ctl 0) (.switchDomain 1))),
        (h.timingCell (v7.ref.dom 0)),
        (h.touch (v7.uarch (h.timingCell (v7.ref.dom 0))) (.switchDomain 1) (touchOf (v7.ctl 0) (((v7.ctl 0).atJoin (M.code r5)).cleared) (.switchDomain 1))), (((v7.ctl 0).atJoin (M.code r5)).ctlLab), v8,
        by rw [hsplitR]; exact happR hreach1 (ReachesBy.cons _ hstep6 (ReachesBy.cons _ hstep7 (ReachesBy.cons _ hstep8 (ReachesBy.refl v8)))),
        by rfl,
        by convert hsw7 using 2; exact hstate _ (by rw [hdC, hdBr, hcellBr, hwBr, hdAsk, hcellAsk, hwAsk, hdTake, hcellTake, hwTake, hdA]; exact rfl),
        by convert hdom7 using 2; exact hstate _ (by rw [hdC, hdBr, hcellBr, hwBr, hdAsk, hcellAsk, hwAsk, hdTake, hcellTake, hwTake, hdA]; exact rfl),
        hout0, hqlabel, hcode⟩

end Gabbro.Core.Goal.M1.RefAB
