module

public import Core.Trusted.Proofs.K3.M1.RefAB.ListsA13

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The stored-label refuter over machine A (NV:228 index 24), refactored: the
  run (ask, answer, take, payload, labelled store into the empty handle) is
  `r24_run`; the index theorem closes it in `k3m1_nv228_j24`.
-/

/-- The run of the stored-label refuter: the answer of label `1` taken into a
    register and stored through the empty handle, with the pre-store state
    cell-free. -/
theorem r24_run {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw} :
    ∃ es d u, ReachesBy (M.step r24 h) (M.init r24) es u ∧
      (emitted CEv.emit es)[8]? =
        some (.access 0 noCap ⟨0, .write, 0, .sc, 7, none, 1, 0, 1⟩ none d) ∧
      ((M.start r24).after (List.take 8 (emitted CEv.emit es))).cells =
        fun _ => none := by
  have hout0 : (M.decl r24).outside 0 = false := by
    show (Decl.ofText (printTextOf r24D r24S)).outside 0 = false
    rw [decl_outside_printTextOf r24_declPrintable r24_textOk r24_ne]
    rfl
  have hqlabel : (M.decl r24).qlabel 0 = 1 := by
    show labelOfText (printTextOf r24D r24S) 0 = 1
    rw [labelOfText_printTextOf r24_declPrintable r24_textOk r24_ne]
    rfl
  have hcode : M.code r24 = elaborateText r24 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r24D r24S) = []
      rw [devicesOfText_printTextOf r24_declPrintable r24_textOk r24_ne]
      rfl)
  have hpc0 : ((M.init r24).ctl 0).pc = 1 := by
    have h1 : ((M.init r24).ctl 0).pc = (M.code r24).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default r24_declPrintable r24_textOk r24_ne 0 (by
      simp only [r24D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr0 : (M.code r24).instr ((M.init r24).ctl 0).pc = some (.ask 0) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r24_textOk r24_ne (i := 0)
      (s := .ask (.num 0)) (by simp only [r24S, List.getElem?_cons_zero])
    simpa only [r24, elaborateStmt, elaborateOperand,
      show r24D.length + 0 = 1 from rfl] using h0
  have hexec0 : Exec h (M.init r24).ref 0 (((M.init r24).ctl 0).atJoin (M.code r24))
      (h.dur (.ask 0) ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0)))
        (ctlView ((M.init r24).ctl 0) (.ask 0)))
      (M.init r24).wallTimeline (.ask 0) (some (.ask 0 0))
      ((((M.init r24).ctl 0).atJoin (M.code r24)).next) := by
    have h0 : Exec h (M.init r24).ref 0 (((M.init r24).ctl 0).atJoin (M.code r24))
        (h.dur (.ask 0) ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0)))
          (ctlView ((M.init r24).ctl 0) (.ask 0)))
        (M.init r24).wallTimeline (.ask 0)
        (some (.ask 0 ((((M.init r24).ctl 0).atJoin (M.code r24)).reg 0)))
        ((((M.init r24).ctl 0).atJoin (M.code r24)).next) := Exec.ask 0
    rw [(init_atJoin_fields (M := M) (p := r24) 0).2.1] at h0
    exact h0
  obtain ⟨v1, hstep1, hvctl1, -, href1⟩ := act_from (M := M) (p := r24) (h := h)
    (u := M.init r24) (c := 0) (instr := .ask 0) (r := some (.ask 0 0))
    (l := (((M.init r24).ctl 0).atJoin (M.code r24)).next)
    (not_codeFinal_of rfl rfl hout0) hout0 rfl rfl hinstr0 hexec0
  have hstart1 : v1.ref.started 0 = true := by
    rw [href1]
    show (Step.apply (Step.apply (M.init r24).ref (.ask 0 0)) (.tick 0 _ _)).started 0 = true
    rw [(apply_tick_fields _ 0 _ _).2.2.1]
    rfl
  have hend1 : v1.ref.ended 0 = false := by
    rw [href1]
    show (Step.apply (Step.apply (M.init r24).ref (.ask 0 0)) (.tick 0 _ _)).ended 0 = false
    rw [(apply_tick_fields _ 0 _ _).2.2.2.1]
    rfl
  obtain ⟨v2, hstep2, href2, hctl2eq, -⟩ := env_from (M := M) (p := r24) (h := h)
    (u := v1) (r := .recv 0 ⟨0, 1, 7⟩)
    (Or.inr (Or.inr ⟨0, ⟨0, 1, 7⟩, rfl⟩))
    ⟨hstart1, hqlabel.symm, show (7 : Nat) < 2 ^ 64 from by have h22 := pow64_ge_22; omega⟩
  have hpc1 : (v1.ctl 0).pc = 2 := by
    rw [hvctl1]
    show (((M.init r24).ctl 0).atJoin (M.code r24)).pc + 1 = 2
    rw [(init_atJoin_fields (M := M) (p := r24) 0).1]
    exact congrArg (· + 1) hpc0
  have hctl1 : (v1.ctl 0).ctl = [] := by
    rw [hvctl1]
    exact (init_atJoin_fields (M := M) (p := r24) 0).2.2.2.2.2.2.2.2.2
  have hctlv2 : (v2.ctl 0).ctl = [] := by
    rw [hctl2eq]
    exact hctl1
  have hpcv2 : (v2.ctl 0).pc = 2 := by
    rw [hctl2eq]
    exact hpc1
  have hinstr2 : (M.code r24).instr (v2.ctl 0).pc = some (.take 1 0) := by
    rw [hpcv2, hcode]
    have h0 := elaborateText_printTextOf_instr r24_textOk r24_ne (i := 1)
      (s := .take (.num 1) (.num 0))
      (by simp only [r24S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r24, elaborateStmt, elaborateOperand,
      show r24D.length + 1 = 2 from rfl] using h0
  have hexec2 : ∃ l, Exec h v2.ref 0 ((v2.ctl 0).atJoin (M.code r24))
      (h.dur (.take 1 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
        (ctlView (v2.ctl 0) (.take 1 0)))
      v2.wallTimeline (.take 1 0) none l := by
    have h0 := Exec.take (hw := h) (s := v2.ref) (c := 0)
      (l := (v2.ctl 0).atJoin (M.code r24))
      (d := h.dur (.take 1 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
        (ctlView (v2.ctl 0) (.take 1 0)))
      (tl := v2.wallTimeline) 1 0
    exact ⟨_, h0⟩
  obtain ⟨l3, hexec2⟩ := hexec2
  have hexec2' := hexec2
  cases hexec2' with
  | take m q =>
    have hstart2 : v2.ref.started 0 = true := by
      rw [href2]
      show (Step.apply v1.ref (.recv 0 (⟨0, 1, 7⟩ : Msg))).started 0 = true
      exact hstart1
    have hend2 : v2.ref.ended 0 = false := by
      rw [href2]
      show (Step.apply v1.ref (.recv 0 (⟨0, 1, 7⟩ : Msg))).ended 0 = false
      exact hend1
    obtain ⟨v3, hstep3, hvctl3, -, href3⟩ := act_from (M := M) (p := r24) (h := h)
      (u := v2) (c := 0) (instr := .take 1 0) (r := none)
      (not_codeFinal_of hstart2 hend2 hout0) hout0 hstart2 hend2 hinstr2 hexec2
    have hpc3 : (v3.ctl 0).pc = 3 := by
      rw [hvctl3]
      show ((v2.ctl 0).atJoin (M.code r24)).pc + 1 = 3
      rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlv2 (M.code r24)).1, hpcv2]
    have hctl3 : (v3.ctl 0).ctl = [] := by
      rw [hvctl3]
      exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlv2 (M.code r24)).2.2.2.2.2.2.2.2.2.1
    have hv1reg0 : (v1.ctl 0).reg 0 = 0 := by
      rw [hvctl1]
      exact (init_atJoin_fields (M := M) (p := r24) 0).2.1
    have hv2reg0 : (v2.ctl 0).reg 0 = 0 := by
      rw [hctl2eq]
      exact hv1reg0
    have hregL : ((v2.ctl 0).atJoin (M.code r24)).reg 0 = 0 :=
      (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlv2 (M.code r24)).2.1 0 |>.trans hv2reg0
    have hv1recv : v1.ref.received = [] := by
      rw [href1]
      show (Step.apply (M.init r24).ref (.ask 0 0)).received = []
      rfl
    have hrecvlist : v2.ref.received = [(0, (⟨0, 1, 7⟩ : Msg))] := by
      rw [href2, apply_recv_fields, hv1recv]
      rfl
    have hmsg3 : (v3.ctl 0).msg 1 = some ⟨0, 1, 7⟩ := by
      rw [hvctl3]
      show upd ((v2.ctl 0).atJoin (M.code r24)).msg 1
          (newestReceived v2.ref 0 (((v2.ctl 0).atJoin (M.code r24)).reg 0)) 1 =
        some ⟨0, 1, 7⟩
      rw [updAtSelf, hregL]
      simp only [newestReceived, hrecvlist]
      rfl
    have hinstr3 : (M.code r24).instr (v3.ctl 0).pc = some (.msgPayload 2 1) := by
      rw [hpc3, hcode]
      have h0 := elaborateText_printTextOf_instr r24_textOk r24_ne (i := 2)
        (s := .msgPayload (.num 2) (.num 1))
        (by simp only [r24S, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_cons_zero])
      simpa only [r24, elaborateStmt, elaborateOperand,
        show r24D.length + 2 = 3 from rfl] using h0
    have hexec3 : ∃ l, Exec h v3.ref 0 ((v3.ctl 0).atJoin (M.code r24))
        (h.dur (.msgPayload 2 1) (v3.uarch (h.timingCell (v3.ref.dom 0)))
          (ctlView (v3.ctl 0) (.msgPayload 2 1)))
        v3.wallTimeline (.msgPayload 2 1) none l := by
      have h0 := Exec.msgPayload (hw := h) (s := v3.ref) (c := 0)
        (l := (v3.ctl 0).atJoin (M.code r24))
        (d := h.dur (.msgPayload 2 1) (v3.uarch (h.timingCell (v3.ref.dom 0)))
          (ctlView (v3.ctl 0) (.msgPayload 2 1)))
        (tl := v3.wallTimeline) 2 1
      exact ⟨_, h0⟩
    obtain ⟨l4, hexec3⟩ := hexec3
    have hexec3' := hexec3
    cases hexec3' with
    | msgPayload r m =>
      have hstart3 : v3.ref.started 0 = true := by
        rw [href3]
        show (Step.apply v2.ref (.tick 0 _ _)).started 0 = true
        rw [(apply_tick_fields _ 0 _ _).2.2.1]
        exact hstart2
      have hend3 : v3.ref.ended 0 = false := by
        rw [href3]
        show (Step.apply v2.ref (.tick 0 _ _)).ended 0 = false
        rw [(apply_tick_fields _ 0 _ _).2.2.2.1]
        exact hend2
      obtain ⟨v4, hstep4, hvctl4, -, href4⟩ := act_from (M := M) (p := r24) (h := h)
        (u := v3) (c := 0) (instr := .msgPayload 2 1) (r := none)
        (not_codeFinal_of hstart3 hend3 hout0) hout0 hstart3 hend3 hinstr3 hexec3
      have hv1lab0 : (v1.ctl 0).lab 0 = 0 := by
        rw [hvctl1]
        exact (init_atJoin_fields (M := M) (p := r24) 0).2.2.2.2.1
      have hv2lab0 : (v2.ctl 0).lab 0 = 0 := by
        rw [hctl2eq]
        exact hv1lab0
      have hlabv2L : ((v2.ctl 0).atJoin (M.code r24)).lab 0 = 0 :=
        (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlv2 (M.code r24)).2.2.1 0 |>.trans hv2lab0
      have hctlLabv2 : ((v2.ctl 0).atJoin (M.code r24)).ctlLab = 0 :=
        (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlv2 (M.code r24)).2.2.2.2.2.2.2.2.2.2
      have hmsgL : ((v3.ctl 0).atJoin (M.code r24)).msg 1 = some ⟨0, 1, 7⟩ :=
        (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl3 (M.code r24)).2.2.2.2.1 1 |>.trans hmsg3
      have hmsgLabL : ((v3.ctl 0).atJoin (M.code r24)).msgLab 1 = 0 := by
        have h1 : (v3.ctl 0).msgLab 1 = 0 := by
          rw [hvctl3]
          show upd ((v2.ctl 0).atJoin (M.code r24)).msgLab 1
              (joinLabel (((v2.ctl 0).atJoin (M.code r24)).lab 0)
                (((v2.ctl 0).atJoin (M.code r24)).ctlLab)) 1 = 0
          rw [updAtSelf, hlabv2L, hctlLabv2, joinLabel_zero_right]
        exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl3 (M.code r24)).2.2.2.2.2.2.2.1 1 |>.trans h1
      have hctlLabL : ((v3.ctl 0).atJoin (M.code r24)).ctlLab = 0 :=
        (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl3 (M.code r24)).2.2.2.2.2.2.2.2.2.2
      have hlab2 : (v4.ctl 0).lab 2 = 1 := by
        rw [hvctl4]
        show upd ((v3.ctl 0).atJoin (M.code r24)).lab 2
            (joinLabel (joinLabel
              ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.label)
              (((v3.ctl 0).atJoin (M.code r24)).msgLab 1))
              (((v3.ctl 0).atJoin (M.code r24)).ctlLab)) 2 = 1
        rw [updAtSelf, hmsgL, hmsgLabL, hctlLabL]
        try rfl
      have hpc4 : (v4.ctl 0).pc = 4 := by
        rw [hvctl4]
        show ((v3.ctl 0).atJoin (M.code r24)).pc + 1 = 4
        rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl3 (M.code r24)).1, hpc3]
      have hctl4 : (v4.ctl 0).ctl = [] := by
        rw [hvctl4]
        exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl3 (M.code r24)).2.2.2.2.2.2.2.2.2.1
      have hinstr4 : (M.code r24).instr (v4.ctl 0).pc =
          some (.store 0 0 2 .sc 0 1 none) := by
        rw [hpc4, hcode]
        have h0 := elaborateText_printTextOf_instr r24_textOk r24_ne (i := 3)
          (s := .store (.num 0) (.num 0) (.num 2) .sc 0 1 none)
          (by simp only [r24S, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_zero])
        simpa only [r24, elaborateStmt, elaborateOperand, Option.map_none,
          show r24D.length + 3 = 4 from rfl] using h0
      have hexec4 : ∃ d, Exec h v4.ref 0 ((v4.ctl 0).atJoin (M.code r24))
          (h.dur (.store 0 0 2 .sc 0 1 none) (v4.uarch (h.timingCell (v4.ref.dom 0)))
            (ctlView (v4.ctl 0) (.store 0 0 2 .sc 0 1 none)))
          v4.wallTimeline (.store 0 0 2 .sc 0 1 none)
          (some (.access 0 noCap ⟨0, .write, 0, .sc, 7, none, 1, 0, 1⟩ none d))
          ((((v4.ctl 0).atJoin (M.code r24)).next)) := by
        refine ⟨h.dur (.store 0 0 2 .sc 0 1 none) (v4.uarch (h.timingCell (v4.ref.dom 0)))
          (ctlView (v4.ctl 0) (.store 0 0 2 .sc 0 1 none)), ?_⟩
        have h0 := Exec.store (hw := h) (s := v4.ref) (c := 0)
          (l := (v4.ctl 0).atJoin (M.code r24))
          (d := h.dur (.store 0 0 2 .sc 0 1 none) (v4.uarch (h.timingCell (v4.ref.dom 0)))
            (ctlView (v4.ctl 0) (.store 0 0 2 .sc 0 1 none)))
          (tl := v4.wallTimeline) 0 0 2 .sc 0 1 none
        have hcapL : ((v4.ctl 0).atJoin (M.code r24)).cap 0 = noCap :=
          (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl4 (M.code r24)).2.2.2.1 0 |>.trans (by
            rw [hvctl4]
            exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl3 (M.code r24)).2.2.2.1 0 |>.trans (by
              rw [hvctl3]
              exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlv2 (M.code r24)).2.2.2.1 0 |>.trans (by
                rw [hctl2eq]
                exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1 (M.code r24)).2.2.2.1 0 |>.trans (by
                  rw [hvctl1]
                  exact (init_atJoin_fields (M := M) (p := r24) 0).2.2.1))))
        have hreg0L : ((v4.ctl 0).atJoin (M.code r24)).reg 0 = 0 :=
          (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl4 (M.code r24)).2.1 0 |>.trans (by
            rw [hvctl4]
            show upd ((v3.ctl 0).atJoin (M.code r24)).reg 2
                ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.payload %
                  2 ^ 64) 0 = 0
            rw [updAtOther _ _ (show (0 : Nat) ≠ 2 by omega)]
            exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl3 (M.code r24)).2.1 0 |>.trans (by
              rw [hvctl3]
              exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlv2 (M.code r24)).2.1 0 |>.trans (by
                rw [hctl2eq]
                show (v1.ctl 0).reg 0 = 0
                rw [hvctl1]
                exact (init_atJoin_fields (M := M) (p := r24) 0).2.1)))
        have hreg2L : ((v4.ctl 0).atJoin (M.code r24)).reg 2 = 7 :=
          (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl4 (M.code r24)).2.1 2 |>.trans (by
            rw [hvctl4]
            show upd ((v3.ctl 0).atJoin (M.code r24)).reg 2
                ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.payload % 2 ^ 64) 2 = 7
            rw [updAtSelf, hmsgL]
            rfl)
        have hlabL : ((v4.ctl 0).atJoin (M.code r24)).lab 2 = 1 :=
          (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl4 (M.code r24)).2.2.1 2 |>.trans hlab2
        have hlab0L : ((v4.ctl 0).atJoin (M.code r24)).lab 0 = 0 :=
          (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl4 (M.code r24)).2.2.1 0 |>.trans (by
            rw [hvctl4]
            show upd ((v3.ctl 0).atJoin (M.code r24)).lab 2
                (joinLabel (joinLabel
                  ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.label)
                  (((v3.ctl 0).atJoin (M.code r24)).msgLab 1))
                  (((v3.ctl 0).atJoin (M.code r24)).ctlLab)) 0 = 0
            rw [updAtOther _ _ (show (0 : Nat) ≠ 2 by omega)]
            exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl3 (M.code r24)).2.2.1 0 |>.trans (by
              rw [hvctl3]
              exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlv2 (M.code r24)).2.2.1 0 |>.trans (by
                rw [hctl2eq]
                show (v1.ctl 0).lab 0 = 0
                rw [hvctl1]
                exact (init_atJoin_fields (M := M) (p := r24) 0).2.2.2.2.1)))
        have hcapLab0L : ((v4.ctl 0).atJoin (M.code r24)).capLab 0 = 0 :=
          (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl4 (M.code r24)).2.2.2.2.2.2.1 0 |>.trans (by
            rw [hvctl4]
            exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl3 (M.code r24)).2.2.2.2.2.2.1 0 |>.trans (by
              rw [hvctl3]
              exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlv2 (M.code r24)).2.2.2.2.2.2.1 0 |>.trans (by
                rw [hctl2eq]
                show (v1.ctl 0).capLab 0 = 0
                rw [hvctl1]
                exact (init_atJoin_fields (M := M) (p := r24) 0).2.2.2.2.2.2.1)))
        have hctlLabL : ((v4.ctl 0).atJoin (M.code r24)).ctlLab = 0 :=
          (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl4 (M.code r24)).2.2.2.2.2.2.2.2.2.2
        simp only [Ctl.addr, hcapL, hreg2L, hreg0L, hlabL, hlab0L, hcapLab0L, hctlLabL, noCap,
          authMsg, joinLabel_zero_right, joinLabel_zero_left, Nat.zero_add,
          Nat.zero_mod] at h0
        exact h0
      obtain ⟨d4, hexec4⟩ := hexec4
      have hstart4 : v4.ref.started 0 = true := by
        rw [href4]
        show (Step.apply v3.ref (.tick 0 _ _)).started 0 = true
        rw [(apply_tick_fields _ 0 _ _).2.2.1]
        exact hstart3
      have hend4 : v4.ref.ended 0 = false := by
        rw [href4]
        show (Step.apply v3.ref (.tick 0 _ _)).ended 0 = false
        rw [(apply_tick_fields _ 0 _ _).2.2.2.1]
        exact hend3
      obtain ⟨v5, hstep5, -, -, -⟩ := act_from (M := M) (p := r24) (h := h)
        (u := v4) (c := 0) (instr := .store 0 0 2 .sc 0 1 none)
        (r := some (.access 0 noCap ⟨0, .write, 0, .sc, 7, none, 1, 0, 1⟩ none d4))
        (l := ((((v4.ctl 0).atJoin (M.code r24)).next)))
        (not_codeFinal_of hstart4 hend4 hout0) hout0 hstart4 hend4 hinstr4 hexec4
      have href1' : v1.ref = Step.apply (Step.apply (M.start r24) (.ask 0 0))
          (.tick 0 (h.dur (.ask 0) ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0)))
            (ctlView ((M.init r24).ctl 0) (.ask 0))) (Instr.ask 0).readsArrival) := href1
      have href3' : v3.ref = Step.apply v2.ref
          (.tick 0 (h.dur (.take 1 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
            (ctlView (v2.ctl 0) (.take 1 0))) (Instr.take 1 0).readsArrival) := href3
      have href4' : v4.ref = Step.apply v3.ref
          (.tick 0 (h.dur (.msgPayload 2 1) (v3.uarch (h.timingCell (v3.ref.dom 0)))
            (ctlView (v3.ctl 0) (.msgPayload 2 1))) (Instr.msgPayload 2 1).readsArrival) :=
        href4
      have hstate4 : (M.start r24).after
          [.ask 0 0,
            .tick 0 (h.dur (.ask 0) ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0)))
              (ctlView ((M.init r24).ctl 0) (.ask 0))) (Instr.ask 0).readsArrival,
            .touch 0 (h.timingCell ((M.init r24).ref.dom 0))
              (h.touch ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0))) (.ask 0)
                (touchOf ((M.init r24).ctl 0) (((M.init r24).ctl 0).atJoin (M.code r24)).next
                  (.ask 0))),
            .recv 0 ⟨0, 1, 7⟩,
            .tick 0 (h.dur (.take 1 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
              (ctlView (v2.ctl 0) (.take 1 0))) (Instr.take 1 0).readsArrival,
            .touch 0 (h.timingCell (v2.ref.dom 0))
              (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.take 1 0)
                (touchOf (v2.ctl 0) ({ ((v2.ctl 0).atJoin (M.code r24)) with
                msg := upd ((v2.ctl 0).atJoin (M.code r24)).msg 1 (newestReceived v2.ref 0 (((v2.ctl 0).atJoin (M.code r24)).reg 0)),
                msgLab := upd ((v2.ctl 0).atJoin (M.code r24)).msgLab 1 (joinLabel (((v2.ctl 0).atJoin (M.code r24)).lab 0)
                  (((v2.ctl 0).atJoin (M.code r24)).ctlLab)),
                taken := upd ((v2.ctl 0).atJoin (M.code r24)).taken 1 v2.ref.received.length,
                pc := ((v2.ctl 0).atJoin (M.code r24)).pc + 1 }) (.take 1 0))),
            .tick 0 (h.dur (.msgPayload 2 1) (v3.uarch (h.timingCell (v3.ref.dom 0)))
              (ctlView (v3.ctl 0) (.msgPayload 2 1))) (Instr.msgPayload 2 1).readsArrival,
            .touch 0 (h.timingCell (v3.ref.dom 0))
              (h.touch (v3.uarch (h.timingCell (v3.ref.dom 0))) (.msgPayload 2 1)
                (touchOf (v3.ctl 0) ((((v3.ctl 0).atJoin (M.code r24))).set 2 ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.payload)
                (joinLabel (joinLabel ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.label)
                  (((v3.ctl 0).atJoin (M.code r24)).msgLab 1)) (((v3.ctl 0).atJoin (M.code r24)).ctlLab))).next (.msgPayload 2 1)))] = v4.ref := by
        have hseg1 : (M.start r24).after
            [.ask 0 0,
            .tick 0 (h.dur (.ask 0) ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0)))
              (ctlView ((M.init r24).ctl 0) (.ask 0))) (Instr.ask 0).readsArrival,
            .touch 0 (h.timingCell ((M.init r24).ref.dom 0))
              (h.touch ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0))) (.ask 0)
                (touchOf ((M.init r24).ctl 0) (((M.init r24).ctl 0).atJoin (M.code r24)).next
                  (.ask 0)))] = v1.ref := by
          show Step.apply (Step.apply (Step.apply (M.start r24) (.ask 0 0))
            (.tick 0 (h.dur (.ask 0) ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0)))
              (ctlView ((M.init r24).ctl 0) (.ask 0))) (Instr.ask 0).readsArrival)) (.touch 0 (h.timingCell ((M.init r24).ref.dom 0))
              (h.touch ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0))) (.ask 0)
                (touchOf ((M.init r24).ctl 0) (((M.init r24).ctl 0).atJoin (M.code r24)).next
                  (.ask 0)))) = v1.ref
          rw [apply_touch]
          exact href1'.symm
        have hseg2 : v1.ref.after
            [            .recv 0 ⟨0, 1, 7⟩] = v2.ref := href2.symm
        have hseg3 : v2.ref.after
            [            .tick 0 (h.dur (.take 1 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
              (ctlView (v2.ctl 0) (.take 1 0))) (Instr.take 1 0).readsArrival,
            .touch 0 (h.timingCell (v2.ref.dom 0))
              (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.take 1 0)
                (touchOf (v2.ctl 0) ({ ((v2.ctl 0).atJoin (M.code r24)) with
                msg := upd ((v2.ctl 0).atJoin (M.code r24)).msg 1 (newestReceived v2.ref 0 (((v2.ctl 0).atJoin (M.code r24)).reg 0)),
                msgLab := upd ((v2.ctl 0).atJoin (M.code r24)).msgLab 1 (joinLabel (((v2.ctl 0).atJoin (M.code r24)).lab 0)
                  (((v2.ctl 0).atJoin (M.code r24)).ctlLab)),
                taken := upd ((v2.ctl 0).atJoin (M.code r24)).taken 1 v2.ref.received.length,
                pc := ((v2.ctl 0).atJoin (M.code r24)).pc + 1 }) (.take 1 0)))] = v3.ref := by
          show Step.apply (Step.apply v2.ref (.tick 0 (h.dur (.take 1 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
              (ctlView (v2.ctl 0) (.take 1 0))) (Instr.take 1 0).readsArrival))
            (.touch 0 (h.timingCell (v2.ref.dom 0))
              (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.take 1 0)
                (touchOf (v2.ctl 0) ({ ((v2.ctl 0).atJoin (M.code r24)) with
                msg := upd ((v2.ctl 0).atJoin (M.code r24)).msg 1 (newestReceived v2.ref 0 (((v2.ctl 0).atJoin (M.code r24)).reg 0)),
                msgLab := upd ((v2.ctl 0).atJoin (M.code r24)).msgLab 1 (joinLabel (((v2.ctl 0).atJoin (M.code r24)).lab 0)
                  (((v2.ctl 0).atJoin (M.code r24)).ctlLab)),
                taken := upd ((v2.ctl 0).atJoin (M.code r24)).taken 1 v2.ref.received.length,
                pc := ((v2.ctl 0).atJoin (M.code r24)).pc + 1 }) (.take 1 0)))) = v3.ref
          rw [apply_touch]
          exact href3'.symm
        have hseg4 : v3.ref.after
            [            .tick 0 (h.dur (.msgPayload 2 1) (v3.uarch (h.timingCell (v3.ref.dom 0)))
              (ctlView (v3.ctl 0) (.msgPayload 2 1))) (Instr.msgPayload 2 1).readsArrival,
            .touch 0 (h.timingCell (v3.ref.dom 0))
              (h.touch (v3.uarch (h.timingCell (v3.ref.dom 0))) (.msgPayload 2 1)
                (touchOf (v3.ctl 0) ((((v3.ctl 0).atJoin (M.code r24))).set 2 ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.payload)
                (joinLabel (joinLabel ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.label)
                  (((v3.ctl 0).atJoin (M.code r24)).msgLab 1)) (((v3.ctl 0).atJoin (M.code r24)).ctlLab))).next (.msgPayload 2 1)))] = v4.ref := by
          show Step.apply (Step.apply v3.ref (.tick 0 (h.dur (.msgPayload 2 1) (v3.uarch (h.timingCell (v3.ref.dom 0)))
              (ctlView (v3.ctl 0) (.msgPayload 2 1))) (Instr.msgPayload 2 1).readsArrival))
            (.touch 0 (h.timingCell (v3.ref.dom 0))
              (h.touch (v3.uarch (h.timingCell (v3.ref.dom 0))) (.msgPayload 2 1)
                (touchOf (v3.ctl 0) ((((v3.ctl 0).atJoin (M.code r24))).set 2 ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.payload)
                (joinLabel (joinLabel ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.label)
                  (((v3.ctl 0).atJoin (M.code r24)).msgLab 1)) (((v3.ctl 0).atJoin (M.code r24)).ctlLab))).next (.msgPayload 2 1)))) = v4.ref
          rw [apply_touch]
          exact href4'.symm
        have happ : ∀ (s : State) (l1 l2 : List Step),
            s.after (l1 ++ l2) = (s.after l1).after l2 :=
          fun s l1 l2 => List.foldl_append ..
        show ((M.start r24).after
            ([.ask 0 0,
            .tick 0 (h.dur (.ask 0) ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0)))
              (ctlView ((M.init r24).ctl 0) (.ask 0))) (Instr.ask 0).readsArrival,
            .touch 0 (h.timingCell ((M.init r24).ref.dom 0))
              (h.touch ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0))) (.ask 0)
                (touchOf ((M.init r24).ctl 0) (((M.init r24).ctl 0).atJoin (M.code r24)).next
                  (.ask 0)))] ++ [            .recv 0 ⟨0, 1, 7⟩] ++
              [            .tick 0 (h.dur (.take 1 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
              (ctlView (v2.ctl 0) (.take 1 0))) (Instr.take 1 0).readsArrival,
            .touch 0 (h.timingCell (v2.ref.dom 0))
              (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.take 1 0)
                (touchOf (v2.ctl 0) ({ ((v2.ctl 0).atJoin (M.code r24)) with
                msg := upd ((v2.ctl 0).atJoin (M.code r24)).msg 1 (newestReceived v2.ref 0 (((v2.ctl 0).atJoin (M.code r24)).reg 0)),
                msgLab := upd ((v2.ctl 0).atJoin (M.code r24)).msgLab 1 (joinLabel (((v2.ctl 0).atJoin (M.code r24)).lab 0)
                  (((v2.ctl 0).atJoin (M.code r24)).ctlLab)),
                taken := upd ((v2.ctl 0).atJoin (M.code r24)).taken 1 v2.ref.received.length,
                pc := ((v2.ctl 0).atJoin (M.code r24)).pc + 1 }) (.take 1 0)))] ++ [            .tick 0 (h.dur (.msgPayload 2 1) (v3.uarch (h.timingCell (v3.ref.dom 0)))
              (ctlView (v3.ctl 0) (.msgPayload 2 1))) (Instr.msgPayload 2 1).readsArrival,
            .touch 0 (h.timingCell (v3.ref.dom 0))
              (h.touch (v3.uarch (h.timingCell (v3.ref.dom 0))) (.msgPayload 2 1)
                (touchOf (v3.ctl 0) ((((v3.ctl 0).atJoin (M.code r24))).set 2 ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.payload)
                (joinLabel (joinLabel ((((v3.ctl 0).atJoin (M.code r24)).msg 1).elim 0 Msg.label)
                  (((v3.ctl 0).atJoin (M.code r24)).msgLab 1)) (((v3.ctl 0).atJoin (M.code r24)).ctlLab))).next (.msgPayload 2 1)))])) = v4.ref
        rw [happ, happ, happ, hseg1, hseg2, hseg3, hseg4]
      have hcells4 : v4.ref.cells = fun _ => none := by
        rw [href4, (apply_tick_fields _ 0 _ _).1, href3]
        show (Step.apply v2.ref (.tick 0 (h.dur (.take 1 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
            (ctlView (v2.ctl 0) (.take 1 0))) (Instr.take 1 0).readsArrival)).cells =
          fun _ => none
        rw [(apply_tick_fields _ 0 _ _).1, href2]
        show (Step.apply v1.ref (.recv 0 (⟨0, 1, 7⟩ : Msg))).cells = fun _ => none
        rw [href1]
        show (Step.apply (applyOpt (M.init r24).ref (some (.ask 0 0)))
            (.tick 0 (h.dur (.ask 0) ((M.init r24).uarch (h.timingCell ((M.init r24).ref.dom 0)))
              (ctlView ((M.init r24).ctl 0) (.ask 0))) (Instr.ask 0).readsArrival)).cells =
          fun _ => none
        rw [(apply_tick_fields _ 0 _ _).1]
        show (M.init r24).ref.cells = fun _ => none
        rfl
      have hcells8 : ((M.start r24).after (List.take 8 (emitted CEv.emit _))).cells =
          fun _ => none := by
        rw [hstate4]
        exact hcells4
      refine ⟨_, d4, v5, ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2
        (ReachesBy.cons _ hstep3 (ReachesBy.cons _ hstep4
          (ReachesBy.cons _ hstep5 (ReachesBy.refl v5))))), by rfl, hcells8⟩

/-- NV:228 index `24` (`StoresWithinLabelRun`): a store of label-`1` data into
    a cell of label `0` (the empty handle names no cell, so the label join
    is against the empty cell's `0`). -/
theorem k3m1_nv228_j24 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r24 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 24 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  have hrow : ∀ i ∈ rowsOfText r24, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r24 = [] := by
      show rowsOfText (printTextOf r24D r24S) = []
      rw [rowsOfText_printTextOf r24_declPrintable r24_textOk r24_ne]
      simp only [r24D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r24 = 0 := by
    show osOfText (printTextOf r24D r24S) = 0
    rw [osOfText_printTextOf r24_declPrintable r24_textOk r24_ne]
    rfl
  have hrowsH : M.rowsHold r24 h :=
    rowsHold_printHeader hE r24_declPrintable r24_textOk r24_ne hplat hblind
      hholds hrow hos
  obtain ⟨es, d4, u, hreach, hidx, hcells8⟩ := r24_run hE (h := h)
  refine ⟨r24, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r24_wellFormed, hrowsH, es, u, hreach, ?_⟩
  intro hg
  have h24 : StoresWithinLabelRun (M.start r24) (emitted CEv.emit _) := hg
  have h0 : Flows 1 ((((M.start r24).after (List.take 8 (emitted CEv.emit es))).cells 0).elim 0 Cell.label) :=
    h24 8 (.access 0 noCap ⟨0, .write, 0, .sc, 7, none, 1, 0, 1⟩ none d4) hidx rfl
  rw [hcells8] at h0
  exact absurd h0 (fun hh => Nat.zero_ne_one hh)

end Gabbro.Core.Goal.M1.RefAB2
