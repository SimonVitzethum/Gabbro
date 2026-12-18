module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB2.ListsA18a

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB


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
  obtain ⟨es1, dC, cellC, wC, visA, dA, cellA, wA, visBr, dBr, cellBr, wBr, dC3, cellC3, wC3,
      visSp, dSp, cellSp, wSp, a1, a2, aB, a3, a4, hreach1, hes1, hem, hafter1, hout0, hj3, hctlLab_of,
      hpc4, hatJoinA4ctl, hstart4, hend4, hend4_1, hstart4_1, hctl1a4, hshapeLab1, href1', href2',
      hrefB', href3', href4', hreg1, hlab1, hctl1, hreg2all, hlab2all, hcapLab2, hregB, hlabB,
      hcapLabB, hcap2, hcapB, hvctl3, hvctl4, hdC, hdBr,
        hdC3, hdSp, hcellBr, hwBr, hcellC3, hwC3, hcellSp, hwSp⟩ := r10_run_a1 hE hpage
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
      rw [href4']; exact rfl
    have h3 : a3.ref.cells = aB.ref.cells := by
      rw [href3']; exact (apply_tick_fields _ _ _ _).1
    have hB : aB.ref.cells = a2.ref.cells := by
      rw [hrefB']; exact rfl
    have h1 : a1.ref.cells = (M.start r10).cells := by
      rw [href1']; exact (apply_tick_fields _ _ _ _).1
    rw [h5, h4, h3, hB, href2']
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
    rw [href5, href4', href3', hrefB', href2', href1']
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
    rw [href7, href6, href5, href4', href3', hrefB', href2', href1']
    show domainsOfText (printTextOf r10D r10S) 0 = 0
    rw [domainsOfText_printTextOf r10_declPrintable r10_textOk r10_ne]
    rfl
  have hsw7 : a7.ref.secretWrites = [] := by rw [href7, href6, href5, href4', href3', hrefB', href2', href1']; rfl
  have hctl1a7 : (a7.ctl 1) = Ctl.init (M.code r10) 1 := by
    rw [hoth7 1 (show (1 : Nat) ≠ 0 by omega), hoth6 1 (show (1 : Nat) ≠ 0 by omega),
      hoth5 1 (show (1 : Nat) ≠ 0 by omega)]
    exact hctl1a4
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
    have hsplit : [            (.tick 0 (h.dur (.const 0 512) ((M.init r10).uarch (h.timingCell ((M.init r10).ref.dom 0)))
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
                      (((a6.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 2 1))))] =
        emitted CEv.emit es1 ++
          [(.tick 0 (h.dur (.const 4 1) (a4.uarch (h.timingCell (a4.ref.dom 0)))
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
                      (((a6.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 2 1))))] := by
      rw [hem]; rfl
    have happ : ∀ (s : State) (l1 l2 : Run), s.after (l1 ++ l2) = (s.after l1).after l2 :=
      fun s l1 l2 => List.foldl_append ..
    rw [hsplit, happ, hafter1]
    simp only [State.after, List.foldl_cons, List.foldl_nil]
    repeat (rw [apply_touch])
    rw [← href5', ← href6', ← href7']
  have happR : ∀ {s t u : CSys} {l1 l2 : List (Option CEv)},
      ReachesBy (M.step r10 h) s l1 t → ReachesBy (M.step r10 h) t l2 u →
      ReachesBy (M.step r10 h) s (l1 ++ l2) u := by
    intro s t u l1 l2 h1 h2
    induction h1 with
    | refl => exact h2
    | cons e hstep _ ih => exact ReachesBy.cons _ hstep (ih h2)
  have hsplitR : ∀ (dC4 cellC4 wC4 dG cellG wG dC2 cellC2 wC2 : Nat) (visG : Bool),
      (r10Evs1 dC cellC wC visA dA cellA wA visBr dBr cellBr wBr dC3 cellC3 wC3 visSp dSp
        cellSp wSp dC4 cellC4 wC4 visG dG cellG wG dC2 cellC2 wC2) =
      es1 ++ [some (.act 0 none false dC4 cellC4 wC4 (Instr.const 4 1).readsArrival),
        some (.act 0 (some (.grant 0 1 ⟨0, 0, true⟩ none 0)) visG dG cellG wG
          (Instr.grant 1 4 none).readsArrival),
        some (.act 0 none false dC2 cellC2 wC2 (Instr.const 2 1).readsArrival)] := by
    intro dC4 cellC4 wC4 dG cellG wG dC2 cellC2 wC2 visG
    rw [hes1]; rfl
  refine ⟨r10Evs1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    dC, cellC, wC, visA, dA, cellA, wA, visBr, dBr, cellBr, wBr, dC3, cellC3, wC3, visSp, dSp,
    cellSp, wSp,
    (h.dur (.const 4 1) (a4.uarch (h.timingCell (a4.ref.dom 0))) (ctlView (a4.ctl 0) (.const 4 1))),
    (h.timingCell (a4.ref.dom 0)), (h.touch (a4.uarch (h.timingCell (a4.ref.dom 0))) (.const 4 1) (touchOf (a4.ctl 0) ((((a4.ctl 0).atJoin (M.code r10)).set 4 1 (((a4.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 4 1))),
      
      
      
    (visibleTo a5.ref (some (.grant 0 1 ⟨0, 0, true⟩ none 0))),
    (h.dur (.grant 1 4 none) (a5.uarch (h.timingCell (a5.ref.dom 0))) (ctlView (a5.ctl 0) (.grant 1 4 none))),
    (h.timingCell (a5.ref.dom 0)), (h.touch (a5.uarch (h.timingCell (a5.ref.dom 0))) (.grant 1 4 none) (touchOf (a5.ctl 0) (((a5.ctl 0).atJoin (M.code r10)).next) (.grant 1 4 none))),
      
      
      
    (h.dur (.const 2 1) (a6.uarch (h.timingCell (a6.ref.dom 0))) (ctlView (a6.ctl 0) (.const 2 1))),
    (h.timingCell (a6.ref.dom 0)), (h.touch (a6.uarch (h.timingCell (a6.ref.dom 0))) (.const 2 1) (touchOf (a6.ctl 0) ((((a6.ctl 0).atJoin (M.code r10)).set 2 1 (((a6.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 2 1))),
      
      
      a7,
    by rw [hsplitR]; exact happR hreach1 (ReachesBy.cons _ hstep5 (ReachesBy.cons _ hstep6 (ReachesBy.cons _ hstep7 (ReachesBy.refl a7)))),
      
      
      rfl,
    by rfl, hafter _ (by rw [hdC, hdBr, hdC3, hdSp, hcellBr, hwBr, hcellC3, hwC3, hcellSp, hwSp]; exact rfl), hpc7,
    hctl7, hstart7, hend7, hstart7_1, hend7_1, hheld7, hcap1a7,
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 2 |>.trans hreg2a7, hreg6a7, hlab2a7,
    hlab6a7, hcapLab1a7, hctlLab7, hdom7, hsw7, hctl1a7⟩

end Gabbro.Core.Goal.M1.RefAB2
