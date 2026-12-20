module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB2.ListsA18

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-- The event list of the second half of the race run: context `1` picks the
    handle and stores through it non-atomically, context `0` jumps over the
    remaining segment and stores through the same handle non-atomically. -/
def r10Evs2 (dP cellP wP : Nat) (visS1 : Bool) (dS1 cellS1 wS1 : Nat)
    (dJ cellJ wJ : Nat) (visS0 : Bool) (dS0 cellS0 wS0 : Nat) :
    List (Option CEv) :=
  [some (.act 1 none false dP cellP wP (Instr.pick 1 5).readsArrival),
    some (.act 1 (some (.access 1 ⟨0, 0, true⟩ ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩ none dS1))
      visS1 dS1 cellS1 wS1 (Instr.store 1 6 2 .na 0 1 none).readsArrival),
    some (.act 0 none false dJ cellJ wJ (Instr.jump 14).readsArrival),
    some (.act 0 (some (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 1, none, 1, 0, 0⟩ none dS0))
      visS0 dS0 cellS0 wS0 (Instr.store 1 6 2 .na 0 1 none).readsArrival)]

/-- The memory shape after a run all of whose shape-carrying steps carry shape `0` stays `0`. -/
theorem shapeLab_after_eq_zero {s : State} {l : List Step} (hs : s.shapeLab = 0)
    (h : ∀ r ∈ l, match r with
      | .alloc _ _ _ _ _ _ _ _ _ shp => shp = 0
      | .free _ _ _ shp => shp = 0
      | .grant _ _ _ _ shp => shp = 0
      | .share _ _ _ shp => shp = 0
      | .quarantine _ _ shp => shp = 0
      | .revoke _ _ shp => shp = 0
      | .endCtx _ shp => shp = 0
      | .switchDomain _ _ shp => shp = 0
      | .preempt _ _ shp => shp = 0
      | _ => True) :
    (s.after l).shapeLab = 0 := by
  induction l generalizing s with
  | nil => exact hs
  | cons r l ih =>
    have hr0 : (Step.apply s r).shapeLab = 0 := by
      cases r with
      | alloc c base size label kind purpose dur layout exec shp =>
        have hshp : shp = 0 := h _ List.mem_cons_self
        show joinLabel s.shapeLab shp = 0
        rw [hs, hshp]
        rfl
      | free c hh dur shp =>
        have hshp : shp = 0 := h _ List.mem_cons_self
        show joinLabel s.shapeLab shp = 0
        rw [hs, hshp]
        rfl
      | grant c d hh a shp =>
        have hshp : shp = 0 := h _ List.mem_cons_self
        show joinLabel s.shapeLab shp = 0
        rw [hs, hshp]
        rfl
      | share c d hh shp =>
        have hshp : shp = 0 := h _ List.mem_cons_self
        show joinLabel s.shapeLab shp = 0
        rw [hs, hshp]
        rfl
      | quarantine c via shp =>
        have hshp : shp = 0 := h _ List.mem_cons_self
        show joinLabel s.shapeLab shp = 0
        rw [hs, hshp]
        rfl
      | revoke c via shp =>
        have hshp : shp = 0 := h _ List.mem_cons_self
        show joinLabel s.shapeLab shp = 0
        rw [hs, hshp]
        rfl
      | endCtx c shp =>
        have hshp : shp = 0 := h _ List.mem_cons_self
        show joinLabel s.shapeLab shp = 0
        rw [hs, hshp]
        rfl
      | switchDomain c d shp =>
        have hshp : shp = 0 := h _ List.mem_cons_self
        show joinLabel s.shapeLab shp = 0
        rw [hs, hshp]
        rfl
      | preempt c c' shp =>
        have hshp : shp = 0 := h _ List.mem_cons_self
        show joinLabel s.shapeLab shp = 0
        rw [hs, hshp]
        rfl
      | _ => exact hs
    show ((Step.apply s r).after l).shapeLab = 0
    exact ih hr0 (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

/-- The second half of the race run: from the state `a7` of the first half,
    context `1` picks up the granted handle and stores through it, context `0`
    jumps to its own store and stores through the same handle, both
    non-atomically and with no synchronisation between them. -/
theorem r10_run_b {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hpage : h.pageWords = 512) :
    ∃ es1 dC cellC wC visA dA cellA wA visBr dBr cellBr wBr dC3 cellC3 wC3 visSp dSp cellSp
        wSp dC4 cellC4 wC4 visG dG cellG wG dC2 cellC2 wC2 a7
        dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0 b,
      ReachesBy (M.step r10 h) (M.init r10) es1 a7 ∧
      es1 = r10Evs1 dC cellC wC visA dA cellA wA visBr dBr cellBr wBr dC3 cellC3 wC3 visSp
        dSp cellSp wSp dC4 cellC4 wC4 visG dG cellG wG dC2 cellC2 wC2 ∧
      (emitted CEv.emit es1).length = 19 ∧
      ReachesBy (M.step r10 h) a7
        (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0) b ∧
      (M.start r10).after (emitted CEv.emit (es1 ++
        (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0))) =
        b.ref := by
  obtain ⟨es1, dC, cellC, wC, visA, dA, cellA, wA, visBr, dBr, cellBr, wBr, dC3, cellC3, wC3,
      visSp, dSp, cellSp, wSp, dC4, cellC4, wC4, visG, dG, cellG, wG, dC2, cellC2, wC2, a7,
      hreach1, hes1,
      hlen17, hafter1, hpc7, hctl7, hstart70, hend70, hstart71, hend71, hheld7, hcap1a7,
      hreg2a7, hreg6a7, hlab2a7, hlab6a7, hcapLab1a7, hctlLab7, hdom7, hsw7, hctl1a7⟩ :=
    r10_run_a hE hpage
  have hout0 : (M.decl r10).outside 0 = false := by
    show (Decl.ofText (printTextOf r10D r10S)).outside 0 = false
    rw [decl_outside_printTextOf r10_declPrintable r10_textOk r10_ne]
    rfl
  have hout1 : (M.decl r10).outside 1 = false := by
    show (Decl.ofText (printTextOf r10D r10S)).outside 1 = false
    rw [decl_outside_printTextOf r10_declPrintable r10_textOk r10_ne]
    rfl
  have hcode : M.code r10 = elaborateText r10 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r10D r10S) = []
      rw [devicesOfText_printTextOf r10_declPrintable r10_textOk r10_ne]
      rfl)
  have hj3 : (M.code r10).joinAt 3 = some 15 := by rw [hcode]; exact r10_joinAt3
  have hctl1' : (a7.ctl 1).ctl = [] := by
    rw [hctl1a7]
    rfl
  have hpc1c : (a7.ctl 1).pc = 11 := by
    rw [hctl1a7]
    show (M.code r10).entry 1 = 11
    rw [hcode]
    show (elaborateText (printTextOf r10D r10S)).entry 1 = 11
    rw [entry_printTextOf r10_declPrintable r10_textOk r10_ne]
    simp only [r10D, List.filterMap_cons, List.filterMap_nil, List.find?_cons,
      show ((1 : Nat) == 1) = true from rfl, ↓reduceIte, Option.map_some, Option.getD_some]
  have hinstrP : (M.code r10).instr 11 = some (.pick 1 5) := by
    have h0 := r10_instr hE (i := 10) (s := .pick (.num 1) (.num 5))
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, show r10D.length + 10 = 11 from rfl] using h0
  have hreg5atJoin : ((a7.ctl 1).atJoin (M.code r10)).reg 5 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1' (M.code r10)).2.1 5 |>.trans (by
      rw [hctl1a7]
      rfl)
  have hreg2atJoin1 : ((a7.ctl 1).atJoin (M.code r10)).reg 2 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1' (M.code r10)).2.1 2 |>.trans (by
      rw [hctl1a7]
      rfl)
  have hreg6atJoin1 : ((a7.ctl 1).atJoin (M.code r10)).reg 6 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1' (M.code r10)).2.1 6 |>.trans (by
      rw [hctl1a7]
      rfl)
  have hlab2atJoin1 : ((a7.ctl 1).atJoin (M.code r10)).lab 2 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1' (M.code r10)).2.2.1 2 |>.trans (by
      rw [hctl1a7]
      rfl)
  have hlab5atJoin1 : ((a7.ctl 1).atJoin (M.code r10)).lab 5 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1' (M.code r10)).2.2.1 5 |>.trans (by
      rw [hctl1a7]
      rfl)
  have hlab6atJoin1 : ((a7.ctl 1).atJoin (M.code r10)).lab 6 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1' (M.code r10)).2.2.1 6 |>.trans (by
      rw [hctl1a7]
      rfl)
  have hctlLabAtJoin1 : ((a7.ctl 1).atJoin (M.code r10)).ctlLab = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1' (M.code r10)).2.2.2.2.2.2.2.2.2.2
  have hexecP : Exec h a7.ref 1 ((a7.ctl 1).atJoin (M.code r10))
      (h.dur (.pick 1 5) (a7.uarch (h.timingCell (a7.ref.dom 1)))
        (ctlView (a7.ctl 1) (.pick 1 5)))
      a7.wallTimeline (.pick 1 5) none
      ((((a7.ctl 1).atJoin (M.code r10)).withCap 1
        (((a7.ref.held 1)[((a7.ctl 1).atJoin (M.code r10)).reg 5]?).getD noCap)).withCapLab 1
        (joinLabel (joinLabel (((a7.ctl 1).atJoin (M.code r10)).lab 5)
          (((a7.ctl 1).atJoin (M.code r10)).ctlLab)) a7.ref.shapeLab)) :=
    Exec.pick 1 5
  have hfinP : ¬ CodeFinal (M.decl r10) a7 := by
    intro hfin
    have hended := hfin 1 hstart71 hout1
    rw [hend71] at hended
    cases hended
  obtain ⟨b1, hstepP, hvctlP, hothP, hrefP⟩ := act_from (M := M) (p := r10) (h := h)
    (u := a7) (c := 1) (instr := .pick 1 5) (r := none)
    (l := ((((a7.ctl 1).atJoin (M.code r10)).withCap 1
      (((a7.ref.held 1)[((a7.ctl 1).atJoin (M.code r10)).reg 5]?).getD noCap)).withCapLab 1
      (joinLabel (joinLabel (((a7.ctl 1).atJoin (M.code r10)).lab 5)
        (((a7.ctl 1).atJoin (M.code r10)).ctlLab)) a7.ref.shapeLab)))
    hfinP hout1 hstart71 hend71
    (by rw [hpc1c]; exact hinstrP) hexecP
  have hpcP : (b1.ctl 1).pc = 12 := by
    rw [hvctlP]
    show ((a7.ctl 1).atJoin (M.code r10)).pc + 1 = 12
    rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1' (M.code r10)).1, hpc1c]
  have hctlP : (b1.ctl 1).ctl = [] := by
    rw [hvctlP]
    exact (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctl1' (M.code r10)).2.2.2.2.2.2.2.2.2.1
  have hcapP : ((b1.ctl 1).atJoin (M.code r10)).cap 1 = ⟨0, 0, true⟩ :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlP (M.code r10)).2.2.2.1 1 |>.trans (by
      rw [hvctlP]
      show ((a7.ref.held 1)[((a7.ctl 1).atJoin (M.code r10)).reg 5]?).getD noCap =
        ⟨0, 0, true⟩
      rw [hreg5atJoin, hheld7]
      rfl)
  have hcapLabP : ((b1.ctl 1).atJoin (M.code r10)).capLab 1 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlP (M.code r10)).2.2.2.2.2.2.1 1 |>.trans (by
      have hshapeLaba7 : a7.ref.shapeLab = 0 := by
        rw [← hafter1, hes1]
        apply shapeLab_after_eq_zero rfl
        intro r hr
        obtain ⟨e, he, hr⟩ := List.mem_flatMap.mp hr
        simp only [r10Evs1, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at hr <;>
          rcases hr with h1 | h1 | h1 <;>
            first | (subst h1; rfl) | (subst h1; exact True.intro) | cases h1
      rw [hvctlP]
      show joinLabel (joinLabel (((a7.ctl 1).atJoin (M.code r10)).lab 5)
          (((a7.ctl 1).atJoin (M.code r10)).ctlLab)) a7.ref.shapeLab = 0
      rw [hlab5atJoin1, hctlLabAtJoin1, hshapeLaba7, joinLabel_zero_right, joinLabel_zero_left])
  have hstartP1 : b1.ref.started 1 = true := by
    rw [hrefP]
    exact hstart71
  have hendP1 : b1.ref.ended 1 = false := by
    rw [hrefP]
    exact hend71
  have hstartP0 : b1.ref.started 0 = true := by
    rw [hrefP]
    exact hstart70
  have hendP0 : b1.ref.ended 0 = false := by
    rw [hrefP]
    exact hend70
  have hctl0P : (b1.ctl 0) = (a7.ctl 0) := hothP 0 (show (0 : Nat) ≠ 1 by omega)
  have hinstrS1 : (M.code r10).instr 12 =
      some (.store 1 6 2 .na 0 1 none) := by
    have h0 := r10_instr hE (i := 11) (s := .store (.num 1) (.num 6) (.num 2) .na 0 1 none)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, Option.map_none,
      show r10D.length + 11 = 12 from rfl] using h0
  have hreg2P : ((b1.ctl 1).atJoin (M.code r10)).reg 2 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlP (M.code r10)).2.1 2 |>.trans (by
      rw [hvctlP]
      show ((a7.ctl 1).atJoin (M.code r10)).reg 2 = 0
      exact hreg2atJoin1)
  have hreg6P : ((b1.ctl 1).atJoin (M.code r10)).reg 6 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlP (M.code r10)).2.1 6 |>.trans (by
      rw [hvctlP]
      show ((a7.ctl 1).atJoin (M.code r10)).reg 6 = 0
      exact hreg6atJoin1)
  have hlab2P : ((b1.ctl 1).atJoin (M.code r10)).lab 2 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlP (M.code r10)).2.2.1 2 |>.trans (by
      rw [hvctlP]
      show ((a7.ctl 1).atJoin (M.code r10)).lab 2 = 0
      exact hlab2atJoin1)
  have hlab6P : ((b1.ctl 1).atJoin (M.code r10)).lab 6 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlP (M.code r10)).2.2.1 6 |>.trans (by
      rw [hvctlP]
      show ((a7.ctl 1).atJoin (M.code r10)).lab 6 = 0
      exact hlab6atJoin1)
  have hctlLabP : ((b1.ctl 1).atJoin (M.code r10)).ctlLab = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlP (M.code r10)).2.2.2.2.2.2.2.2.2.2
  set dS1 := h.dur (.store 1 6 2 .na 0 1 none) (b1.uarch (h.timingCell (b1.ref.dom 1)))
      (ctlView (b1.ctl 1) (.store 1 6 2 .na 0 1 none)) with hdS1def
  have hexecS1 : Exec h b1.ref 1 ((b1.ctl 1).atJoin (M.code r10))
      (h.dur (.store 1 6 2 .na 0 1 none) (b1.uarch (h.timingCell (b1.ref.dom 1)))
        (ctlView (b1.ctl 1) (.store 1 6 2 .na 0 1 none)))
      b1.wallTimeline (.store 1 6 2 .na 0 1 none)
      (some (.access 1 ⟨0, 0, true⟩ ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩ none dS1))
      ((((b1.ctl 1).atJoin (M.code r10)).next)) := by
    have h0 := Exec.store (hw := h) (s := b1.ref) (c := 1)
      (l := (b1.ctl 1).atJoin (M.code r10))
      (d := h.dur (.store 1 6 2 .na 0 1 none)
        (b1.uarch (h.timingCell (b1.ref.dom 1)))
        (ctlView (b1.ctl 1) (.store 1 6 2 .na 0 1 none)))
      (tl := b1.wallTimeline) 1 6 2 .na 0 1 none
    simp only [Ctl.addr, hcapP, hreg2P, hreg6P, hlab2P, hlab6P, hcapLabP,
      hctlLabP, authMsg, joinLabel_zero_right, joinLabel_zero_left,
      Nat.zero_add, Nat.zero_mod] at h0
    exact h0
  have hfinS1 : ¬ CodeFinal (M.decl r10) b1 := by
    intro hfin
    have hended := hfin 1 hstartP1 hout1
    rw [hendP1] at hended
    cases hended
  obtain ⟨b2, hstepS1, hvctlS1, hothS1, hrefS1⟩ := act_from (M := M) (p := r10) (h := h)
    (u := b1) (c := 1) (instr := .store 1 6 2 .na 0 1 none)
    (r := some (.access 1 ⟨0, 0, true⟩ ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩ none dS1))
    (l := ((((b1.ctl 1).atJoin (M.code r10)).next)))
    hfinS1 hout1 hstartP1 hendP1
    (by rw [hpcP]; exact hinstrS1) hexecS1
  have hpcS1 : (b2.ctl 1).pc = 13 := by
    rw [hvctlS1]
    show ((b1.ctl 1).atJoin (M.code r10)).pc + 1 = 13
    rw [(Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields hctlP (M.code r10)).1, hpcP]
  have hctl0S1 : (b2.ctl 0) = (b1.ctl 0) := hothS1 0 (show (0 : Nat) ≠ 1 by omega)
  have hctl0b2 : (b2.ctl 0) = (a7.ctl 0) := hctl0S1.trans hctl0P
  have hpcb2 : (b2.ctl 0).pc = 10 := by
    rw [hctl0b2]
    exact hpc7
  have hctl0b2ctl : (b2.ctl 0).ctl = [(0, 3)] := by
    rw [hctl0b2]
    exact hctl7
  have hstart0b2 : b2.ref.started 0 = true := by
    rw [hrefS1]
    exact hstartP0
  have hend0b2 : b2.ref.ended 0 = false := by
    rw [hrefS1]
    exact hendP0
  have hinstrJ : (M.code r10).instr 10 = some (.jump 14) := by
    have h0 := r10_instr hE (i := 9) (s := .jump 14)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, show r10D.length + 9 = 10 from rfl] using h0
  have hexecJ : Exec h b2.ref 0 ((b2.ctl 0).atJoin (M.code r10))
      (h.dur (.jump 14) (b2.uarch (h.timingCell (b2.ref.dom 0)))
        (ctlView (b2.ctl 0) (.jump 14)))
      b2.wallTimeline (.jump 14) none
      ({ ((b2.ctl 0).atJoin (M.code r10)) with pc := 14 }) :=
    Exec.jump 14
  obtain ⟨b3, hstepJ, hvctlJ, hothJ, hrefJ⟩ := act_from (M := M) (p := r10) (h := h)
    (u := b2) (c := 0) (instr := .jump 14) (r := none)
    (l := ({ ((b2.ctl 0).atJoin (M.code r10)) with pc := 14 }))
    (not_codeFinal_of hstart0b2 hend0b2 hout0) hout0 hstart0b2 hend0b2
    (by rw [hpcb2]; exact hinstrJ) hexecJ
  have hpcJ : (b3.ctl 0).pc = 14 := by
    rw [hvctlJ]
  have hctlJ : (b3.ctl 0).ctl = [(0, 3)] := by
    rw [hvctlJ]
    show ((b2.ctl 0).atJoin (M.code r10)).ctl = [(0, 3)]
    show List.filter (fun e => (M.code r10).joinAt e.2 != some (b2.ctl 0).pc) (b2.ctl 0).ctl = [(0, 3)]
    simp only [hctl0b2ctl, List.filter_cons, List.filter_nil, hj3, hpcb2]; rfl
  have hatJoinB3ctl : ((b3.ctl 0).atJoin (M.code r10)).ctl = [(0, 3)] := by
    show List.filter (fun e => (M.code r10).joinAt e.2 != some (b3.ctl 0).pc) (b3.ctl 0).ctl = [(0, 3)]
    simp only [hctlJ, List.filter_cons, List.filter_nil, hj3, hpcJ]; rfl
  have hstartJ0 : b3.ref.started 0 = true := by
    rw [hrefJ]
    exact hstart0b2
  have hendJ0 : b3.ref.ended 0 = false := by
    rw [hrefJ]
    exact hend0b2
  have hcap1b3 : ((b3.ctl 0).atJoin (M.code r10)).cap 1 = ⟨0, 0, true⟩ :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.1 1 |>.trans (by
      rw [hvctlJ]
      show ((b2.ctl 0).atJoin (M.code r10)).cap 1 = ⟨0, 0, true⟩
      rw [hctl0b2]
      exact hcap1a7)
  have hreg2b3 : ((b3.ctl 0).atJoin (M.code r10)).reg 2 = 1 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 2 |>.trans (by
      rw [hvctlJ]
      show ((b2.ctl 0).atJoin (M.code r10)).reg 2 = 1
      rw [hctl0b2]
      exact hreg2a7)
  have hreg6b3 : ((b3.ctl 0).atJoin (M.code r10)).reg 6 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.1 6 |>.trans (by
      rw [hvctlJ]
      show ((b2.ctl 0).atJoin (M.code r10)).reg 6 = 0
      rw [hctl0b2]
      exact hreg6a7)
  have hlab2b3 : ((b3.ctl 0).atJoin (M.code r10)).lab 2 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.1 2 |>.trans (by
      rw [hvctlJ]
      show ((b2.ctl 0).atJoin (M.code r10)).lab 2 = 0
      rw [hctl0b2]
      exact hlab2a7)
  have hlab6b3 : ((b3.ctl 0).atJoin (M.code r10)).lab 6 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.1 6 |>.trans (by
      rw [hvctlJ]
      show ((b2.ctl 0).atJoin (M.code r10)).lab 6 = 0
      rw [hctl0b2]
      exact hlab6a7)
  have hcapLab1b3 : ((b3.ctl 0).atJoin (M.code r10)).capLab 1 = 0 :=
    (Gabbro.Core.Goal.M1.RefAB.ctl_atJoin_fields_gen (M.code r10)).2.2.2.2.2.2.1 1 |>.trans (by
      rw [hvctlJ]
      show ((b2.ctl 0).atJoin (M.code r10)).capLab 1 = 0
      rw [hctl0b2]
      exact hcapLab1a7)
  have hctlLabB3 : ((b3.ctl 0).atJoin (M.code r10)).ctlLab = 0 := by
    show List.foldl (fun a e => a ||| e.1) 0 (((b3.ctl 0).atJoin (M.code r10)).ctl) = 0
    rw [hatJoinB3ctl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]
  have hinstrS0 : (M.code r10).instr 14 =
      some (.store 1 6 2 .na 0 1 none) := by
    have h0 := r10_instr hE (i := 13) (s := .store (.num 1) (.num 6) (.num 2) .na 0 1 none)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [elaborateStmt, elaborateOperand, Option.map_none,
      show r10D.length + 13 = 14 from rfl] using h0
  set dS0 := h.dur (.store 1 6 2 .na 0 1 none) (b3.uarch (h.timingCell (b3.ref.dom 0)))
      (ctlView (b3.ctl 0) (.store 1 6 2 .na 0 1 none)) with hdS0def
  have hexecS0 : Exec h b3.ref 0 ((b3.ctl 0).atJoin (M.code r10))
      (h.dur (.store 1 6 2 .na 0 1 none) (b3.uarch (h.timingCell (b3.ref.dom 0)))
        (ctlView (b3.ctl 0) (.store 1 6 2 .na 0 1 none)))
      b3.wallTimeline (.store 1 6 2 .na 0 1 none)
      (some (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 1, none, 1, 0, 0⟩ none dS0))
      ((((b3.ctl 0).atJoin (M.code r10)).next)) := by
    have h0 := Exec.store (hw := h) (s := b3.ref) (c := 0)
      (l := (b3.ctl 0).atJoin (M.code r10))
      (d := h.dur (.store 1 6 2 .na 0 1 none)
        (b3.uarch (h.timingCell (b3.ref.dom 0)))
        (ctlView (b3.ctl 0) (.store 1 6 2 .na 0 1 none)))
      (tl := b3.wallTimeline) 1 6 2 .na 0 1 none
    simp only [Ctl.addr, hcap1b3, hreg2b3, hreg6b3, hlab2b3, hlab6b3, hcapLab1b3,
      hctlLabB3, authMsg, joinLabel, Nat.or_zero, Nat.zero_or, Nat.or_self,
      Nat.zero_add, Nat.zero_mod] at h0
    exact h0
  obtain ⟨b, hstepS0, -, -, hrefS0⟩ := act_from (M := M) (p := r10) (h := h)
    (u := b3) (c := 0) (instr := .store 1 6 2 .na 0 1 none)
    (r := some (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 1, none, 1, 0, 0⟩ none dS0))
    (l := ((((b3.ctl 0).atJoin (M.code r10)).next)))
    (not_codeFinal_of hstartJ0 hendJ0 hout0) hout0 hstartJ0 hendJ0
    (by rw [hpcJ]; exact hinstrS0) hexecS0
  have hrefP' : b1.ref = Step.apply a7.ref
      (.tick 1 (h.dur (.pick 1 5) (a7.uarch (h.timingCell (a7.ref.dom 1)))
        (ctlView (a7.ctl 1) (.pick 1 5))) (Instr.pick 1 5).readsArrival) := hrefP
  have hrefS1' : b2.ref = Step.apply (Step.apply b1.ref
        (.access 1 ⟨0, 0, true⟩ ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩ none dS1))
      (.tick 1 dS1 (Instr.store 1 6 2 .na 0 1 none).readsArrival) := hrefS1
  have hrefJ' : b3.ref = Step.apply b2.ref
      (.tick 0 (h.dur (.jump 14) (b2.uarch (h.timingCell (b2.ref.dom 0)))
        (ctlView (b2.ctl 0) (.jump 14))) (Instr.jump 14).readsArrival) := hrefJ
  have hrefS0' : b.ref = Step.apply (Step.apply b3.ref
        (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 1, none, 1, 0, 0⟩ none dS0))
      (.tick 0 dS0 (Instr.store 1 6 2 .na 0 1 none).readsArrival) := hrefS0
  have hafter2 : ∀ es : List (Option CEv),
      emitted CEv.emit es =
        [(.tick 1 (h.dur (.pick 1 5) (a7.uarch (h.timingCell (a7.ref.dom 1)))
            (ctlView (a7.ctl 1) (.pick 1 5))) (Instr.pick 1 5).readsArrival),
          (.touch 1 (h.timingCell (a7.ref.dom 1))
            (h.touch (a7.uarch (h.timingCell (a7.ref.dom 1))) (.pick 1 5)
              (touchOf (a7.ctl 1)
                ((((a7.ctl 1).atJoin (M.code r10)).withCap 1
                  (((a7.ref.held 1)[((a7.ctl 1).atJoin (M.code r10)).reg 5]?).getD noCap)).withCapLab 1
                  (joinLabel (((a7.ctl 1).atJoin (M.code r10)).lab 5)
                    (((a7.ctl 1).atJoin (M.code r10)).ctlLab))) (.pick 1 5)))),
          (.access 1 ⟨0, 0, true⟩ ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩ none dS1),
          (.tick 1 dS1 (Instr.store 1 6 2 .na 0 1 none).readsArrival),
          (.touch 1 (h.timingCell (b1.ref.dom 1))
            (h.touch (b1.uarch (h.timingCell (b1.ref.dom 1))) (.store 1 6 2 .na 0 1 none)
              (touchOf (b1.ctl 1) (((b1.ctl 1).atJoin (M.code r10)).next)
                (.store 1 6 2 .na 0 1 none)))),
          (.tick 0 (h.dur (.jump 14) (b2.uarch (h.timingCell (b2.ref.dom 0)))
            (ctlView (b2.ctl 0) (.jump 14))) (Instr.jump 14).readsArrival),
          (.touch 0 (h.timingCell (b2.ref.dom 0))
            (h.touch (b2.uarch (h.timingCell (b2.ref.dom 0))) (.jump 14)
              (touchOf (b2.ctl 0) ({ ((b2.ctl 0).atJoin (M.code r10)) with pc := 14 })
                (.jump 14)))),
          (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 1, none, 1, 0, 0⟩ none dS0),
          (.tick 0 dS0 (Instr.store 1 6 2 .na 0 1 none).readsArrival),
          (.touch 0 (h.timingCell (b3.ref.dom 0))
            (h.touch (b3.uarch (h.timingCell (b3.ref.dom 0))) (.store 1 6 2 .na 0 1 none)
              (touchOf (b3.ctl 0) (((b3.ctl 0).atJoin (M.code r10)).next)
                (.store 1 6 2 .na 0 1 none))))] →
      a7.ref.after (emitted CEv.emit es) = b.ref := by
    intro es hes
    rw [hes]
    simp only [State.after, List.foldl_cons, List.foldl_nil]
    repeat (rw [apply_touch])
    rw [← hrefP', ← hrefS1', ← hrefJ', ← hrefS0']
  have happ : ∀ (s : State) (l1 l2 : List Step),
      s.after (l1 ++ l2) = (s.after l1).after l2 :=
    fun s l1 l2 => List.foldl_append ..
  refine ⟨es1, dC, cellC, wC, visA, dA, cellA, wA, visBr, dBr, cellBr, wBr, dC3, cellC3, wC3,
    visSp, dSp, cellSp, wSp, dC4, cellC4, wC4, visG, dG, cellG, wG, dC2, cellC2, wC2, a7,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, b, hreach1, hes1, hlen17,
    ReachesBy.cons _ hstepP (ReachesBy.cons _ hstepS1 (ReachesBy.cons _ hstepJ
      (ReachesBy.cons _ hstepS0 (ReachesBy.refl b)))), by
      rw [show emitted CEv.emit (es1 ++ (r10Evs2 _ _ _ _ _ _ _ _ _ _ _ _ _ _)) =
          emitted CEv.emit es1 ++ emitted CEv.emit (r10Evs2 _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        from List.flatMap_append .., happ, hafter1]
      exact hafter2 _ rfl⟩

end Gabbro.Core.Goal.M1.RefAB2
