module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA9
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  Two allocation-and-effect refuters over machine A (NV:228 indices 18 and 27):
  granting a label-`1` cell to an outside party of clearance `0`
  (`OutsideCleared`), and a send marked released with no `release` line
  (`ReleasesDeclared`, released by a `mac` result).
-/

/-- The header of the outside refuter: context `1` is an outside party of
    clearance `0`. -/
def r18D : List DeclLine := [.outside 1 0]

/-- Its body: allocate `512` words at label `1` with the status in register `3`,
    branch on the status at line `5` to the constant there (on failure the branch
    falls through to a jump to the stop at line `7`), then grant the cell to
    context `1`. -/
def r18S : List Stmt := [.const (.num 0) 512, .allocS (.num 1) (.num 3) (.num 0) 1 0 0 false,
  .branch (.num 3) 5, .jump 7, .const (.num 2) 1, .grant (.num 1) (.num 2) none, .stop]

/-- The outside refuter text. -/
def r18 : String := printTextOf r18D r18S

theorem r18_ne : r18D.length + r18S.length ≠ 0 := by
  simp only [r18D, r18S, List.length_cons, List.length_nil]; omega

theorem r18_declPrintable : ∀ d ∈ r18D, DeclPrintable d := by
  intro d hd
  simp only [r18D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem r18_textOk : ∀ s ∈ r18S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with h | h
    · subst h
      exact stmtTextOk_allocS
    · have h4 := List.mem_cons.mp h
      rcases h4 with h | h
      · subst h
        exact stmtTextOk_branch
      · have h5 := List.mem_cons.mp h
        rcases h5 with h | h
        · subst h
          exact stmtTextOk_jump
        · have h6 := List.mem_cons.mp h
          rcases h6 with h | h
          · subst h
            exact stmtTextOk_const
          · have h7 := List.mem_cons.mp h
            rcases h7 with h | h
            · subst h
              exact stmtTextOk_grant_none
            · have h8 := List.mem_singleton.mp h
              subst h8
              exact stmtTextOk_stop

theorem r18_decls : DeclsWellFormed r18 := by
  refine declsWellFormed_printTextOf r18_declPrintable r18_textOk r18_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (r18_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [r18D, r18S,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, false_or, exists_false,
      and_true, true_and, and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true,
      true_or,
      DeclLine.outside.injEq] <;>
      first | omega | exact Iff.rfl | (simp only [domain_eq_nat]; omega) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512⟩ |
        (refine ⟨?_, ?_⟩ <;> (repeat intro) <;>
          first | omega | (subst_vars; simp only [domain_eq_nat, ctx_eq_nat]; omega) |
          (simp only [domain_eq_nat, ctx_eq_nat]; omega)) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512,
          by have h512 := pow64_ge_512; omega⟩ |
        (have h512 := pow64_ge_512; omega))

theorem r18_wellFormed : WellFormedText r18 := by
  refine wellFormedText_printTextOf r18_declPrintable r18_textOk r18_ne r18_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_cons.mp h
      rcases h3 with h | h
      · subst h
        rcases hst with h | ⟨r, h⟩ <;> cases h
      · have h4 := List.mem_cons.mp h
        rcases h4 with h | h
        · subst h
          rcases hst with h | ⟨r, h⟩
          · cases h
          · cases h
            constructor <;>
              simp only [r18D, r18S, List.length_cons, List.length_nil] <;> omega
        · have h5 := List.mem_cons.mp h
          rcases h5 with h | h
          · subst h
            rcases hst with h | ⟨r, h⟩
            · cases h
              constructor <;>
                simp only [r18D, r18S, List.length_cons, List.length_nil] <;> omega
            · cases h
          · have h6 := List.mem_cons.mp h
            rcases h6 with h | h
            · subst h
              rcases hst with h | ⟨r, h⟩ <;> cases h
            · have h7 := List.mem_cons.mp h
              rcases h7 with h | h
              · subst h
                rcases hst with h | ⟨r, h⟩ <;> cases h
              · have h8 := List.mem_singleton.mp h
                subst h8
                rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [r18D, List.mem_singleton, List.not_mem_nil, or_false] at hl
    exact absurd hl (by simp only [reduceCtorEq, not_false_eq_true])

/-- NV:228 index `18` (`OutsideCleared`): granting a label-`1` cell to an outside
    party of clearance `0`. -/
theorem k3m1_nv228_j18 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r18 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 18 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  have hrow : ∀ i ∈ rowsOfText r18, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r18 = [] := by
      show rowsOfText (printTextOf r18D r18S) = []
      rw [rowsOfText_printTextOf r18_declPrintable r18_textOk r18_ne]
      simp only [r18D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r18 = 0 := by
    show osOfText (printTextOf r18D r18S) = 0
    rw [osOfText_printTextOf r18_declPrintable r18_textOk r18_ne]
    rfl
  have hrowsH : M.rowsHold r18 h :=
    rowsHold_printHeader hE r18_declPrintable r18_textOk r18_ne hplat hblind
      hholds hrow hos
  have hout0 : (M.decl r18).outside 0 = false := by
    show (Decl.ofText (printTextOf r18D r18S)).outside 0 = false
    rw [decl_outside_printTextOf r18_declPrintable r18_textOk r18_ne]
    rfl
  have hout1 : (M.decl r18).outside 1 = true := by
    show (Decl.ofText (printTextOf r18D r18S)).outside 1 = true
    rw [decl_outside_printTextOf r18_declPrintable r18_textOk r18_ne]
    rfl
  have hclear : (M.decl r18).clearance 1 = 0 := by
    show (Decl.ofText (printTextOf r18D r18S)).clearance 1 = 0
    rw [decl_clearance_printTextOf r18_declPrintable r18_textOk r18_ne]
    rfl
  have hcode : M.code r18 = elaborateText r18 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r18D r18S) = []
      rw [devicesOfText_printTextOf r18_declPrintable r18_textOk r18_ne]
      rfl)
  have hpc0 : ((M.init r18).ctl 0).pc = 1 := by
    have h1 : ((M.init r18).ctl 0).pc = (M.code r18).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default r18_declPrintable r18_textOk r18_ne 0 (by
      simp only [r18D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr0 : (M.code r18).instr 1 = some (.const 0 512) := by
    rw [hcode]
    have h0 := elaborateText_printTextOf_instr r18_textOk r18_ne (i := 0)
      (s := .const (.num 0) 512) (by simp only [r18S, List.getElem?_cons_zero])
    simpa only [r18, elaborateStmt, elaborateOperand,
      show r18D.length + 0 = 1 from rfl] using h0
  obtain ⟨v1, cell1, w1, hstep1, hpc1, hreg1, hcap1, -, -, hctl1, href1⟩ :=
    const_act_from_init (M := M) (p := r18) (h := h)
      (not_codeFinal_of rfl rfl hout0) hout0 hpc0 hinstr0
  have hpc1' : (v1.ctl 0).pc = 2 := by
    simpa only [show (1 : Nat) + 1 = 2 from rfl] using hpc1
  have hinstr1 : (M.code r18).instr (v1.ctl 0).pc =
      some (.allocS 1 3 0 1 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1', hcode]
    have h0 := elaborateText_printTextOf_instr r18_textOk r18_ne (i := 1)
      (s := .allocS (.num 1) (.num 3) (.num 0) 1 0 0 false)
      (by simp only [r18S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r18, elaborateStmt, elaborateOperand,
      show r18D.length + 1 = 2 from rfl] using h0
  have hstart1 : v1.ref.started 0 = true := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.1]
    rfl
  have hend1 : v1.ref.ended 0 = false := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.2.1]
    rfl
  have hreg01 : ((v1.ctl 0).atJoin (M.code r18)).reg 0 = 512 :=
    (ctl_atJoin_fields hctl1 (M.code r18)).2.1 0 |>.trans (by
      have h1 := hreg1 0
      simpa only [↓reduceIte,
        show (512 : Nat) % 2 ^ 64 = 512 from Nat.mod_eq_of_lt (by omega)] using h1)
  have hcells1 : v1.ref.cells = fun _ => none := by
    rw [href1, (apply_tick_fields _ 0 _ _).1]
    rfl
  have hdurn : (M.init r18).ref.durRegion = none := by
    show durableOfText (printTextOf r18D r18S) = none
    rw [durableOfText_printTextOf r18_declPrintable r18_textOk r18_ne]
    rfl
  have hdurR1 : v1.ref.durRegion = none := by
    rw [href1]
    exact hdurn
  set d2 := h.dur (.allocS 1 3 0 1 0 0 (fun _ => some (0, 1)) false)
      (v1.uarch (h.timingCell (v1.ref.dom 0)))
      (ctlView (v1.ctl 0) (.allocS 1 3 0 1 0 0 (fun _ => some (0, 1)) false)) with hd2def
  obtain ⟨v2, cell2, w2, hstep2, hcap2, hpc2, hctl2, hreg2v2, -, -, href2⟩ :=
    allocS_act (M := M) (p := r18) (h := h) (u := v1) (entry := 2) (label := 1) (st := 3)
      hout0 (not_codeFinal_of hstart1 hend1 hout0) hstart1 hend1 hpc1' hctl1
      (by have h := hinstr1; rw [hpc1'] at h; exact h) hreg01 hpage hcells1 hdurR1
  have hpc2' : (v2.ctl 0).pc = 3 := by
    simpa only [show (2 : Nat) + 1 = 3 from rfl] using hpc2
  have hstart2 : v2.ref.started 0 = true := by
    rw [href2]
    show (Step.apply (Step.apply v1.ref
      (.alloc 0 0 512 1 .data 0 d2 (fun _ => some (0, 1)) false
      (joinLabel (((v1.ctl 0).atJoin (M.code r18)).lab 0)
        (((v1.ctl 0).atJoin (M.code r18)).ctlLab)))) (.tick 0 _ _)).started 0 =
      true
    rw [(apply_tick_fields _ 0 _ _).2.2.1]
    exact hstart1
  have hend2 : v2.ref.ended 0 = false := by
    rw [href2]
    show (Step.apply (Step.apply v1.ref
      (.alloc 0 0 512 1 .data 0 d2 (fun _ => some (0, 1)) false
      (joinLabel (((v1.ctl 0).atJoin (M.code r18)).lab 0)
        (((v1.ctl 0).atJoin (M.code r18)).ctlLab)))) (.tick 0 _ _)).ended 0 =
      false
    rw [(apply_tick_fields _ 0 _ _).2.2.2.1]
    exact hend1
  set dB := h.dur (.branch 3 5) (v2.uarch (h.timingCell (v2.ref.dom 0)))
      (ctlView (v2.ctl 0) (.branch 3 5)) with hdBdef
  set cellB := h.timingCell (v2.ref.dom 0) with hcellBdef
  set wB := h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.branch 3 5)
      (touchOf (v2.ctl 0) (((v2.ctl 0).atJoin (M.code r18)).branched 3 5)
        (.branch 3 5)) with hwBdef
  have hinstrB : (M.code r18).instr (v2.ctl 0).pc = some (.branch 3 5) := by
    rw [hpc2', hcode]
    have h0 := elaborateText_printTextOf_instr r18_textOk r18_ne (i := 2)
      (s := .branch (.num 3) 5)
      (by simp only [r18S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r18, elaborateStmt, elaborateOperand,
      show r18D.length + 2 = 3 from rfl] using h0
  have hreg3ne : ((v2.ctl 0).atJoin (M.code r18)).reg 3 ≠ 0 := by
    have h1 := (ctl_atJoin_fields_gen (l := v2.ctl 0) (M.code r18)).2.1 3
    have h2 := hreg2v2 3
    rw [h1, h2]
    simp only [↓reduceIte]
    omega
  obtain ⟨vb, hstepB, hpcB, -, -, -, hcapB, -, -, -, -, -, hrefB⟩ :=
    branch_act (M := M) (p := r18) (h := h) (u := v2) (entry := 3) (st := 3) (tgt := 5)
      hout0 (not_codeFinal_of hstart2 hend2 hout0) hstart2 hend2 hpc2' hctl2
      (by have h := hinstrB; rw [hpc2'] at h; exact h) hreg3ne
  have hcapB' : (vb.ctl 0).cap 1 = ⟨0, 0, true⟩ :=
    hcapB 1 |>.trans ((ctl_atJoin_fields_gen (l := v2.ctl 0) (M.code r18)).2.2.2.1 1 |>.trans hcap2)
  have hstartB : vb.ref.started 0 = true := by
    rw [hrefB]
    show (Step.apply v2.ref (.tick 0 _ _)).started 0 = true
    rw [(apply_tick_fields _ 0 _ _).2.2.1]
    exact hstart2
  have hendB : vb.ref.ended 0 = false := by
    rw [hrefB]
    show (Step.apply v2.ref (.tick 0 _ _)).ended 0 = false
    rw [(apply_tick_fields _ 0 _ _).2.2.2.1]
    exact hend2
  have hinstr2 : (M.code r18).instr (vb.ctl 0).pc = some (.const 2 1) := by
    rw [hpcB, hcode]
    have h0 := elaborateText_printTextOf_instr r18_textOk r18_ne (i := 4)
      (s := .const (.num 2) 1)
      (by simp only [r18S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r18, elaborateStmt, elaborateOperand,
      show r18D.length + 4 = 5 from rfl] using h0
  have hexec2 : Exec h vb.ref 0 ((vb.ctl 0).atJoin (M.code r18))
      (h.dur (.const 2 1) (vb.uarch (h.timingCell (vb.ref.dom 0)))
        (ctlView (vb.ctl 0) (.const 2 1)))
      vb.wallTimeline (.const 2 1) none
      (Ctl.next (((vb.ctl 0).atJoin (M.code r18)).set 2 1
        ((((vb.ctl 0).atJoin (M.code r18)).ctlLab)))) :=
    Exec.const 2 1
  obtain ⟨v3, hstep3, hvctl3, -, href3⟩ := act_from (M := M) (p := r18) (h := h)
    (u := vb) (c := 0) (instr := .const 2 1) (r := none)
    (l := Ctl.next (((vb.ctl 0).atJoin (M.code r18)).set 2 1
      ((((vb.ctl 0).atJoin (M.code r18)).ctlLab))))
    (not_codeFinal_of hstartB hendB hout0) hout0 hstartB hendB hinstr2 hexec2
  have hpc3 : (v3.ctl 0).pc = 6 := by
    rw [hvctl3]
    show ((vb.ctl 0).atJoin (M.code r18)).pc + 1 = 6
    rw [(ctl_atJoin_fields_gen (l := vb.ctl 0) (M.code r18)).1, hpcB]
  have hreg2 : (v3.ctl 0).reg 2 = 1 := by
    rw [hvctl3]
    show upd ((vb.ctl 0).atJoin (M.code r18)).reg 2 (1 % 2 ^ 64) 2 = 1
    rw [updAtSelf, Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 64 by omega)]
  have hcap3 : (v3.ctl 0).cap 1 = ⟨0, 0, true⟩ := by
    rw [hvctl3]
    exact (ctl_atJoin_fields_gen (l := vb.ctl 0) (M.code r18)).2.2.2.1 1 |>.trans hcapB'
  have hinstr3 : (M.code r18).instr (v3.ctl 0).pc = some (.grant 1 2 none) := by
    rw [hpc3, hcode]
    have h0 := elaborateText_printTextOf_instr r18_textOk r18_ne (i := 5)
      (s := .grant (.num 1) (.num 2) none)
      (by simp only [r18S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r18, elaborateStmt, elaborateOperand,
      show r18D.length + 5 = 6 from rfl, Option.map_none] using h0
  have hexec3 : ∃ l, Exec h v3.ref 0 ((v3.ctl 0).atJoin (M.code r18))
      (h.dur (.grant 1 2 none) (v3.uarch (h.timingCell (v3.ref.dom 0)))
        (ctlView (v3.ctl 0) (.grant 1 2 none)))
      v3.wallTimeline (.grant 1 2 none) (some (.grant 0 1 ⟨0, 0, true⟩ none (joinLabel (joinLabel (cellLabel v3.ref ⟨0, 0, true⟩) (((v3.ctl 0).atJoin (M.code r18)).capLab 1)) (((v3.ctl 0).atJoin (M.code r18)).ctlLab)))) l := by
    have h0 := Exec.grant (hw := h) (s := v3.ref) (c := 0)
      (l := (v3.ctl 0).atJoin (M.code r18))
      (d := h.dur (.grant 1 2 none) (v3.uarch (h.timingCell (v3.ref.dom 0)))
        (ctlView (v3.ctl 0) (.grant 1 2 none)))
      (tl := v3.wallTimeline) 1 2 none
    have hregL : ((v3.ctl 0).atJoin (M.code r18)).reg 2 = 1 :=
      (ctl_atJoin_fields_gen (l := v3.ctl 0) (M.code r18)).2.1 2 |>.trans hreg2
    have hcapL : ((v3.ctl 0).atJoin (M.code r18)).cap 1 = ⟨0, 0, true⟩ :=
      (ctl_atJoin_fields_gen (l := v3.ctl 0) (M.code r18)).2.2.2.1 1 |>.trans hcap3
    simp only [hregL, hcapL, authMsg] at h0
    exact ⟨_, h0⟩
  obtain ⟨l3, hexec3⟩ := hexec3
  have hstart3 : v3.ref.started 0 = true := by
    rw [href3]
    show (Step.apply vb.ref (.tick 0 _ _)).started 0 = true
    rw [(apply_tick_fields _ 0 _ _).2.2.1]
    exact hstartB
  have hend3 : v3.ref.ended 0 = false := by
    rw [href3]
    show (Step.apply vb.ref (.tick 0 _ _)).ended 0 = false
    rw [(apply_tick_fields _ 0 _ _).2.2.2.1]
    exact hendB
  obtain ⟨v4, hstep4, -, -, -⟩ := act_from (M := M) (p := r18) (h := h)
    (u := v3) (c := 0) (instr := .grant 1 2 none)
    (r := some (.grant 0 1 ⟨0, 0, true⟩ none (joinLabel (joinLabel (cellLabel v3.ref ⟨0, 0, true⟩) (((v3.ctl 0).atJoin (M.code r18)).capLab 1)) (((v3.ctl 0).atJoin (M.code r18)).ctlLab)))) (l := l3)
    (not_codeFinal_of hstart3 hend3 hout0) hout0 hstart3 hend3 hinstr3 hexec3
  refine ⟨r18, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r18_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), _, v4,
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2
      (ReachesBy.cons _ hstepB (ReachesBy.cons _ hstep3
        (ReachesBy.cons _ hstep4 (ReachesBy.refl v4))))), ?_⟩
  intro hg
  have h18 : OutsideCleared (M.decl r18) h (M.start r18) (emitted CEv.emit _) := hg
  have href1' : v1.ref = Step.apply (M.start r18)
      (.tick 0 (h.dur (.const 0 512) ((M.init r18).uarch (h.timingCell ((M.init r18).ref.dom 0)))
        (ctlView ((M.init r18).ctl 0) (.const 0 512))) false) := href1
  have hrefB' : vb.ref = Step.apply v2.ref
      (.tick 0 (h.dur (.branch 3 5) (v2.uarch (h.timingCell (v2.ref.dom 0)))
        (ctlView (v2.ctl 0) (.branch 3 5))) (Instr.branch 3 5).readsArrival) := hrefB
  have href3' : v3.ref = Step.apply vb.ref
      (.tick 0 (h.dur (.const 2 1) (vb.uarch (h.timingCell (vb.ref.dom 0)))
        (ctlView (vb.ctl 0) (.const 2 1))) false) := href3
  have hstate3 : (M.start r18).after
      [.tick 0 (h.dur (.const 0 512) ((M.init r18).uarch (h.timingCell ((M.init r18).ref.dom 0)))
          (ctlView ((M.init r18).ctl 0) (.const 0 512))) false,
        .touch 0 cell1 w1,
        .alloc 0 0 512 1 .data 0 d2 (fun _ => some (0, 1)) false
        (joinLabel (((v1.ctl 0).atJoin (M.code r18)).lab 0) (((v1.ctl 0).atJoin (M.code r18)).ctlLab)),
        .tick 0 d2 (Instr.allocS 1 3 0 1 0 0 (fun _ => some (0, 1)) false).readsArrival,
        .touch 0 cell2 w2,
        .tick 0 dB (Instr.branch 3 5).readsArrival,
        .touch 0 cellB wB,
        .tick 0 (h.dur (.const 2 1) (vb.uarch (h.timingCell (vb.ref.dom 0)))
          (ctlView (vb.ctl 0) (.const 2 1))) false,
        .touch 0 (h.timingCell (vb.ref.dom 0))
          (h.touch (vb.uarch (h.timingCell (vb.ref.dom 0))) (.const 2 1)
            (touchOf (vb.ctl 0)
              (Ctl.next (((vb.ctl 0).atJoin (M.code r18)).set 2 1
                (((vb.ctl 0).atJoin (M.code r18)).ctlLab))) (.const 2 1)))] = v3.ref := by
    show Step.apply (Step.apply (Step.apply (Step.apply (Step.apply (Step.apply (Step.apply (Step.apply
            (Step.apply (M.start r18)
          (.tick 0 (h.dur (.const 0 512) ((M.init r18).uarch (h.timingCell ((M.init r18).ref.dom 0)))
            (ctlView ((M.init r18).ctl 0) (.const 0 512))) false))
          (.touch 0 cell1 w1))
          (.alloc 0 0 512 1 .data 0 d2 (fun _ => some (0, 1)) false
          (joinLabel (((v1.ctl 0).atJoin (M.code r18)).lab 0) (((v1.ctl 0).atJoin (M.code r18)).ctlLab))))
          (.tick 0 d2 (Instr.allocS 1 3 0 1 0 0 (fun _ => some (0, 1)) false).readsArrival))
          (.touch 0 cell2 w2))
          (.tick 0 dB (Instr.branch 3 5).readsArrival))
          (.touch 0 cellB wB))
          (.tick 0 (h.dur (.const 2 1) (vb.uarch (h.timingCell (vb.ref.dom 0)))
            (ctlView (vb.ctl 0) (.const 2 1))) false))
          (.touch 0 (h.timingCell (vb.ref.dom 0))
            (h.touch (vb.uarch (h.timingCell (vb.ref.dom 0))) (.const 2 1)
              (touchOf (vb.ctl 0)
                (Ctl.next (((vb.ctl 0).atJoin (M.code r18)).set 2 1
                  (((vb.ctl 0).atJoin (M.code r18)).ctlLab))) (.const 2 1)))) = v3.ref
    repeat (rw [apply_touch])
    rw [hd2def, hdBdef, hcellBdef, ← href1', ← href2, ← hrefB', ← href3']
  have h0 : outsideClearAt (M.decl r18) h v3.ref (.grant 0 1 ⟨0, 0, true⟩ none (joinLabel (joinLabel (cellLabel v3.ref ⟨0, 0, true⟩) (((v3.ctl 0).atJoin (M.code r18)).capLab 1)) (((v3.ctl 0).atJoin (M.code r18)).ctlLab))) := by
    have h0list : outsideClearAt (M.decl r18) h ((M.start r18).after
        [.tick 0 (h.dur (.const 0 512) ((M.init r18).uarch (h.timingCell ((M.init r18).ref.dom 0)))
            (ctlView ((M.init r18).ctl 0) (.const 0 512))) false,
          .touch 0 cell1 w1,
          .alloc 0 0 512 1 .data 0 d2 (fun _ => some (0, 1)) false
          (joinLabel (((v1.ctl 0).atJoin (M.code r18)).lab 0) (((v1.ctl 0).atJoin (M.code r18)).ctlLab)),
          .tick 0 d2 (Instr.allocS 1 3 0 1 0 0 (fun _ => some (0, 1)) false).readsArrival,
          .touch 0 cell2 w2,
          .tick 0 dB (Instr.branch 3 5).readsArrival,
          .touch 0 cellB wB,
          .tick 0 (h.dur (.const 2 1) (vb.uarch (h.timingCell (vb.ref.dom 0)))
            (ctlView (vb.ctl 0) (.const 2 1))) false,
          .touch 0 (h.timingCell (vb.ref.dom 0))
            (h.touch (vb.uarch (h.timingCell (vb.ref.dom 0))) (.const 2 1)
              (touchOf (vb.ctl 0)
                (Ctl.next (((vb.ctl 0).atJoin (M.code r18)).set 2 1
                  (((vb.ctl 0).atJoin (M.code r18)).ctlLab))) (.const 2 1)))])
        (.grant 0 1 ⟨0, 0, true⟩ none (joinLabel (joinLabel (cellLabel v3.ref ⟨0, 0, true⟩) (((v3.ctl 0).atJoin (M.code r18)).capLab 1)) (((v3.ctl 0).atJoin (M.code r18)).ctlLab))) :=
      h18 9 (.grant 0 1 ⟨0, 0, true⟩ none (joinLabel (joinLabel (cellLabel v3.ref ⟨0, 0, true⟩) (((v3.ctl 0).atJoin (M.code r18)).capLab 1)) (((v3.ctl 0).atJoin (M.code r18)).ctlLab))) (by rfl)
    rw [hstate3] at h0list
    exact h0list
  have hcell0 : v3.ref.cells 0 = some ⟨512, v1.ref.dom 0,
      (v1.ref.cells 0).elim 0 (fun c => c.gen + 1), 1, .data, 0, .live,
      (fun _ => some (0, 1)), false⟩ := by
    have e2 : v2.ref.cells 0 = some ⟨512, v1.ref.dom 0,
        (v1.ref.cells 0).elim 0 (fun c => c.gen + 1), 1, .data, 0, .live,
        (fun _ => some (0, 1)), false⟩ := by
      rw [href2]
      show (Step.apply (Step.apply v1.ref
        (.alloc 0 0 512 1 .data 0 d2 (fun _ => some (0, 1)) false
        (joinLabel (((v1.ctl 0).atJoin (M.code r18)).lab 0) (((v1.ctl 0).atJoin (M.code r18)).ctlLab))))
        (.tick 0 d2 (Instr.allocS 1 3 0 1 0 0 (fun _ => some (0, 1)) false).readsArrival)).cells 0 =
        some ⟨512, v1.ref.dom 0, (v1.ref.cells 0).elim 0 (fun c => c.gen + 1), 1, .data, 0,
          .live, (fun _ => some (0, 1)), false⟩
      rw [(apply_tick_fields _ 0 _ _).1,
        (apply_alloc_fields v1.ref 0 0 512 1 .data 0 d2 (fun _ => some (0, 1)) false
        (joinLabel (((v1.ctl 0).atJoin (M.code r18)).lab 0) (((v1.ctl 0).atJoin (M.code r18)).ctlLab))).1]
      exact updAtSelf _ _ _
    rw [href3', (apply_tick_fields _ 0 _ _).1, hrefB', (apply_tick_fields _ 0 _ _).1]
    exact e2
  obtain ⟨⟨cell, hcell⟩, hflow, _hk, _hp⟩ := h0.1 hout1
  have hcell' : v3.ref.cells 0 = some cell := hcell
  rw [hcell0] at hcell'
  injection hcell' with hceq
  subst hceq
  have hflow' : Flows ((v3.ref.cells 0).elim 0 Cell.label) ((M.decl r18).clearance 1) :=
    hflow
  rw [hcell0, hclear] at hflow'
  exact absurd hflow' (show ¬ Flows 1 0 from by decide)

end Gabbro.Core.Goal.M1.RefAB
