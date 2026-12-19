module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA6
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  Declared-bounds refuters over machine A (NV:228 indices 11 and 16): a budget of
  `1` against three unit-duration instructions, and a memory limit of `1` word
  against one allocation of `512` words. Both bodies start with a `const`.
-/

/-- The header of the budget refuter: domain `0` may spend `1`. -/
def r11D : List DeclLine := [.budget 0 1]

/-- Its body: three `const` instructions. -/
def r11S : List Stmt := [.const (.num 0) 0, .const (.num 0) 0, .const (.num 0) 0, .stop]

/-- The budget refuter text. -/
def r11 : String := printTextOf r11D r11S

theorem r11_ne : r11D.length + r11S.length ≠ 0 := by
  simp only [r11D, r11S, List.length_cons, List.length_nil]; omega

theorem r11_declPrintable : ∀ d ∈ r11D, DeclPrintable d := by
  intro d hd
  simp only [r11D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem r11_textOk : ∀ s ∈ r11S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with h | h
    · subst h
      exact stmtTextOk_const
    · have h4 := List.mem_cons.mp h
      rcases h4 with rfl | h4
      · exact stmtTextOk_const
      · have hStop := List.mem_singleton.mp h4
        subst hStop
        exact stmtTextOk_stop

theorem r11_decls : DeclsWellFormed r11 := by
  refine declsWellFormed_printTextOf r11_declPrintable r11_textOk r11_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (r11_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [r11D, r11S,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, false_or, exists_false,
      and_true, true_and, and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true,
      true_or,
      DeclLine.budget.injEq] <;>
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

theorem r11_wellFormed : WellFormedText r11 := by
  refine wellFormedText_printTextOf r11_declPrintable r11_textOk r11_ne r11_decls rfl ?_ ?_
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
        rcases h4 with rfl | h4
        · rcases hst with h | ⟨r, h⟩ <;> cases h
        · have hStop := List.mem_singleton.mp h4
          subst hStop
          rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [r11D, List.mem_singleton, List.not_mem_nil, or_false] at hl
    exact absurd hl (by simp only [reduceCtorEq, not_false_eq_true])

/-- NV:228 index `11` (`BudgetsMet`): three unit instructions spend `3` of a budget
    of `1`. -/
theorem k3m1_nv228_j11 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r11 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 11 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, hdur, _, _, _, _, _, hholds⟩ :=
    refHwExists
  have hrow : ∀ i ∈ rowsOfText r11, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r11 = [] := by
      show rowsOfText (printTextOf r11D r11S) = []
      rw [rowsOfText_printTextOf r11_declPrintable r11_textOk r11_ne]
      simp only [r11D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r11 = 0 := by
    show osOfText (printTextOf r11D r11S) = 0
    rw [osOfText_printTextOf r11_declPrintable r11_textOk r11_ne]
    rfl
  have hrowsH : M.rowsHold r11 h :=
    rowsHold_printHeader hE r11_declPrintable r11_textOk r11_ne hplat hblind
      hholds hrow hos
  have hout0 : (M.decl r11).outside 0 = false := by
    show (Decl.ofText (printTextOf r11D r11S)).outside 0 = false
    rw [decl_outside_printTextOf r11_declPrintable r11_textOk r11_ne]
    rfl
  have hcode : M.code r11 = elaborateText r11 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r11D r11S) = []
      rw [devicesOfText_printTextOf r11_declPrintable r11_textOk r11_ne]
      rfl)
  have hpc0 : ((M.init r11).ctl 0).pc = 1 := by
    have h1 : ((M.init r11).ctl 0).pc = (M.code r11).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default r11_declPrintable r11_textOk r11_ne 0 (by
      simp only [r11D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr0 : (M.code r11).instr 1 = some (.const 0 0) := by
    rw [hcode]
    have h0 := elaborateText_printTextOf_instr r11_textOk r11_ne (i := 0)
      (s := .const (.num 0) 0) (by simp only [r11S, List.getElem?_cons_zero])
    simpa only [r11, elaborateStmt, elaborateOperand,
      show r11D.length + 0 = 1 from rfl] using h0
  obtain ⟨v1, cell1, w1, hstep1, hpc1, hreg1, hcap1, -, -, hctl1, href1⟩ :=
    const_act_from_init (M := M) (p := r11) (h := h)
      (not_codeFinal_of rfl rfl hout0) hout0 hpc0 hinstr0
  have hpc1' : (v1.ctl 0).pc = 2 := by
    simpa only [show (1 : Nat) + 1 = 2 from rfl] using hpc1
  have hinstr1 : (M.code r11).instr (v1.ctl 0).pc = some (.const 0 0) := by
    rw [hpc1', hcode]
    have h0 := elaborateText_printTextOf_instr r11_textOk r11_ne (i := 1)
      (s := .const (.num 0) 0)
      (by simp only [r11S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r11, elaborateStmt, elaborateOperand,
      show r11D.length + 1 = 2 from rfl] using h0
  have hexec1 : Exec h v1.ref 0 ((v1.ctl 0).atJoin (M.code r11))
      (h.dur (.const 0 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
        (ctlView (v1.ctl 0) (.const 0 0)))
      v1.wallTimeline (.const 0 0) none
      (Ctl.next (((v1.ctl 0).atJoin (M.code r11)).set 0 0
        (((v1.ctl 0).atJoin (M.code r11)).ctlLab))) :=
    Exec.const 0 0
  have hstart1 : v1.ref.started 0 = true := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.1]
    rfl
  have hend1 : v1.ref.ended 0 = false := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.2.1]
    rfl
  obtain ⟨v2, hstep2, hvctl2, -, href2⟩ := act_from (M := M) (p := r11) (h := h)
    (u := v1) (c := 0) (instr := .const 0 0) (r := none)
    (l := Ctl.next (((v1.ctl 0).atJoin (M.code r11)).set 0 0
      (((v1.ctl 0).atJoin (M.code r11)).ctlLab)))
    (not_codeFinal_of hstart1 hend1 hout0) hout0 hstart1 hend1 hinstr1 hexec1
  have hpc2 : (v2.ctl 0).pc = 3 := by
    rw [hvctl2]
    show ((v1.ctl 0).atJoin (M.code r11)).pc + 1 = 3
    rw [(ctl_atJoin_fields hctl1 (M.code r11)).1, hpc1']
  have hctl2 : (v2.ctl 0).ctl = [] := by
    rw [hvctl2]
    exact (ctl_atJoin_fields hctl1 (M.code r11)).2.2.2.2.2.2.2.2.2.1
  have hinstr2 : (M.code r11).instr (v2.ctl 0).pc = some (.const 0 0) := by
    rw [hpc2, hcode]
    have h0 := elaborateText_printTextOf_instr r11_textOk r11_ne (i := 2)
      (s := .const (.num 0) 0)
      (by simp only [r11S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r11, elaborateStmt, elaborateOperand,
      show r11D.length + 2 = 3 from rfl] using h0
  have hexec2 : Exec h v2.ref 0 ((v2.ctl 0).atJoin (M.code r11))
      (h.dur (.const 0 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
        (ctlView (v2.ctl 0) (.const 0 0)))
      v2.wallTimeline (.const 0 0) none
      (Ctl.next (((v2.ctl 0).atJoin (M.code r11)).set 0 0
        (((v2.ctl 0).atJoin (M.code r11)).ctlLab))) :=
    Exec.const 0 0
  have hstart2 : v2.ref.started 0 = true := by
    rw [href2]
    show (Step.apply v1.ref (.tick 0 _ _)).started 0 = true
    rw [(apply_tick_fields _ 0 _ _).2.2.1]
    exact hstart1
  have hend2 : v2.ref.ended 0 = false := by
    rw [href2]
    show (Step.apply v1.ref (.tick 0 _ _)).ended 0 = false
    rw [(apply_tick_fields _ 0 _ _).2.2.2.1]
    exact hend1
  obtain ⟨v3, hstep3, -, -, href3⟩ := act_from (M := M) (p := r11) (h := h)
    (u := v2) (c := 0) (instr := .const 0 0) (r := none)
    (l := Ctl.next (((v2.ctl 0).atJoin (M.code r11)).set 0 0
      (((v2.ctl 0).atJoin (M.code r11)).ctlLab)))
    (not_codeFinal_of hstart2 hend2 hout0) hout0 hstart2 hend2 hinstr2 hexec2
  refine ⟨r11, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r11_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), _, v3,
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2
      (ReachesBy.cons _ hstep3 (ReachesBy.refl v3))), ?_⟩
  intro hg
  have h11 : BudgetsMet (M.decl r11).budget (M.start r11) (emitted CEv.emit _) := hg
  have hbudget : (M.decl r11).budget 0 = some 1 := by
    show (Decl.ofText (printTextOf r11D r11S)).budget 0 = some 1
    rw [decl_budget_printTextOf r11_declPrintable r11_textOk r11_ne]
    rfl
  have hdom0 : (M.init r11).ref.dom 0 = 0 := by
    show domainsOfText (printTextOf r11D r11S) 0 = 0
    rw [domainsOfText_printTextOf r11_declPrintable r11_textOk r11_ne]
    rfl
  have harch0 : (M.init r11).ref.archElapsed 0 = 0 := rfl
  have harch : v3.ref.archElapsed 0 = 3 := by
    rw [href3, href2, href1]
    simp only [applyOpt, hdur,
      (apply_tick_fields _ 0 _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      (apply_tick_fields _ 0 _ _).2.2.2.2.1, updAtSelf, hdom0, harch0]
  have h0 : ((M.start r11).after (List.take 6 (emitted CEv.emit _))).archElapsed 0 -
      ((M.start r11).after (List.take 0 (emitted CEv.emit _))).archElapsed 0 ≤ 1 :=
    h11 0 1 hbudget 0 6 (Nat.zero_le 6) (fun m _ hm hcrash => by
      interval_cases m <;> cases hcrash)
  have href1' : v1.ref = Step.apply (M.start r11)
      (.tick 0 (h.dur (.const 0 0) ((M.init r11).uarch (h.timingCell ((M.init r11).ref.dom 0)))
        (ctlView ((M.init r11).ctl 0) (.const 0 0))) false) := href1
  have href2' : v2.ref = Step.apply v1.ref
      (.tick 0 (h.dur (.const 0 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
        (ctlView (v1.ctl 0) (.const 0 0))) false) := href2
  have href3' : v3.ref = Step.apply v2.ref
      (.tick 0 (h.dur (.const 0 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
        (ctlView (v2.ctl 0) (.const 0 0))) false) := href3
  have hstate : (M.start r11).after
      [.tick 0 (h.dur (.const 0 0) ((M.init r11).uarch (h.timingCell ((M.init r11).ref.dom 0)))
          (ctlView ((M.init r11).ctl 0) (.const 0 0))) false,
        .touch 0 cell1 w1,
        .tick 0 (h.dur (.const 0 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
          (ctlView (v1.ctl 0) (.const 0 0))) false,
        .touch 0 (h.timingCell (v1.ref.dom 0))
          (h.touch (v1.uarch (h.timingCell (v1.ref.dom 0))) (.const 0 0)
            (touchOf (v1.ctl 0)
              (Ctl.next (((v1.ctl 0).atJoin (M.code r11)).set 0 0
                (((v1.ctl 0).atJoin (M.code r11)).ctlLab))) (.const 0 0))),
        .tick 0 (h.dur (.const 0 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
          (ctlView (v2.ctl 0) (.const 0 0))) false,
        .touch 0 (h.timingCell (v2.ref.dom 0))
          (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.const 0 0)
            (touchOf (v2.ctl 0)
              (Ctl.next (((v2.ctl 0).atJoin (M.code r11)).set 0 0
                (((v2.ctl 0).atJoin (M.code r11)).ctlLab))) (.const 0 0)))] = v3.ref := by
    show (M.start r11).after
      [.tick 0 (h.dur (.const 0 0) ((M.init r11).uarch (h.timingCell ((M.init r11).ref.dom 0)))
          (ctlView ((M.init r11).ctl 0) (.const 0 0))) false,
        .touch 0 cell1 w1,
        .tick 0 (h.dur (.const 0 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
          (ctlView (v1.ctl 0) (.const 0 0))) false,
        .touch 0 (h.timingCell (v1.ref.dom 0))
          (h.touch (v1.uarch (h.timingCell (v1.ref.dom 0))) (.const 0 0)
            (touchOf (v1.ctl 0)
              (Ctl.next (((v1.ctl 0).atJoin (M.code r11)).set 0 0
                (((v1.ctl 0).atJoin (M.code r11)).ctlLab))) (.const 0 0))),
        .tick 0 (h.dur (.const 0 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
          (ctlView (v2.ctl 0) (.const 0 0))) false,
        .touch 0 (h.timingCell (v2.ref.dom 0))
          (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.const 0 0)
            (touchOf (v2.ctl 0)
              (Ctl.next (((v2.ctl 0).atJoin (M.code r11)).set 0 0
                (((v2.ctl 0).atJoin (M.code r11)).ctlLab))) (.const 0 0)))] = v3.ref
    show Step.apply (Step.apply (Step.apply (Step.apply (Step.apply
        (Step.apply (M.start r11)
          (.tick 0 (h.dur (.const 0 0) ((M.init r11).uarch (h.timingCell ((M.init r11).ref.dom 0)))
            (ctlView ((M.init r11).ctl 0) (.const 0 0))) false))
          (.touch 0 cell1 w1))
          (.tick 0 (h.dur (.const 0 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
            (ctlView (v1.ctl 0) (.const 0 0))) false))
          (.touch 0 (h.timingCell (v1.ref.dom 0))
            (h.touch (v1.uarch (h.timingCell (v1.ref.dom 0))) (.const 0 0)
              (touchOf (v1.ctl 0)
                (Ctl.next (((v1.ctl 0).atJoin (M.code r11)).set 0 0
                  (((v1.ctl 0).atJoin (M.code r11)).ctlLab))) (.const 0 0)))))
          (.tick 0 (h.dur (.const 0 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
            (ctlView (v2.ctl 0) (.const 0 0))) false))
          (.touch 0 (h.timingCell (v2.ref.dom 0))
            (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.const 0 0)
              (touchOf (v2.ctl 0)
                (Ctl.next (((v2.ctl 0).atJoin (M.code r11)).set 0 0
                  (((v2.ctl 0).atJoin (M.code r11)).ctlLab))) (.const 0 0)))) = v3.ref
    repeat (rw [apply_touch])
    rw [← href1', ← href2', ← href3']
  have h0' : ((M.start r11).after
      [.tick 0 (h.dur (.const 0 0) ((M.init r11).uarch (h.timingCell ((M.init r11).ref.dom 0)))
          (ctlView ((M.init r11).ctl 0) (.const 0 0))) false,
        .touch 0 cell1 w1,
        .tick 0 (h.dur (.const 0 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
          (ctlView (v1.ctl 0) (.const 0 0))) false,
        .touch 0 (h.timingCell (v1.ref.dom 0))
          (h.touch (v1.uarch (h.timingCell (v1.ref.dom 0))) (.const 0 0)
            (touchOf (v1.ctl 0)
              (Ctl.next (((v1.ctl 0).atJoin (M.code r11)).set 0 0
                (((v1.ctl 0).atJoin (M.code r11)).ctlLab))) (.const 0 0))),
        .tick 0 (h.dur (.const 0 0) (v2.uarch (h.timingCell (v2.ref.dom 0)))
          (ctlView (v2.ctl 0) (.const 0 0))) false,
        .touch 0 (h.timingCell (v2.ref.dom 0))
          (h.touch (v2.uarch (h.timingCell (v2.ref.dom 0))) (.const 0 0)
            (touchOf (v2.ctl 0)
              (Ctl.next (((v2.ctl 0).atJoin (M.code r11)).set 0 0
                (((v2.ctl 0).atJoin (M.code r11)).ctlLab))) (.const 0 0)))]).archElapsed 0 -
      ((M.start r11).after (List.take 0 (emitted CEv.emit _))).archElapsed 0 ≤ 1 := h0
  rw [hstate, harch] at h0'
  exact absurd h0' (show ¬ ((3 : Nat) - 0 ≤ 1) from by omega)

end Gabbro.Core.Goal.M1.RefAB
