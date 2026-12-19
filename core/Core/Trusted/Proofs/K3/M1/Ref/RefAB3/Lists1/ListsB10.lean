module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB9

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuters (NV:230) with no A counterpart, on new one-instruction
  texts: a `ctEq` through the empty handle (`Spatial`, index `1`) and a
  `free` of the empty handle (`Temporal`, index `2`), each by its single
  emitting instruction with tick and touch through the generic bridge.
-/

/-- The body of the spatial refuter: compare the empty handle with itself. -/
def rB1S : List Stmt := [.ctEq (.num 0) (.num 0) (.num 0), .stop]

/-- The spatial refuter text. -/
def rB1 : String := printTextOf [] rB1S

theorem rB1_ne : ([] : List DeclLine).length + rB1S.length ≠ 0 := by
  simp only [rB1S, List.length_cons, List.length_nil]; omega

theorem rB1_textOk : ∀ s ∈ rB1S, StmtTextOk s := by
  intro s hs
  simp only [rB1S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_ctEq
  · exact stmtTextOk_stop

theorem rB1_wellFormed : WellFormedText rB1 :=
  wellFormed_printNil rB1_textOk rB1_ne (by rfl) (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [rB1S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The comparison event of the spatial refuter: the empty handle against
    itself, at duration `1` with no updates read. -/
def ctEqEvB1 : Ev := .ctEq 0 noHandle noHandle 1 none none

/-- The execution of the comparison of `rB1`. -/
def xCtEqB1 : Execution := Execution.ofList [ctEqEvB1, tickEvN, touchEvN] (fun _ => 0) none

/-- NV:230 index `1` (`Spatial`): the comparison of `rB1` compares a handle
    no cell was created for. -/
theorem k3m1_nv230_j1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB1 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 1 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code rB1 = elaborateText rB1 :=
    code_eq_elaborate hE (devices_printNil rB1_textOk rB1_ne)
  have hpc : (TCtl.init (M.code rB1) 0).pc = 0 := by
    show (M.code rB1).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB1_textOk rB1_ne 0 (by rfl)
  have hinstr : (M.code rB1).instr (TCtl.init (M.code rB1) 0).pc =
      some (.ctEq 0 0 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB1_textOk rB1_ne (i := 0)
      (s := .ctEq (.num 0) (.num 0) (.num 0))
      (by simp only [rB1S, List.getElem?_cons_zero])
    simpa only [rB1, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hclass : classifiedEv ctEqEvB1 = true := rfl
  have hu : xCtEqB1.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hcell : xCtEqB1.CellLabel 0 noHandle (1 <<< 64) :=
    Or.inr ⟨fun a s o l kd pu st hc => not_created_three hclass hc.2.1, rfl⟩
  have hreads : ReadsAt xCtEqB1 0 0 none 0 := by
    refine ⟨rfl, fun u _ hb _ => ?_⟩
    exact absurd (ofList_wellFormed_any.hbForward u 0 hb) (Nat.not_lt_zero u)
  have hemits : Emits xCtEqB1 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB1) 0).view ins')) 0 0
      ((TCtl.init (M.code rB1) 0).atJoin (M.code rB1).joinAt) (.ctEq 0 0 0) ctEqEvB1
      ((((TCtl.init (M.code rB1) 0).atJoin (M.code rB1).joinAt).putRel 0
        (if 0 = 0 then 1 else 0)
        (joinLabel (joinLabel (joinLabel (1 <<< 64) (1 <<< 64))
          (joinLabel (((TCtl.init (M.code rB1) 0).atJoin (M.code rB1).joinAt).capLab 0)
            (((TCtl.init (M.code rB1) 0).atJoin (M.code rB1).joinAt).capLab 0)))
          (((TCtl.init (M.code rB1) 0).atJoin (M.code rB1).joinAt).ctlLab))).next) := by
    convert Emits.ctEq (x := xCtEqB1) (hw := h)
      (dur := fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB1) 0).view ins')) (c := 0) (i := 0)
      (t := ((TCtl.init (M.code rB1) 0).atJoin (M.code rB1).joinAt))
      0 0 0 0 0 (1 <<< 64) (1 <<< 64) none none hcell hcell hreads hreads using 2
    simp only [ctEqEvB1, hdur, TCtl.atJoin, TCtl.init]
  have hthread : Thread xCtEqB1 (M.code rB1) h 0 (TCtl.init (M.code rB1) 0)
      (idxFrom 0 [ctEqEvB1, tickEvN, touchEvN]) :=
    thread_emit_tick_touch0 rfl hinstr hemits (domainAt_three_zero hclass 0)
      hu (hdur _ _ _) rfl (htouch _ _ _) (tcell 0) (Thread.done _)
  have hout0 : (M.decl rB1).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB1S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB1_textOk rB1_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB1 c = 0 := by
    intro c
    show domainsOfText rB1 c = 0
    rw [show rB1 = printTextOf [] rB1S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB1_textOk rB1_ne]
    rfl
  have hdurable : durableOfText rB1 = none := by
    rw [show rB1 = printTextOf [] rB1S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB1_textOk rB1_ne]
    rfl
  have hrowsH : M.rowsHold rB1 h :=
    rowsHold_printNil hE rB1_textOk rB1_ne hplat hblind hholds
  have hexecs : M.execsB rB1 h xCtEqB1 :=
    execsB_of_three hmcaE hdoms hdurable hout0 hclass rfl rfl hthread
  refine ⟨rB1, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB1_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xCtEqB1, hexecs, ?_⟩
  intro hg
  have h1 : Spatial xCtEqB1 := hg
  obtain ⟨n, size, owner, label, kind, purpose, hcreated, -, -⟩ :=
    h1.2 0 0 noHandle noHandle 1 none none rfl noHandle (Or.inl rfl)
  exact not_created_three hclass hcreated

/-- The body of the temporal refuter: free the empty handle. -/
def rB2S : List Stmt := [.free (.num 0), .stop]

/-- The temporal refuter text. -/
def rB2 : String := printTextOf [] rB2S

theorem rB2_ne : ([] : List DeclLine).length + rB2S.length ≠ 0 := by
  simp only [rB2S, List.length_cons, List.length_nil]; omega

theorem rB2_textOk : ∀ s ∈ rB2S, StmtTextOk s := by
  intro s hs
  simp only [rB2S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_free
  · exact stmtTextOk_stop

theorem rB2_wellFormed : WellFormedText rB2 :=
  wellFormed_printNil rB2_textOk rB2_ne (by rfl) (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [rB2S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The free event of the temporal refuter: the empty handle at duration `1`. -/
def freeEvB2 : Ev := .free 0 noHandle 1 (1 <<< 64)

/-- The execution of the free of `rB2`. -/
def xFreeB2 : Execution := Execution.ofList [freeEvB2, tickEvN, touchEvN] (fun _ => 0) none

/-- NV:230 index `2` (`Temporal`): the free of `rB2` uses the empty handle,
    which context `0` does not hold. -/
theorem k3m1_nv230_j2 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB2 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 2 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code rB2 = elaborateText rB2 :=
    code_eq_elaborate hE (devices_printNil rB2_textOk rB2_ne)
  have hpc : (TCtl.init (M.code rB2) 0).pc = 0 := by
    show (M.code rB2).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB2_textOk rB2_ne 0 (by rfl)
  have hinstr : (M.code rB2).instr (TCtl.init (M.code rB2) 0).pc =
      some (.free 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB2_textOk rB2_ne (i := 0)
      (s := .free (.num 0)) (by simp only [rB2S, List.getElem?_cons_zero])
    simpa only [rB2, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hclass : classifiedEv freeEvB2 = true := rfl
  have hu : xFreeB2.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hcell : xFreeB2.CellLabel 0 noHandle (1 <<< 64) :=
    Or.inr ⟨fun a size owner l kind purpose st hc => by
      obtain ⟨c, dur, ly, shp, he⟩ := hc.2.1
      exact three_no_alloc hclass he, rfl⟩
  have hemits : Emits xFreeB2 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB2) 0).view ins')) 0 0
      ((TCtl.init (M.code rB2) 0).atJoin (M.code rB2).joinAt) (.free 0) freeEvB2
      (((TCtl.init (M.code rB2) 0).atJoin (M.code rB2).joinAt).next) := by
    have h0 := Emits.free (x := xFreeB2) (hw := h)
      (dur := fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB2) 0).view ins')) (c := 0) (i := 0)
      (t := ((TCtl.init (M.code rB2) 0).atJoin (M.code rB2).joinAt)) 0 (1 <<< 64) hcell
    convert h0 using 2
    simp only [freeEvB2, hdur, TCtl.atJoin, TCtl.init, TCtl.ctlLab, List.filter_nil,
      List.foldl_nil, joinLabel, Nat.or_zero, Nat.zero_or]
  have hthread : Thread xFreeB2 (M.code rB2) h 0 (TCtl.init (M.code rB2) 0)
      (idxFrom 0 [freeEvB2, tickEvN, touchEvN]) :=
    thread_emit_tick_touch0 rfl hinstr hemits (domainAt_three_zero hclass 0)
      hu (hdur _ _ _) rfl (htouch _ _ _) (tcell 0) (Thread.done _)
  have hout0 : (M.decl rB2).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB2S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB2_textOk rB2_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB2 c = 0 := by
    intro c
    show domainsOfText rB2 c = 0
    rw [show rB2 = printTextOf [] rB2S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB2_textOk rB2_ne]
    rfl
  have hdurable : durableOfText rB2 = none := by
    rw [show rB2 = printTextOf [] rB2S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB2_textOk rB2_ne]
    rfl
  have hrowsH : M.rowsHold rB2 h :=
    rowsHold_printNil hE rB2_textOk rB2_ne hplat hblind hholds
  have hexecs : M.execsB rB2 h xFreeB2 :=
    execsB_of_three hmcaE hdoms hdurable hout0 hclass rfl rfl hthread
  refine ⟨rB2, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB2_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xFreeB2, hexecs, ?_⟩
  intro hg
  have h2 : Temporal xFreeB2 := hg
  exact not_holds_three_zero ((h2.1 0 freeEvB2 0 noHandle rfl ⟨rfl, rfl⟩).1)

end Gabbro.Core.Goal.M1.RefAB3
