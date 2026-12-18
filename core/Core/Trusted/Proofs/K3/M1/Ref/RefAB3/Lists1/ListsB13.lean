module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB12

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on the budget text `r11`: three `const`
  instructions, each of duration `1`, spend `3` of a budget of `1`
  (`BudgetsMet`, index `14`). The six-event execution consists of the
  tick and touch of each silent instruction.
-/

/-- The events of the budget refuter: tick and touch three times. -/
def evsBudget11 : List Ev := [tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN]

/-- The execution of the three constants of `r11`. -/
def xBudget11 : Execution := Execution.ofList evsBudget11 (fun _ => 0) none

/-- NV:230 index `14` (`BudgetsMet`): the three unit constants of `r11`
    spend `3` in domain `0`, whose budget is `1`. -/
theorem k3m1_nv230_j14 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r11 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 14 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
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
  have hcode : M.code r11 = elaborateText r11 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r11D r11S) = []
      rw [devicesOfText_printTextOf r11_declPrintable r11_textOk r11_ne]
      rfl)
  have hpc : (TCtl.init (M.code r11) 0).pc = 1 := by
    show (M.code r11).entry 0 = 1
    rw [hcode]
    exact entry_printTextOf_default r11_declPrintable r11_textOk r11_ne 0 (by
      simp only [r11D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr0 : (M.code r11).instr (TCtl.init (M.code r11) 0).pc =
      some (.const 0 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r11_textOk r11_ne (i := 0)
      (s := .const (.num 0) 0) (by simp only [r11S, List.getElem?_cons_zero])
    simpa only [r11, elaborateStmt, elaborateOperand,
      show r11D.length + 0 = 1 from rfl] using h0
  set t1 : TCtl := ((((TCtl.init (M.code r11) 0).atJoin (M.code r11).joinAt).put 0 0
    ((TCtl.init (M.code r11) 0).atJoin (M.code r11).joinAt).ctlLab).next) with ht1def
  have hpc1 : t1.pc = 2 := by
    show (TCtl.init (M.code r11) 0).pc + 1 = 2
    rw [hpc]
  have hinstr1 : (M.code r11).instr t1.pc = some (.const 0 0) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr r11_textOk r11_ne (i := 1)
      (s := .const (.num 0) 0)
      (by simp only [r11S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r11, elaborateStmt, elaborateOperand,
      show r11D.length + 1 = 2 from rfl] using h0
  set t2 : TCtl := ((t1.atJoin (M.code r11).joinAt).put 0 0
    (t1.atJoin (M.code r11).joinAt).ctlLab).next with ht2def
  have hpc2 : t2.pc = 3 := by
    show t1.pc + 1 = 3
    rw [hpc1]
  have hinstr2 : (M.code r11).instr t2.pc = some (.const 0 0) := by
    rw [hpc2, hcode]
    have h0 := elaborateText_printTextOf_instr r11_textOk r11_ne (i := 2)
      (s := .const (.num 0) 0)
      (by simp only [r11S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r11, elaborateStmt, elaborateOperand,
      show r11D.length + 2 = 3 from rfl] using h0
  have hclassAll : ∀ e ∈ evsBudget11, classifiedEv e = true := by
    intro e he
    simp only [evsBudget11, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hctxOf : ∀ e ∈ evsBudget11, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsBudget11, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsBudget11[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, xBudget11.DomainAt 0 i 0 :=
    fun i => domainAt_zero_ofList (fun j c d hi => mem_no_switch hclassAll hi)
      (fun j c₀ c d hi => mem_no_spawn hclassAll hi) i
  have hu0 : xBudget11.uarchAt 0 (h.timingCell 0) = 0 := rfl
  have hu2 : xBudget11.uarchAt 2 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu4 : xBudget11.uarchAt 4 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hthread : Thread xBudget11 (M.code r11) h 0 (TCtl.init (M.code r11) 0)
      (idxFrom 0 evsBudget11) :=
    thread_silent_tick_touch0 rfl hinstr0 (Silent.const 0 0) (hdom 0) hu0 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0)
      (thread_silent_tick_touch0 rfl hinstr1 (Silent.const 0 0) (hdom 2) hu2 (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0)
        (thread_silent_tick_touch0 rfl hinstr2 (Silent.const 0 0) (hdom 4) hu4 (hdur _ _ _) rfl
          (htouch _ _ _) (tcell 0) (Thread.done _)))
  have hout0 : (M.decl r11).outside 0 = false := by
    show (Decl.ofText (printTextOf r11D r11S)).outside 0 = false
    rw [decl_outside_printTextOf r11_declPrintable r11_textOk r11_ne]
    rfl
  have hdoms : ∀ c, M.initDom r11 c = 0 := by
    intro c
    show domainsOfText r11 c = 0
    rw [show r11 = printTextOf r11D r11S from rfl,
      domainsOfText_printTextOf r11_declPrintable r11_textOk r11_ne]
    rfl
  have hdurable : durableOfText r11 = none := by
    rw [show r11 = printTextOf r11D r11S from rfl,
      durableOfText_printTextOf r11_declPrintable r11_textOk r11_ne]
    rfl
  have hexecs : M.execsB r11 h xBudget11 :=
    execsB_of_classified_ctx0_out0 hmcaE hdoms hdurable hout0 hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified (fun hi => mem_no_alloc hclassAll hi)
        (fun hi => mem_no_access hclassAll hi) (fun hi => mem_no_crash hclassAll hi)
        (fun hi => mem_no_lockWait hclassAll hi) (fun hi => mem_no_join hclassAll hi)
        (fun hi => mem_no_lockAcquire hclassAll hi))
      (fun i l v hi => mem_no_fault hclassAll hi)
      (fun i hi => mem_no_crash hclassAll hi)
      (fun i cell w hi => mem_no_noise hclassAll hi)
      (fun i l hi => mem_no_writeBack hclassAll hi)
      (fun i l hi => mem_no_drainDev hclassAll hi)
      (fun i hh e hi => mem_no_devWrite hclassAll hi)
      (fun i c c' hs hi => mem_no_preempt hclassAll hi)
      (fun i c m hi => (mem_no_recv hclassAll hi).elim)
      (fun i hh e a d hi _ => (mem_no_access hclassAll hi).elim)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (mem_no_alloc hclassAll hi).elim)
  refine ⟨r11, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r11_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xBudget11, hexecs, ?_⟩
  intro hg
  have h14 : BudgetsMet xBudget11 (M.decl r11).budget := hg
  have hbudget : (M.decl r11).budget 0 = some 1 := by
    show (Decl.ofText (printTextOf r11D r11S)).budget 0 = some 1
    rw [decl_budget_printTextOf r11_declPrintable r11_textOk r11_ne]
    rfl
  have hnodup : ([0, 2, 4] : List Nat).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      omega
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      omega
  have hle := h14 0 1 hbudget [0, 2, 4] hnodup
    (fun i j k _ _ _ _ hi => mem_no_crash hclassAll hi)
    (by
      intro i hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨tickEvN, rfl, hdom 0⟩
      · exact ⟨tickEvN, rfl, hdom 2⟩
      · exact ⟨tickEvN, rfl, hdom 4⟩)
  have hsum : ([0, 2, 4].filterMap fun i => (xBudget11.event i).map Ev.archDuration).sum = 3 :=
    rfl
  omega

end Gabbro.Core.Goal.M1.RefAB3
