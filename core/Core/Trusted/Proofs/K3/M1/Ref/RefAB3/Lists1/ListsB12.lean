module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB11

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on a new two-instruction text: a constant `1`
  then a grant of the empty handle to the context in register `0`
  (`OutsideCleared`, index `22`): the granted context `1` is neither `0`
  nor spawned. The five-event execution goes through the classified
  bridge with only context `0` outside-free.
-/

/-- The body of the outside-cleared refuter: one into register `0`, then
    grant the empty handle to the context in register `0`. -/
def rB5S : List Stmt := [.const (.num 0) 1, .grant (.num 0) (.num 0) none, .stop]

/-- The outside-cleared refuter text. -/
def rB5 : String := printTextOf [] rB5S

theorem rB5_ne : ([] : List DeclLine).length + rB5S.length ≠ 0 := by
  simp only [rB5S, List.length_cons, List.length_nil]; omega

theorem rB5_textOk : ∀ s ∈ rB5S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with rfl | h3
    · exact stmtTextOk_grant_none
    · have hStop := List.mem_singleton.mp h3
      subst hStop
      exact stmtTextOk_stop

theorem rB5_wellFormed : WellFormedText rB5 :=
  wellFormed_printNil rB5_textOk rB5_ne (by rfl) (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_cons.mp h
      rcases h3 with rfl | h3
      · rcases hst with h | ⟨r, h⟩ <;> cases h
      · have hStop := List.mem_singleton.mp h3
        subst hStop
        rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The grant event of the outside-cleared refuter: the empty handle to
    context `1`. -/
def grantEvB5 : Ev := .grant 0 1 noHandle none (1 <<< 64)

/-- The events of the outside-cleared refuter: the constant's tick and
    touch, the grant, its tick and touch. -/
def evsGrantB5 : List Ev := [tickEvN, touchEvN, grantEvB5, tickEvN, touchEvN]

/-- The execution of the grant of `rB5`. -/
def xGrantB5 : Execution := Execution.ofList evsGrantB5 (fun _ => 0) none

/-- NV:230 index `22` (`OutsideCleared`): the grant of `rB5` goes to
    context `1`, which is not `0` and was never spawned. -/
theorem k3m1_nv230_j22 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB5 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 22 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code rB5 = elaborateText rB5 :=
    code_eq_elaborate hE (devices_printNil rB5_textOk rB5_ne)
  have hpc : (TCtl.init (M.code rB5) 0).pc = 0 := by
    show (M.code rB5).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB5_textOk rB5_ne 0 (by rfl)
  have hinstr0 : (M.code rB5).instr (TCtl.init (M.code rB5) 0).pc =
      some (.const 0 1) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB5_textOk rB5_ne (i := 0)
      (s := .const (.num 0) 1) (by simp only [rB5S, List.getElem?_cons_zero])
    simpa only [rB5, elaborateStmt, elaborateOperand, List.length_nil] using h0
  set t1 : TCtl := ((((TCtl.init (M.code rB5) 0).atJoin (M.code rB5).joinAt).put 0 1
    ((TCtl.init (M.code rB5) 0).atJoin (M.code rB5).joinAt).ctlLab).next) with ht1def
  have hpc1 : t1.pc = 1 := by
    show (TCtl.init (M.code rB5) 0).pc + 1 = 1
    rw [hpc]
  have hinstr1 : (M.code rB5).instr t1.pc =
      some (.grant 0 0 none) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr rB5_textOk rB5_ne (i := 1)
      (s := .grant (.num 0) (.num 0) none)
      (by simp only [rB5S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB5, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none]
      using h0
  have hclassAll : ∀ e ∈ evsGrantB5, classifiedEv e = true := by
    intro e he
    simp only [evsGrantB5, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hctxOf : ∀ e ∈ evsGrantB5, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsGrantB5, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsGrantB5[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom0 : xGrantB5.DomainAt 0 0 0 :=
    domainAt_zero_ofList (fun i c d hi => mem_no_switch hclassAll hi)
      (fun i c₀ c d hi => mem_no_spawn hclassAll hi) 0
  have hdom2 : xGrantB5.DomainAt 0 2 0 :=
    domainAt_zero_ofList (fun i c d hi => mem_no_switch hclassAll hi)
      (fun i c₀ c d hi => mem_no_spawn hclassAll hi) 2
  have hu0 : xGrantB5.uarchAt 0 (h.timingCell 0) = 0 := rfl
  have hu1 : xGrantB5.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu3 : xGrantB5.uarchAt 3 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu4 : xGrantB5.uarchAt 4 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hemits1 : Emits xGrantB5 h (fun ins' => h.dur ins' 0 (t1.view ins')) 0 2
      (t1.atJoin (M.code rB5).joinAt) (.grant 0 0 none) grantEvB5
      ((t1.atJoin (M.code rB5).joinAt).next) := by
    have h0 := Emits.grant (x := xGrantB5) (hw := h)
      (dur := fun ins' => h.dur ins' 0 (t1.view ins')) (c := 0) (i := 2)
      (t := (t1.atJoin (M.code rB5).joinAt)) 0 0 none none rfl
    convert h0 using 2
    simp only [grantEvB5, ht1def, TCtl.atJoin, TCtl.put, TCtl.next, TCtl.init, TCtl.ctlLab,
      Execution.createdLabelAt, Execution.cellsAt, Execution.cellsStep, xGrantB5, evsGrantB5,
      tickEvN, touchEvN, Execution.ofList, joinLabel, Nat.or_zero, List.filter_nil,
      List.foldl_nil]
    rfl
  have hthread1 : Thread xGrantB5 (M.code rB5) h 0 t1
      (idxFrom 2 [grantEvB5, tickEvN, touchEvN]) :=
    thread_emit_tick_touch0 rfl hinstr1 hemits1 hdom2 hu3 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0) (Thread.done _)
  have hthread : Thread xGrantB5 (M.code rB5) h 0 (TCtl.init (M.code rB5) 0)
      (idxFrom 0 evsGrantB5) :=
    thread_silent_tick_touch0 rfl hinstr0 (Silent.const 0 1) hdom0 hu0 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0) hthread1
  have hout0 : (M.decl rB5).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB5S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB5_textOk rB5_ne]
    rfl
  have houtall : ∀ c, (M.decl rB5).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] rB5S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB5_textOk rB5_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB5 c = 0 := by
    intro c
    show domainsOfText rB5 c = 0
    rw [show rB5 = printTextOf [] rB5S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB5_textOk rB5_ne]
    rfl
  have hdurable : durableOfText rB5 = none := by
    rw [show rB5 = printTextOf [] rB5S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB5_textOk rB5_ne]
    rfl
  have hrowsH : M.rowsHold rB5 h :=
    rowsHold_printNil hE rB5_textOk rB5_ne hplat hblind hholds
  have hexecs : M.execsB rB5 h xGrantB5 :=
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
  refine ⟨rB5, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB5_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xGrantB5, hexecs, ?_⟩
  intro hg
  have h22 : OutsideCleared xGrantB5 h (M.decl rB5).outside (M.decl rB5).clearance := hg
  have hgrant := (h22.2.1 2 0 1 noHandle none (1 <<< 64) rfl (houtall 0) (houtall 1)).1
  rcases hgrant with h10 | ⟨s, c₀, dm, hs, -⟩
  · cases h10
  · exact mem_no_spawn hclassAll hs

end Gabbro.Core.Goal.M1.RefAB3
