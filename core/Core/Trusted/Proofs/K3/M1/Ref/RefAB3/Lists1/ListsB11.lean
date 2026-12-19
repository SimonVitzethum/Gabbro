module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB10

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuters (NV:230) on new one-instruction texts: a `grant` of the
  empty handle to context `0` (`Confined`, index `7`) and an `erase` of the
  empty handle (`Typed`, index `26`), each by its single emitting
  instruction with tick and touch through the generic bridge; then the
  classified-event absence lemmas over an arbitrary event list, for the
  multi-instruction executions that follow.
-/

/-- The body of the confinement refuter: grant the empty handle to `0`. -/
def rB3S : List Stmt := [.grant (.num 0) (.num 0) none, .stop]

/-- The confinement refuter text. -/
def rB3 : String := printTextOf [] rB3S

theorem rB3_ne : ([] : List DeclLine).length + rB3S.length ≠ 0 := by
  simp only [rB3S, List.length_cons, List.length_nil]; omega

theorem rB3_textOk : ∀ s ∈ rB3S, StmtTextOk s := by
  intro s hs
  simp only [rB3S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_grant_none
  · exact stmtTextOk_stop

theorem rB3_wellFormed : WellFormedText rB3 :=
  wellFormed_printNil rB3_textOk rB3_ne (by rfl) (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [rB3S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The grant event of the confinement refuter: the empty handle to `0`. -/
def grantEvB3 : Ev := .grant 0 0 noHandle none (1 <<< 64)

/-- The execution of the grant of `rB3`. -/
def xGrantB3 : Execution :=
  Execution.ofList [grantEvB3, tickEvN, touchEvN] (fun _ => 0) none

/-- NV:230 index `7` (`Confined`): the grant of `rB3` passes the empty
    handle, which context `0` does not hold. -/
theorem k3m1_nv230_j7 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB3 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 7 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code rB3 = elaborateText rB3 :=
    code_eq_elaborate hE (devices_printNil rB3_textOk rB3_ne)
  have hpc : (TCtl.init (M.code rB3) 0).pc = 0 := by
    show (M.code rB3).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB3_textOk rB3_ne 0 (by rfl)
  have hinstr : (M.code rB3).instr (TCtl.init (M.code rB3) 0).pc =
      some (.grant 0 0 none) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB3_textOk rB3_ne (i := 0)
      (s := .grant (.num 0) (.num 0) none)
      (by simp only [rB3S, List.getElem?_cons_zero])
    simpa only [rB3, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none]
      using h0
  have hclass : classifiedEv grantEvB3 = true := rfl
  have hu : xGrantB3.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hemits : Emits xGrantB3 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB3) 0).view ins')) 0 0
      ((TCtl.init (M.code rB3) 0).atJoin (M.code rB3).joinAt) (.grant 0 0 none) grantEvB3
      (((TCtl.init (M.code rB3) 0).atJoin (M.code rB3).joinAt).next) := by
    have h0 := Emits.grant (x := xGrantB3) (hw := h)
      (dur := fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB3) 0).view ins')) (c := 0) (i := 0)
      (t := ((TCtl.init (M.code rB3) 0).atJoin (M.code rB3).joinAt)) 0 0 none none rfl
    convert h0 using 2
    simp only [grantEvB3, TCtl.atJoin, TCtl.init, TCtl.ctlLab, Execution.createdLabelAt,
      Execution.cellsAt, joinLabel, Nat.or_zero, List.filter_nil, List.foldl_nil]
  have hthread : Thread xGrantB3 (M.code rB3) h 0 (TCtl.init (M.code rB3) 0)
      (idxFrom 0 [grantEvB3, tickEvN, touchEvN]) :=
    thread_emit_tick_touch0 rfl hinstr hemits (domainAt_three_zero hclass 0)
      hu (hdur _ _ _) rfl (htouch _ _ _) (tcell 0) (Thread.done _)
  have hout0 : (M.decl rB3).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB3S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB3_textOk rB3_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB3 c = 0 := by
    intro c
    show domainsOfText rB3 c = 0
    rw [show rB3 = printTextOf [] rB3S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB3_textOk rB3_ne]
    rfl
  have hdurable : durableOfText rB3 = none := by
    rw [show rB3 = printTextOf [] rB3S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB3_textOk rB3_ne]
    rfl
  have hrowsH : M.rowsHold rB3 h :=
    rowsHold_printNil hE rB3_textOk rB3_ne hplat hblind hholds
  have hexecs : M.execsB rB3 h xGrantB3 :=
    execsB_of_three hmcaE hdoms hdurable hout0 hclass rfl rfl hthread
  refine ⟨rB3, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB3_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xGrantB3, hexecs, ?_⟩
  intro hg
  have h7 : Confined xGrantB3 := hg
  exact not_holds_three_zero ((h7 0 0 0 noHandle none (1 <<< 64) rfl).1)

/-- The body of the typed refuter: erase the empty handle. -/
def rB4S : List Stmt := [.erase (.num 0), .stop]

/-- The typed refuter text. -/
def rB4 : String := printTextOf [] rB4S

theorem rB4_ne : ([] : List DeclLine).length + rB4S.length ≠ 0 := by
  simp only [rB4S, List.length_cons, List.length_nil]; omega

theorem rB4_textOk : ∀ s ∈ rB4S, StmtTextOk s := by
  intro s hs
  simp only [rB4S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_erase
  · exact stmtTextOk_stop

theorem rB4_wellFormed : WellFormedText rB4 :=
  wellFormed_printNil rB4_textOk rB4_ne (by rfl) (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [rB4S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The erase event of the typed refuter: the empty handle. -/
def eraseEvB4 : Ev := .erase 0 noHandle

/-- The execution of the erase of `rB4`. -/
def xEraseB4 : Execution :=
  Execution.ofList [eraseEvB4, tickEvN, touchEvN] (fun _ => 0) none

/-- NV:230 index `26` (`Typed`): the erase of `rB4` goes through the empty
    handle, which lacks the write right. -/
theorem k3m1_nv230_j26 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB4 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 26 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code rB4 = elaborateText rB4 :=
    code_eq_elaborate hE (devices_printNil rB4_textOk rB4_ne)
  have hpc : (TCtl.init (M.code rB4) 0).pc = 0 := by
    show (M.code rB4).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB4_textOk rB4_ne 0 (by rfl)
  have hinstr : (M.code rB4).instr (TCtl.init (M.code rB4) 0).pc =
      some (.erase 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB4_textOk rB4_ne (i := 0)
      (s := .erase (.num 0)) (by simp only [rB4S, List.getElem?_cons_zero])
    simpa only [rB4, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hclass : classifiedEv eraseEvB4 = true := rfl
  have hu : xEraseB4.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hemits : Emits xEraseB4 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB4) 0).view ins')) 0 0
      ((TCtl.init (M.code rB4) 0).atJoin (M.code rB4).joinAt) (.erase 0) eraseEvB4
      (((TCtl.init (M.code rB4) 0).atJoin (M.code rB4).joinAt).next) :=
    Emits.erase 0
  have hthread : Thread xEraseB4 (M.code rB4) h 0 (TCtl.init (M.code rB4) 0)
      (idxFrom 0 [eraseEvB4, tickEvN, touchEvN]) :=
    thread_emit_tick_touch0 rfl hinstr hemits (domainAt_three_zero hclass 0)
      hu (hdur _ _ _) rfl (htouch _ _ _) (tcell 0) (Thread.done _)
  have hout0 : (M.decl rB4).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB4S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB4_textOk rB4_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB4 c = 0 := by
    intro c
    show domainsOfText rB4 c = 0
    rw [show rB4 = printTextOf [] rB4S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB4_textOk rB4_ne]
    rfl
  have hdurable : durableOfText rB4 = none := by
    rw [show rB4 = printTextOf [] rB4S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB4_textOk rB4_ne]
    rfl
  have hrowsH : M.rowsHold rB4 h :=
    rowsHold_printNil hE rB4_textOk rB4_ne hplat hblind hholds
  have hexecs : M.execsB rB4 h xEraseB4 :=
    execsB_of_three hmcaE hdoms hdurable hout0 hclass rfl rfl hthread
  refine ⟨rB4, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB4_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xEraseB4, hexecs, ?_⟩
  intro hg
  have h26 : Typed xEraseB4 := hg
  exact Bool.false_ne_true (h26.2.2.1 0 0 noHandle rfl)

/-- No allocation stands in an event list all of whose events are classified. -/
theorem mem_no_alloc {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i c b s g o l p du : Nat} {k : CellKind} {ly : Nat → Option (Nat × Nat)}
    (hi : evs[i]? = some (.alloc c b s g o l k p du ly shp)) : False := by
  have hm : (.alloc c b s g o l k p du ly shp) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No access stands in an event list all of whose events are classified. -/
theorem mem_no_access {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evs[i]? = some (.access hh e a d)) : False := by
  have hm : (.access hh e a d) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No fault stands in an event list all of whose events are classified. -/
theorem mem_no_fault {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i l v : Nat} (hi : evs[i]? = some (.fault l v)) : False := by
  have hm : (.fault l v) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No crash stands in an event list all of whose events are classified. -/
theorem mem_no_crash {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i : Nat} (hi : evs[i]? = some .crash) : False := by
  have hm : Ev.crash ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No noise stands in an event list all of whose events are classified. -/
theorem mem_no_noise {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i cell w : Nat} (hi : evs[i]? = some (.noise cell w)) : False := by
  have hm : (.noise cell w) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No write-back stands in an event list all of whose events are classified. -/
theorem mem_no_writeBack {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i l : Nat} (hi : evs[i]? = some (.writeBack l)) : False := by
  have hm : (.writeBack l) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

theorem mem_no_drainDev {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i l : Nat} (hi : evs[i]? = some (.drainDev l)) : False := by
  have hm : (.drainDev l) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

theorem mem_no_devWrite {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i : Nat} {hh : Handle} {e : Event} (hi : evs[i]? = some (.devWrite hh e)) : False := by
  have hm : (.devWrite hh e) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No forced exit stands in an event list all of whose events are classified. -/
theorem mem_no_preempt {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i c c' : Nat} {hs : List Handle}
    (hi : evs[i]? = some (.preempt c c' hs)) : False := by
  have hm : (.preempt c c' hs) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No lock wait stands in an event list all of whose events are classified. -/
theorem mem_no_lockWait {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i c l : Nat} (hi : evs[i]? = some (.lockWait c l)) : False := by
  have hm : (.lockWait c l) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No join stands in an event list all of whose events are classified. -/
theorem mem_no_join {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i c c' : Nat} (hi : evs[i]? = some (.join c c')) : False := by
  have hm : (.join c c') ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No lock acquisition stands in an event list all of whose events are classified. -/
theorem mem_no_lockAcquire {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i c l r : Nat} (hi : evs[i]? = some (.lockAcquire c l r)) : False := by
  have hm : (.lockAcquire c l r) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No reception stands in an event list all of whose events are classified. -/
theorem mem_no_recv {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i c : Nat} {m : Message} (hi : evs[i]? = some (.recv c m)) : False := by
  have hm : (.recv c m) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No domain switch stands in an event list all of whose events are classified. -/
theorem mem_no_switch {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i c d : Nat} (hi : evs[i]? = some (.switchDomain c d)) : False := by
  have hm : (.switchDomain c d) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

/-- No spawn stands in an event list all of whose events are classified. -/
theorem mem_no_spawn {evs : List Ev}
    (hclass : ∀ e ∈ evs, classifiedEv e = true)
    {i c₀ c d : Nat} (hi : evs[i]? = some (.spawn c₀ c d)) : False := by
  have hm : (.spawn c₀ c d) ∈ evs := List.mem_of_getElem? hi
  have hc := hclass _ hm
  simp only [classifiedEv, Bool.false_eq_true] at hc

end Gabbro.Core.Goal.M1.RefAB3
