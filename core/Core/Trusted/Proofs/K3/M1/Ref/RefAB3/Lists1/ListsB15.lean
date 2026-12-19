module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB14

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on a new two-instruction text: a comparison
  into register `1`, then a marked release send of register `1`
  (`ReleasesDeclared`, index `25`), which no release line declares. The
  six-event execution goes through the classified bridge.
-/

/-- The body of the releases refuter: compare into register `1`, then
    send register `1` as a release on channel `0`. -/
def rB6S : List Stmt := [.ctEq (.num 1) (.num 0) (.num 0),
  .send (.num 0) (.num 1) 0 0 true none, .stop]

/-- The releases refuter text. -/
def rB6 : String := printTextOf [] rB6S

theorem rB6_ne : ([] : List DeclLine).length + rB6S.length ≠ 0 := by
  simp only [rB6S, List.length_cons, List.length_nil]; omega

theorem rB6_textOk : ∀ s ∈ rB6S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_ctEq
  · have h3 := List.mem_cons.mp h
    rcases h3 with rfl | h3
    · exact stmtTextOk_send_none
    · have hStop := List.mem_singleton.mp h3
      subst hStop
      exact stmtTextOk_stop

theorem rB6_wellFormed : WellFormedText rB6 :=
  wellFormed_printNil rB6_textOk rB6_ne (by rfl) (fun t ht => by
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

/-- The comparison event of the releases refuter. -/
def ctEqEvB6 : Ev := .ctEq 0 noHandle noHandle 1 none none

/-- The send event of the releases refuter: question `0`, payload `1`,
    channel `0`, marked as a release. -/
def sendEvB6 : Ev := .send 0 ⟨0, 0, 1⟩ 0 true none

/-- The events of the releases refuter: comparison and send, each with
    tick and touch. -/
def evsSendB6 : List Ev := [ctEqEvB6, tickEvN, touchEvN, sendEvB6, tickEvN, touchEvN]

/-- The execution of `rB6`. -/
def xSendB6 : Execution := Execution.ofList evsSendB6 (fun _ => 0) none

/-- NV:230 index `25` (`ReleasesDeclared`): the release send of `rB6` is
    marked, but no release line declares channel `0` for context `0`. -/
theorem k3m1_nv230_j25 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB6 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 25 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code rB6 = elaborateText rB6 :=
    code_eq_elaborate hE (devices_printNil rB6_textOk rB6_ne)
  have hpc : (TCtl.init (M.code rB6) 0).pc = 0 := by
    show (M.code rB6).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB6_textOk rB6_ne 0 (by rfl)
  have hinstr0 : (M.code rB6).instr (TCtl.init (M.code rB6) 0).pc =
      some (.ctEq 1 0 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB6_textOk rB6_ne (i := 0)
      (s := .ctEq (.num 1) (.num 0) (.num 0))
      (by simp only [rB6S, List.getElem?_cons_zero])
    simpa only [rB6, elaborateStmt, elaborateOperand, List.length_nil] using h0
  set t1 : TCtl := ((((TCtl.init (M.code rB6) 0).atJoin (M.code rB6).joinAt).putRel 1
    (if 0 = 0 then 1 else 0)
    (joinLabel (joinLabel (joinLabel (1 <<< 64) (1 <<< 64))
      (joinLabel (((TCtl.init (M.code rB6) 0).atJoin (M.code rB6).joinAt).capLab 0)
        (((TCtl.init (M.code rB6) 0).atJoin (M.code rB6).joinAt).capLab 0)))
      (((TCtl.init (M.code rB6) 0).atJoin (M.code rB6).joinAt).ctlLab))).next) with ht1def
  have hpc1 : t1.pc = 1 := by
    show (TCtl.init (M.code rB6) 0).pc + 1 = 1
    rw [hpc]
  have hinstr1 : (M.code rB6).instr t1.pc =
      some (.send 0 1 0 0 true none) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr rB6_textOk rB6_ne (i := 1)
      (s := .send (.num 0) (.num 1) 0 0 true none)
      (by simp only [rB6S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB6, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none]
      using h0
  have hclassAll : ∀ e ∈ evsSendB6, classifiedEv e = true := by
    intro e he
    simp only [evsSendB6, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hctxOf : ∀ e ∈ evsSendB6, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsSendB6, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsSendB6[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, xSendB6.DomainAt 0 i 0 :=
    fun i => domainAt_zero_ofList (fun j c d hi => mem_no_switch hclassAll hi)
      (fun j c₀ c d hi => mem_no_spawn hclassAll hi) i
  have hu1 : xSendB6.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu4 : xSendB6.uarchAt 4 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hcell : xSendB6.CellLabel 0 noHandle (1 <<< 64) :=
    Or.inr ⟨fun a s o l kd pu st hc => by
      obtain ⟨c, du, ly, _, ha⟩ := hc.2.1
      exact mem_no_alloc hclassAll ha, rfl⟩
  have hreads : ReadsAt xSendB6 0 0 none 0 := by
    refine ⟨rfl, fun u _ hb _ => ?_⟩
    exact absurd (ofList_wellFormed_any.hbForward u 0 hb) (Nat.not_lt_zero u)
  have hemits0 : Emits xSendB6 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB6) 0).view ins')) 0 0
      ((TCtl.init (M.code rB6) 0).atJoin (M.code rB6).joinAt) (.ctEq 1 0 0) ctEqEvB6
      t1 := by
    convert Emits.ctEq (x := xSendB6) (hw := h)
      (dur := fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB6) 0).view ins')) (c := 0) (i := 0)
      (t := ((TCtl.init (M.code rB6) 0).atJoin (M.code rB6).joinAt))
      1 0 0 0 0 (1 <<< 64) (1 <<< 64) none none hcell hcell hreads hreads using 2
    simp only [ctEqEvB6, hdur, TCtl.atJoin, TCtl.init]
  have hemits1 : Emits xSendB6 h (fun ins' => h.dur ins' 0 (t1.view ins')) 0 3
      (t1.atJoin (M.code rB6).joinAt) (.send 0 1 0 0 true none) sendEvB6
      ((t1.atJoin (M.code rB6).joinAt).next) := by
    convert Emits.send (x := xSendB6) (hw := h)
      (dur := fun ins' => h.dur ins' 0 (t1.view ins')) (c := 0) (i := 3)
      (t := (t1.atJoin (M.code rB6).joinAt))
      0 1 0 0 true none none rfl using 2
    rw [ht1def]
    simp only [sendEvB6, joinLabel, TCtl.next, TCtl.atJoin, TCtl.putRel, TCtl.put, TCtl.init,
      ↓reduceIte,
      TCtl.ctlLab, List.filter_nil, List.foldl_nil, Nat.zero_or, Nat.or_zero, Nat.or_self, Bool.true_and,
      Bool.and_true, show (1 : Nat) % 2 ^ 64 = 1 from rfl, show ¬ (0 : Nat) = 1 by omega]
  have hthread : Thread xSendB6 (M.code rB6) h 0 (TCtl.init (M.code rB6) 0)
      (idxFrom 0 evsSendB6) :=
    thread_emit_tick_touch0 rfl hinstr0 hemits0 (hdom 0) hu1 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0)
      (thread_emit_tick_touch0 rfl hinstr1 hemits1 (hdom 3) hu4 (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0) (Thread.done _))
  have hout0 : (M.decl rB6).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB6S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB6_textOk rB6_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB6 c = 0 := by
    intro c
    show domainsOfText rB6 c = 0
    rw [show rB6 = printTextOf [] rB6S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB6_textOk rB6_ne]
    rfl
  have hdurable : durableOfText rB6 = none := by
    rw [show rB6 = printTextOf [] rB6S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB6_textOk rB6_ne]
    rfl
  have hrowsH : M.rowsHold rB6 h :=
    rowsHold_printNil hE rB6_textOk rB6_ne hplat hblind hholds
  have hexecs : M.execsB rB6 h xSendB6 :=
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
  refine ⟨rB6, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB6_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xSendB6, hexecs, ?_⟩
  intro hg
  have h25 : Execution.ReleasesDeclared xSendB6 (M.decl rB6).release := hg
  have h0 : (M.decl rB6).release 0 0 = true := h25 3 0 ⟨0, 0, 1⟩ 0 none rfl
  have hrel0 : (M.decl rB6).release 0 0 = false := by
    show (Decl.ofText (printTextOf [] rB6S)).release 0 0 = false
    rw [decl_release_printTextOf (fun d hd => absurd hd List.not_mem_nil)
      rB6_textOk rB6_ne]
    rfl
  rw [hrel0] at h0
  cases h0

end Gabbro.Core.Goal.M1.RefAB3
