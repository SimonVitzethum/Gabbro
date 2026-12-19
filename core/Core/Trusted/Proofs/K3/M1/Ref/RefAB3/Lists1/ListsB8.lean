module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB7

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuters (NV:230) on the one-instruction texts `r12` (a `require`
  never marked, index `15`) and `r15` (an `assert` of the zero register,
  index `21`), each by its single emitting instruction with tick and touch
  through the classified bridge.
-/

/-- The require event of the requirement refuter. -/
def requireEv12 : Ev := .require 0 7

/-- The events of the require refuter, with tick and touch. -/
def evsRequire12 : List Ev := [requireEv12, tickEvN, touchEvN]

/-- The execution of the require of `r12`. -/
def xRequire12 : Execution := Execution.ofList evsRequire12 (fun _ => 0) none

/-- Every event of the require list is one of its three events. -/
theorem evsRequire12_cases {i : Nat} {e : Ev} (h : evsRequire12[i]? = some e) :
    e = requireEv12 ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evsRequire12 := List.mem_of_getElem? h
  simp only [evsRequire12, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- No allocation stands in the require list. -/
theorem evsRequire12_no_alloc {i : Nat} {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evsRequire12[i]? = some (.alloc c b s g o l k p du ly shp)) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No access stands in the require list. -/
theorem evsRequire12_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hi : evsRequire12[i]? = some (.access hh e a d)) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No fault stands in the require list. -/
theorem evsRequire12_no_fault {i l v : Nat} (hi : evsRequire12[i]? = some (.fault l v)) :
    False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No crash stands in the require list. -/
theorem evsRequire12_no_crash {i : Nat} (hi : evsRequire12[i]? = some .crash) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No write-back stands in the require list. -/
theorem evsRequire12_no_writeBack {i l : Nat}
    (hi : evsRequire12[i]? = some (.writeBack l)) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsRequire12_no_drainDev {i l : Nat}
    (hi : evsRequire12[i]? = some (.drainDev l)) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsRequire12_no_devWrite {i : Nat} {hh : Handle} {e : Event}
    (hi : evsRequire12[i]? = some (.devWrite hh e)) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No noise stands in the require list. -/
theorem evsRequire12_no_noise {i cell w : Nat}
    (hi : evsRequire12[i]? = some (.noise cell w)) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in the require list. -/
theorem evsRequire12_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsRequire12[i]? = some (.preempt c c' hs shp)) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in the require list. -/
theorem evsRequire12_no_lockWait {i c l : Nat}
    (hi : evsRequire12[i]? = some (.lockWait c l)) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No join stands in the require list. -/
theorem evsRequire12_no_join {i c c' : Nat} (hi : evsRequire12[i]? = some (.join c c')) :
    False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock acquire stands in the require list. -/
theorem evsRequire12_no_lockAcquire {i c l r : Nat}
    (hi : evsRequire12[i]? = some (.lockAcquire c l r)) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No receive stands in the require list. -/
theorem evsRequire12_no_recv {i c : Nat} {m : Message}
    (hi : evsRequire12[i]? = some (.recv c m)) : False := by
  have hc := evsRequire12_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- NV:230 index `15` (`Required`): the require of `r12` was never marked. -/
theorem k3m1_nv230_j15 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r12 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 15 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code r12 = elaborateText r12 :=
    code_eq_elaborate hE (devices_printNil r12_textOk r12_ne)
  have hpc : (TCtl.init (M.code r12) 0).pc = 0 := by
    show (M.code r12).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r12_textOk r12_ne 0 (by rfl)
  have hinstr : (M.code r12).instr (TCtl.init (M.code r12) 0).pc = some (.require 7) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r12_textOk r12_ne (i := 0)
      (s := .require 7) (by simp only [r12S, List.getElem?_cons_zero])
    simpa only [r12, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hctxOf : ∀ e ∈ evsRequire12, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsRequire12, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsRequire12[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hsw : ∀ (i c d : Nat) shp, evsRequire12[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := evsRequire12_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hsp : ∀ (i c₀ c d : Nat), evsRequire12[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := evsRequire12_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [requireEv12, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hdom : xRequire12.DomainAt 0 0 0 := domainAt_zero_ofList hsw hsp 0
  have hu : xRequire12.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hemits : Emits xRequire12 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code r12) 0).view ins')) 0 0
      ((TCtl.init (M.code r12) 0).atJoin (M.code r12).joinAt) (.require 7) requireEv12
      (((TCtl.init (M.code r12) 0).atJoin (M.code r12).joinAt).next) :=
    Emits.require 7
  have hthread : Thread xRequire12 (M.code r12) h 0 (TCtl.init (M.code r12) 0)
      (idxFrom 0 evsRequire12) :=
    thread_emit_tick_touch0 rfl hinstr hemits hdom hu (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0) (Thread.done _)
  have houtall : ∀ c, (M.decl r12).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] r12S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) r12_textOk r12_ne]
    rfl
  have hdoms : ∀ c, M.initDom r12 c = 0 := by
    intro c
    show domainsOfText r12 c = 0
    rw [show r12 = printTextOf [] r12S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r12_textOk r12_ne]
    rfl
  have hdurable : durableOfText r12 = none := by
    rw [show r12 = printTextOf [] r12S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r12_textOk r12_ne]
    rfl
  have hrowsH : M.rowsHold r12 h :=
    rowsHold_printNil hE r12_textOk r12_ne hplat hblind hholds
  have hexecs : M.execsB r12 h xRequire12 :=
    execsB_of_classified_ctx0 hmcaE hdoms hdurable houtall hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified (fun hi => evsRequire12_no_alloc hi)
        (fun hi => evsRequire12_no_access hi) (fun hi => evsRequire12_no_crash hi)
        (fun hi => evsRequire12_no_lockWait hi) (fun hi => evsRequire12_no_join hi)
        (fun hi => evsRequire12_no_lockAcquire hi))
      (fun i l v hi => evsRequire12_no_fault hi)
      (fun i hi => evsRequire12_no_crash hi)
      (fun i cell w hi => evsRequire12_no_noise hi)
      (fun i l hi => evsRequire12_no_writeBack hi)
      (fun i l hi => evsRequire12_no_drainDev hi)
      (fun i hh e hi => evsRequire12_no_devWrite hi)
      (fun i c c' hs hi => evsRequire12_no_preempt hi)
      (fun i c m hi => (evsRequire12_no_recv hi).elim)
      (fun i hh e a d hi _ => (evsRequire12_no_access hi).elim)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (evsRequire12_no_alloc hi).elim)
  refine ⟨r12, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r12_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xRequire12, hexecs, ?_⟩
  intro hg
  have h15 : Required xRequire12 := hg
  obtain ⟨j, -, -, hbh, -⟩ := h15 0 0 7 rfl
  have hlt := (ofList_wellFormed_any (evs := evsRequire12) (dom := fun _ => 0)
    (dur := none)).hbForward j 0 hbh
  omega

/-- The clause event of the clause refuter: the asserted register is `0`. -/
def clauseEv15 : Ev := .clause 0 false

/-- The events of the clause refuter, with tick and touch. -/
def evsClause15 : List Ev := [clauseEv15, tickEvN, touchEvN]

/-- The execution of the assert of `r15`. -/
def xClause15 : Execution := Execution.ofList evsClause15 (fun _ => 0) none

/-- Every event of the clause list is one of its three events. -/
theorem evsClause15_cases {i : Nat} {e : Ev} (h : evsClause15[i]? = some e) :
    e = clauseEv15 ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evsClause15 := List.mem_of_getElem? h
  simp only [evsClause15, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- No allocation stands in the clause list. -/
theorem evsClause15_no_alloc {i : Nat} {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evsClause15[i]? = some (.alloc c b s g o l k p du ly shp)) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No access stands in the clause list. -/
theorem evsClause15_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hi : evsClause15[i]? = some (.access hh e a d)) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No fault stands in the clause list. -/
theorem evsClause15_no_fault {i l v : Nat} (hi : evsClause15[i]? = some (.fault l v)) :
    False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No crash stands in the clause list. -/
theorem evsClause15_no_crash {i : Nat} (hi : evsClause15[i]? = some .crash) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No write-back stands in the clause list. -/
theorem evsClause15_no_writeBack {i l : Nat}
    (hi : evsClause15[i]? = some (.writeBack l)) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsClause15_no_drainDev {i l : Nat}
    (hi : evsClause15[i]? = some (.drainDev l)) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsClause15_no_devWrite {i : Nat} {hh : Handle} {e : Event}
    (hi : evsClause15[i]? = some (.devWrite hh e)) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No noise stands in the clause list. -/
theorem evsClause15_no_noise {i cell w : Nat}
    (hi : evsClause15[i]? = some (.noise cell w)) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in the clause list. -/
theorem evsClause15_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsClause15[i]? = some (.preempt c c' hs shp)) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in the clause list. -/
theorem evsClause15_no_lockWait {i c l : Nat}
    (hi : evsClause15[i]? = some (.lockWait c l)) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No join stands in the clause list. -/
theorem evsClause15_no_join {i c c' : Nat} (hi : evsClause15[i]? = some (.join c c')) :
    False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock acquire stands in the clause list. -/
theorem evsClause15_no_lockAcquire {i c l r : Nat}
    (hi : evsClause15[i]? = some (.lockAcquire c l r)) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No receive stands in the clause list. -/
theorem evsClause15_no_recv {i c : Nat} {m : Message}
    (hi : evsClause15[i]? = some (.recv c m)) : False := by
  have hc := evsClause15_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- NV:230 index `21` (`ClausesKept`): the assert of `r15` is false. -/
theorem k3m1_nv230_j21 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r15 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 21 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code r15 = elaborateText r15 :=
    code_eq_elaborate hE (devices_printNil r15_textOk r15_ne)
  have hpc : (TCtl.init (M.code r15) 0).pc = 0 := by
    show (M.code r15).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r15_textOk r15_ne 0 (by rfl)
  have hinstr : (M.code r15).instr (TCtl.init (M.code r15) 0).pc = some (.assert 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r15_textOk r15_ne (i := 0)
      (s := .assert (.num 0)) (by simp only [r15S, List.getElem?_cons_zero])
    simpa only [r15, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hctxOf : ∀ e ∈ evsClause15, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsClause15, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsClause15[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hsw : ∀ (i c d : Nat) shp, evsClause15[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := evsClause15_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hsp : ∀ (i c₀ c d : Nat), evsClause15[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := evsClause15_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [clauseEv15, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hdom : xClause15.DomainAt 0 0 0 := domainAt_zero_ofList hsw hsp 0
  have hu : xClause15.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hemits : Emits xClause15 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code r15) 0).view ins')) 0 0
      ((TCtl.init (M.code r15) 0).atJoin (M.code r15).joinAt) (.assert 0) clauseEv15
      (((TCtl.init (M.code r15) 0).atJoin (M.code r15).joinAt).next) :=
    Emits.assert 0
  have hthread : Thread xClause15 (M.code r15) h 0 (TCtl.init (M.code r15) 0)
      (idxFrom 0 evsClause15) :=
    thread_emit_tick_touch0 rfl hinstr hemits hdom hu (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0) (Thread.done _)
  have houtall : ∀ c, (M.decl r15).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] r15S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) r15_textOk r15_ne]
    rfl
  have hdoms : ∀ c, M.initDom r15 c = 0 := by
    intro c
    show domainsOfText r15 c = 0
    rw [show r15 = printTextOf [] r15S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r15_textOk r15_ne]
    rfl
  have hdurable : durableOfText r15 = none := by
    rw [show r15 = printTextOf [] r15S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r15_textOk r15_ne]
    rfl
  have hrowsH : M.rowsHold r15 h :=
    rowsHold_printNil hE r15_textOk r15_ne hplat hblind hholds
  have hexecs : M.execsB r15 h xClause15 :=
    execsB_of_classified_ctx0 hmcaE hdoms hdurable houtall hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified (fun hi => evsClause15_no_alloc hi)
        (fun hi => evsClause15_no_access hi) (fun hi => evsClause15_no_crash hi)
        (fun hi => evsClause15_no_lockWait hi) (fun hi => evsClause15_no_join hi)
        (fun hi => evsClause15_no_lockAcquire hi))
      (fun i l v hi => evsClause15_no_fault hi)
      (fun i hi => evsClause15_no_crash hi)
      (fun i cell w hi => evsClause15_no_noise hi)
      (fun i l hi => evsClause15_no_writeBack hi)
      (fun i l hi => evsClause15_no_drainDev hi)
      (fun i hh e hi => evsClause15_no_devWrite hi)
      (fun i c c' hs hi => evsClause15_no_preempt hi)
      (fun i c m hi => (evsClause15_no_recv hi).elim)
      (fun i hh e a d hi _ => (evsClause15_no_access hi).elim)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (evsClause15_no_alloc hi).elim)
  refine ⟨r15, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r15_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xClause15, hexecs, ?_⟩
  intro hg
  have h21 : ClausesKept xClause15 := hg
  exact Bool.false_ne_true (h21 0 0 false rfl)

end Gabbro.Core.Goal.M1.RefAB3
