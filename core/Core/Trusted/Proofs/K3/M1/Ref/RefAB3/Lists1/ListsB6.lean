module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB5

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuters (NV:230) on the one-instruction texts `r7` (an `unlock` nobody
  holds, index `8`), `r3` (a send of label `1` on channel `0`, index `11`) and
  `r4` (a `crypto` through the empty handle, index `12`), each by its single
  emitting instruction with tick and touch through the classified bridge.
-/

/-- The lock-release event of the unlock refuter. -/
def unlockEv7 : Ev := .lockRelease 0 0

/-- The events of the unlock refuter, with tick and touch. -/
def evsUnlock7 : List Ev := [unlockEv7, tickEvN, touchEvN]

/-- The execution of the unlock of `r7`. -/
def xUnlock7 : Execution := Execution.ofList evsUnlock7 (fun _ => 0) none

/-- Every event of the unlock list is one of its three events. -/
theorem evsUnlock7_cases {i : Nat} {e : Ev} (h : evsUnlock7[i]? = some e) :
    e = unlockEv7 ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evsUnlock7 := List.mem_of_getElem? h
  simp only [evsUnlock7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- No allocation stands in the unlock list. -/
theorem evsUnlock7_no_alloc {i : Nat} {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evsUnlock7[i]? = some (.alloc c b s g o l k p du ly shp)) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No access stands in the unlock list. -/
theorem evsUnlock7_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hi : evsUnlock7[i]? = some (.access hh e a d)) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No fault stands in the unlock list. -/
theorem evsUnlock7_no_fault {i l v : Nat} (hi : evsUnlock7[i]? = some (.fault l v)) :
    False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No crash stands in the unlock list. -/
theorem evsUnlock7_no_crash {i : Nat} (hi : evsUnlock7[i]? = some .crash) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No write-back stands in the unlock list. -/
theorem evsUnlock7_no_writeBack {i l : Nat}
    (hi : evsUnlock7[i]? = some (.writeBack l)) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsUnlock7_no_drainDev {i l : Nat}
    (hi : evsUnlock7[i]? = some (.drainDev l)) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsUnlock7_no_devWrite {i : Nat} {hh : Handle} {e : Event}
    (hi : evsUnlock7[i]? = some (.devWrite hh e)) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No noise stands in the unlock list. -/
theorem evsUnlock7_no_noise {i cell w : Nat}
    (hi : evsUnlock7[i]? = some (.noise cell w)) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in the unlock list. -/
theorem evsUnlock7_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsUnlock7[i]? = some (.preempt c c' hs shp)) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in the unlock list. -/
theorem evsUnlock7_no_lockWait {i c l : Nat}
    (hi : evsUnlock7[i]? = some (.lockWait c l)) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No join stands in the unlock list. -/
theorem evsUnlock7_no_join {i c c' : Nat} (hi : evsUnlock7[i]? = some (.join c c')) :
    False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock acquire stands in the unlock list. -/
theorem evsUnlock7_no_lockAcquire {i c l r : Nat}
    (hi : evsUnlock7[i]? = some (.lockAcquire c l r)) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No receive stands in the unlock list. -/
theorem evsUnlock7_no_recv {i c : Nat} {m : Message}
    (hi : evsUnlock7[i]? = some (.recv c m)) : False := by
  have hc := evsUnlock7_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- NV:230 index `8` (`LockDiscipline`): the release of `r7` holds no lock. -/
theorem k3m1_nv230_j8 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r7 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 8 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code r7 = elaborateText r7 :=
    code_eq_elaborate hE (devices_printNil r7_textOk r7_ne)
  have hpc : (TCtl.init (M.code r7) 0).pc = 0 := by
    show (M.code r7).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r7_textOk r7_ne 0 (by rfl)
  have hinstr : (M.code r7).instr (TCtl.init (M.code r7) 0).pc = some (.unlock 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r7_textOk r7_ne (i := 0)
      (s := .unlock 0) (by simp only [r7S, List.getElem?_cons_zero])
    simpa only [r7, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hctxOf : ∀ e ∈ evsUnlock7, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsUnlock7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsUnlock7[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hsw : ∀ (i c d : Nat) shp, evsUnlock7[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := evsUnlock7_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hsp : ∀ (i c₀ c d : Nat), evsUnlock7[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := evsUnlock7_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [unlockEv7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hdom : xUnlock7.DomainAt 0 0 0 := domainAt_zero_ofList hsw hsp 0
  have hu : xUnlock7.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hemits : Emits xUnlock7 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code r7) 0).view ins')) 0 0
      ((TCtl.init (M.code r7) 0).atJoin (M.code r7).joinAt) (.unlock 0) unlockEv7
      (((TCtl.init (M.code r7) 0).atJoin (M.code r7).joinAt).next) :=
    Emits.unlock 0
  have hthread : Thread xUnlock7 (M.code r7) h 0 (TCtl.init (M.code r7) 0)
      (idxFrom 0 evsUnlock7) :=
    thread_emit_tick_touch0 rfl hinstr hemits hdom hu (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0) (Thread.done _)
  have houtall : ∀ c, (M.decl r7).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] r7S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) r7_textOk r7_ne]
    rfl
  have hdoms : ∀ c, M.initDom r7 c = 0 := by
    intro c
    show domainsOfText r7 c = 0
    rw [show r7 = printTextOf [] r7S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r7_textOk r7_ne]
    rfl
  have hdurable : durableOfText r7 = none := by
    rw [show r7 = printTextOf [] r7S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r7_textOk r7_ne]
    rfl
  have hrowsH : M.rowsHold r7 h :=
    rowsHold_printNil hE r7_textOk r7_ne hplat hblind hholds
  have hexecs : M.execsB r7 h xUnlock7 :=
    execsB_of_classified_ctx0 hmcaE hdoms hdurable houtall hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified (fun hi => evsUnlock7_no_alloc hi)
        (fun hi => evsUnlock7_no_access hi) (fun hi => evsUnlock7_no_crash hi)
        (fun hi => evsUnlock7_no_lockWait hi) (fun hi => evsUnlock7_no_join hi)
        (fun hi => evsUnlock7_no_lockAcquire hi))
      (fun i l v hi => evsUnlock7_no_fault hi)
      (fun i hi => evsUnlock7_no_crash hi)
      (fun i cell w hi => evsUnlock7_no_noise hi)
      (fun i l hi => evsUnlock7_no_writeBack hi)
      (fun i l hi => evsUnlock7_no_drainDev hi)
      (fun i hh e hi => evsUnlock7_no_devWrite hi)
      (fun i c c' hs hi => evsUnlock7_no_preempt hi)
      (fun i c m hi => (evsUnlock7_no_recv hi).elim)
      (fun i hh e a d hi _ => (evsUnlock7_no_access hi).elim)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (evsUnlock7_no_alloc hi).elim)
  refine ⟨r7, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r7_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xUnlock7, hexecs, ?_⟩
  intro hg
  have h8 : LockDiscipline xUnlock7 := hg
  have hle := h8.2 0 0 0 rfl
  obtain ⟨s, _, hpo, -⟩ := hle
  exact absurd hpo.1 (Nat.not_lt_zero s)

/-- The send event of the downward-flow refuter: label `1` on channel `0`. -/
def sendEv3 : Ev := .send 0 ⟨0, 1, 0⟩ 0 false none

/-- The events of the downward-flow refuter, with tick and touch. -/
def evsSend3 : List Ev := [sendEv3, tickEvN, touchEvN]

/-- The execution of the send of `r3`. -/
def xSend3 : Execution := Execution.ofList evsSend3 (fun _ => 0) none

/-- Every event of the send list is one of its three events. -/
theorem evsSend3_cases {i : Nat} {e : Ev} (h : evsSend3[i]? = some e) :
    e = sendEv3 ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evsSend3 := List.mem_of_getElem? h
  simp only [evsSend3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- No allocation stands in the send list. -/
theorem evsSend3_no_alloc {i : Nat} {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evsSend3[i]? = some (.alloc c b s g o l k p du ly shp)) : False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No access stands in the send list. -/
theorem evsSend3_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hi : evsSend3[i]? = some (.access hh e a d)) : False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No fault stands in the send list. -/
theorem evsSend3_no_fault {i l v : Nat} (hi : evsSend3[i]? = some (.fault l v)) : False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No crash stands in the send list. -/
theorem evsSend3_no_crash {i : Nat} (hi : evsSend3[i]? = some .crash) : False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No write-back stands in the send list. -/
theorem evsSend3_no_writeBack {i l : Nat} (hi : evsSend3[i]? = some (.writeBack l)) :
    False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsSend3_no_drainDev {i l : Nat} (hi : evsSend3[i]? = some (.drainDev l)) :
    False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

theorem evsSend3_no_devWrite {i : Nat} {hh : Handle} {e : Event} (hi : evsSend3[i]? = some (.devWrite hh e)) :
    False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No noise stands in the send list. -/
theorem evsSend3_no_noise {i cell w : Nat} (hi : evsSend3[i]? = some (.noise cell w)) :
    False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in the send list. -/
theorem evsSend3_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsSend3[i]? = some (.preempt c c' hs shp)) : False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in the send list. -/
theorem evsSend3_no_lockWait {i c l : Nat} (hi : evsSend3[i]? = some (.lockWait c l)) :
    False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No join stands in the send list. -/
theorem evsSend3_no_join {i c c' : Nat} (hi : evsSend3[i]? = some (.join c c')) : False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock acquire stands in the send list. -/
theorem evsSend3_no_lockAcquire {i c l r : Nat}
    (hi : evsSend3[i]? = some (.lockAcquire c l r)) : False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No receive stands in the send list. -/
theorem evsSend3_no_recv {i c : Nat} {m : Message} (hi : evsSend3[i]? = some (.recv c m)) :
    False := by
  have hc := evsSend3_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- NV:230 index `11` (`NoDownFlow`): the send of `r3` flows label `1` down
    channel `0`. -/
theorem k3m1_nv230_j11 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r3 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 11 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code r3 = elaborateText r3 :=
    code_eq_elaborate hE (devices_printNil r3_textOk r3_ne)
  have hpc : (TCtl.init (M.code r3) 0).pc = 0 := by
    show (M.code r3).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r3_textOk r3_ne 0 (by rfl)
  have hinstr : (M.code r3).instr (TCtl.init (M.code r3) 0).pc =
      some (.send 0 0 1 0 false none) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r3_textOk r3_ne (i := 0)
      (s := .send (.num 0) (.num 0) 1 0 false none)
      (by simp only [r3S, List.getElem?_cons_zero])
    simpa only [r3, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none]
      using h0
  have hctxOf : ∀ e ∈ evsSend3, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsSend3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsSend3[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hsw : ∀ (i c d : Nat) shp, evsSend3[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := evsSend3_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hsp : ∀ (i c₀ c d : Nat), evsSend3[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := evsSend3_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv3, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hdom : xSend3.DomainAt 0 0 0 := domainAt_zero_ofList hsw hsp 0
  have hu : xSend3.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hemits : Emits xSend3 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code r3) 0).view ins')) 0 0
      ((TCtl.init (M.code r3) 0).atJoin (M.code r3).joinAt)
      (.send 0 0 1 0 false none) sendEv3
      (((TCtl.init (M.code r3) 0).atJoin (M.code r3).joinAt).next) := by
    convert Emits.send 0 0 1 0 false none none rfl using 2
    simp only [sendEv3, TCtl.atJoin, TCtl.init, TCtl.ctlLab, List.filter_nil,
      List.foldl_nil, joinLabel_zero_left, joinLabel_zero_right, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  have hthread : Thread xSend3 (M.code r3) h 0 (TCtl.init (M.code r3) 0)
      (idxFrom 0 evsSend3) :=
    thread_emit_tick_touch0 rfl hinstr hemits hdom hu (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0) (Thread.done _)
  have houtall : ∀ c, (M.decl r3).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] r3S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) r3_textOk r3_ne]
    rfl
  have hdoms : ∀ c, M.initDom r3 c = 0 := by
    intro c
    show domainsOfText r3 c = 0
    rw [show r3 = printTextOf [] r3S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r3_textOk r3_ne]
    rfl
  have hdurable : durableOfText r3 = none := by
    rw [show r3 = printTextOf [] r3S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r3_textOk r3_ne]
    rfl
  have hrowsH : M.rowsHold r3 h :=
    rowsHold_printNil hE r3_textOk r3_ne hplat hblind hholds
  have hexecs : M.execsB r3 h xSend3 :=
    execsB_of_classified_ctx0 hmcaE hdoms hdurable houtall hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified (fun hi => evsSend3_no_alloc hi)
        (fun hi => evsSend3_no_access hi) (fun hi => evsSend3_no_crash hi)
        (fun hi => evsSend3_no_lockWait hi) (fun hi => evsSend3_no_join hi)
        (fun hi => evsSend3_no_lockAcquire hi))
      (fun i l v hi => evsSend3_no_fault hi)
      (fun i hi => evsSend3_no_crash hi)
      (fun i cell w hi => evsSend3_no_noise hi)
      (fun i l hi => evsSend3_no_writeBack hi)
      (fun i l hi => evsSend3_no_drainDev hi)
      (fun i hh e hi => evsSend3_no_devWrite hi)
      (fun i c c' hs hi => evsSend3_no_preempt hi)
      (fun i c m hi => (evsSend3_no_recv hi).elim)
      (fun i hh e a d hi _ => (evsSend3_no_access hi).elim)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (evsSend3_no_alloc hi).elim)
  refine ⟨r3, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r3_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xSend3, hexecs, ?_⟩
  intro hg
  have h11 : NoDownFlow xSend3 := hg
  have hfl := h11 0 0 ⟨0, 1, 0⟩ 0 false none rfl
  change (1 : Nat) &&& 0 = 1 at hfl
  cases hfl


end Gabbro.Core.Goal.M1.RefAB3
