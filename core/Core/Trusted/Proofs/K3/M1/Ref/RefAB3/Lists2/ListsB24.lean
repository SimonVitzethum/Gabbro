module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB23
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on a new store text: a sequentially
  consistent store through register `1` citing the answer in register
  `1` (`AskProvenance`, index `9`). The answer arrives unasked, so no
  question of context `0` prompted it.
-/

/-- The body of the provenance refuter: store through register `1`,
    citing register `1`. -/
def rB10S : List Stmt := [.store (.num 1) (.num 1) (.num 1) .sc 0 1 (some (.num 1)), .stop]

/-- The provenance refuter text. -/
def rB10 : String := printTextOf [] rB10S

theorem rB10_ne : ([] : List DeclLine).length + rB10S.length ≠ 0 := by
  simp only [rB10S, List.length_cons, List.length_nil]; omega

theorem rB10_textOk : ∀ s ∈ rB10S, StmtTextOk s := by
  intro s hs
  simp only [rB10S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · refine ⟨⟨True.intro, True.intro, True.intro, optPrintable_num 1⟩, ?_⟩
    intro w hw
    simp only [printStmt, printOperand, optSuffix, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_store_word
    · exact wordOk_numWord 1
    · exact wordOk_numWord 1
    · exact wordOk_numWord 1
    · exact wordOk_wordOfOrder .sc
    · exact wordOk_numWord 0
    · exact wordOk_numWord 1
    · exact wordOk_numWord 1

  · exact stmtTextOk_stop
theorem rB10_wellFormed : WellFormedText rB10 :=
  wellFormed_printNil rB10_textOk rB10_ne (by rfl) (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [rB10S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The reception event of the provenance refuter: question `0`, label
    `0`, payload `0`, unasked. -/
def recvEvB10 : Ev := .recv 0 ⟨0, 0, 0⟩

/-- The store event of the provenance refuter: a sequentially
    consistent write of `0` through the empty handle, citing answer
    `0`, at duration `1`. -/
def storeEvB10 : Ev :=
  .access noHandle ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩ (some 0) 1

/-- The events of the provenance refuter: the unasked reception, the
    store, its tick and touch. -/
def evsAskB10 : List Ev := [recvEvB10, storeEvB10, tickEvN, touchEvN]

/-- The execution of `rB10`. -/
def xAskB10 : Execution := Execution.ofList evsAskB10 (fun _ => 0) none

/-- Every event of the provenance list, with its index. -/
theorem evsAskB10_cases {i : Nat} {e : Ev} (h : evsAskB10[i]? = some e) :
    (i = 0 ∧ e = recvEvB10) ∨ (i = 1 ∧ e = storeEvB10) ∨ (i = 2 ∧ e = tickEvN) ∨
      (i = 3 ∧ e = touchEvN) := by
  have hi : i < 4 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsAskB10, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h <;>
    first
      | exact Or.inl ⟨rfl, h.symm⟩
      | exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨rfl, h.symm⟩))

/-- NV:230 index `9` (`AskProvenance`): the store of `rB10` cites the
    reception at index `0`, which no ask of context `0` prompted. -/
theorem k3m1_nv230_j9 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB10 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 9 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code rB10 = elaborateText rB10 :=
    code_eq_elaborate hE (devices_printNil rB10_textOk rB10_ne)
  have hpc : (TCtl.init (M.code rB10) 0).pc = 0 := by
    show (M.code rB10).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB10_textOk rB10_ne 0 (by rfl)
  have hinstr : (M.code rB10).instr (TCtl.init (M.code rB10) 0).pc =
      some (.store 1 1 1 .sc 0 1 (some 1)) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB10_textOk rB10_ne (i := 0)
      (s := .store (.num 1) (.num 1) (.num 1) .sc 0 1 (some (.num 1)))
      (by simp only [rB10S, List.getElem?_cons_zero])
    simpa only [rB10, elaborateStmt, elaborateOperand, List.length_nil, Option.map_some]
      using h0
  have hno : ∀ {i : Nat} {e : Ev}, evsAskB10[i]? = some e →
      e = recvEvB10 ∨ e = storeEvB10 ∨ e = tickEvN ∨ e = touchEvN := by
    intro i e hi
    have hc := evsAskB10_cases hi
    rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hnoAlloc : ∀ {i c b s g o l p du shp : Nat} {kd : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      evsAskB10[i]? = some (.alloc c b s g o l kd p du ly shp) → False := by
    intro i c b s g o l p du shp kd ly hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoAccessEv : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      evsAskB10[i]? = some (.access hh e a d) →
        e.rf = none ∧ e.kind = .write ∧ e.ctx = 0 := by
    intro i hh e a d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase
    · simp only [recvEvB10, reduceCtorEq] at hcase
    · simp only [storeEvB10, Ev.access.injEq] at hcase
      obtain ⟨-, rfl, -, -⟩ := hcase
      exact ⟨rfl, rfl, rfl⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hnoFault : ∀ {i l v : Nat}, evsAskB10[i]? = some (.fault l v) → False := by
    intro i l v hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoCrash : ∀ {i : Nat}, evsAskB10[i]? = some .crash → False := by
    intro i hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoNoise : ∀ {i cell w : Nat}, evsAskB10[i]? = some (.noise cell w) → False := by
    intro i cell w hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoWriteBack : ∀ {i l : Nat}, evsAskB10[i]? = some (.writeBack l) → False := by
    intro i l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDrain : ∀ {i l : Nat}, evsAskB10[i]? = some (.drainDev l) → False := by
    intro i l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDevWrite : ∀ {i : Nat} {hh : Handle} {e : Event}, evsAskB10[i]? = some (.devWrite hh e) → False := by
    intro i hh e hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoPreempt : ∀ {i c c' : Nat} {hs : List Handle},
      evsAskB10[i]? = some (.preempt c c' hs) → False := by
    intro i c c' hs hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockWait : ∀ {i c l : Nat}, evsAskB10[i]? = some (.lockWait c l) → False := by
    intro i c l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoJoin : ∀ {i c c' : Nat}, evsAskB10[i]? = some (.join c c') → False := by
    intro i c c' hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockAcquire : ∀ {i c l r : Nat},
      evsAskB10[i]? = some (.lockAcquire c l r) → False := by
    intro i c l r hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoRecvEv : ∀ {i c : Nat} {m : Message},
      evsAskB10[i]? = some (.recv c m) → i = 0 ∧ c = 0 ∧ m = ⟨0, 0, 0⟩ := by
    intro i c m hi
    have hc := evsAskB10_cases hi
    rcases hc with ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
    · simp only [recvEvB10, Ev.recv.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      exact ⟨rfl, rfl, rfl⟩
    · simp only [storeEvB10, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hnoSwitch : ∀ {i c d : Nat}, evsAskB10[i]? ≠ some (Ev.switchDomain c d) := by
    intro i c d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSpawn : ∀ {i c₀ c d : Nat}, evsAskB10[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoAsk : ∀ {i c q : Nat}, evsAskB10[i]? = some (.ask c q) → False := by
    intro i c q hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [recvEvB10, storeEvB10, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hctxOf : ∀ e ∈ evsAskB10, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsAskB10, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsAskB10[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, xAskB10.DomainAt 0 i 0 :=
    fun i => domainAt_zero_ofList (fun j c d hi => hnoSwitch hi)
      (fun j c₀ c d hi => hnoSpawn hi) i
  have hu2 : xAskB10.uarchAt 2 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hHb01 : Hb xAskB10 0 1 :=
    Hb.po ⟨by omega, recvEvB10, storeEvB10, rfl, rfl, rfl, rfl, rfl⟩
  have hauth : AuthIdx xAskB10 0 1
      ((TCtl.init (M.code rB10) 0).atJoin (M.code rB10).joinAt) (some 1) (some 0) :=
    Or.inl ⟨0, ⟨0, 0, 0⟩, rfl, rfl, rfl, hHb01, by
      rintro ⟨k, hk, -, -⟩
      exact hnoCrash hk, by
      intro k' m' hk' _ _ _
      have hki := hnoRecvEv hk'
      obtain ⟨rfl, -, -⟩ := hki
      exact Or.inl rfl⟩
  have hemits : Emits xAskB10 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB10) 0).view ins')) 0 1
      ((TCtl.init (M.code rB10) 0).atJoin (M.code rB10).joinAt)
      (.store 1 1 1 .sc 0 1 (some 1)) storeEvB10
      (((TCtl.init (M.code rB10) 0).atJoin (M.code rB10).joinAt).next) := by
    convert Emits.store (x := xAskB10) (hw := h)
      (dur := fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB10) 0).view ins')) (c := 0) (i := 1)
      (t := ((TCtl.init (M.code rB10) 0).atJoin (M.code rB10).joinAt))
      1 1 1 .sc 0 1 (some 1) (some 0) hauth using 2
    simp only [storeEvB10, hdur, TCtl.atJoin, TCtl.init, TCtl.addr, wrapLoc, joinLabel]
    simp only [noHandle, Nat.add_zero, Nat.zero_mod, TCtl.ctlLab, Nat.zero_or, Nat.or_zero,
      List.filter_nil, List.foldl_nil]
  have hthread : Thread xAskB10 (M.code rB10) h 0 (TCtl.init (M.code rB10) 0)
      (idxFrom 0 evsAskB10) :=
    Thread.answer (thread_emit_tick_touch0 rfl hinstr hemits (hdom 1) hu2 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0) (Thread.done _))
  have hout0 : (M.decl rB10).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB10S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB10_textOk rB10_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB10 c = 0 := by
    intro c
    show domainsOfText rB10 c = 0
    rw [show rB10 = printTextOf [] rB10S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB10_textOk rB10_ne]
    rfl
  have hdurable : durableOfText rB10 = none := by
    rw [show rB10 = printTextOf [] rB10S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB10_textOk rB10_ne]
    rfl
  have hrowsH : M.rowsHold rB10 h :=
    rowsHold_printNil hE rB10_textOk rB10_ne hplat hblind hholds
  have hlabel0 : labelOfText rB10 0 = 0 := by
    show labelOfText (printTextOf [] rB10S) 0 = 0
    rw [labelOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB10_textOk rB10_ne]
    rfl
  have hexecs : M.execsB rB10 h xAskB10 :=
    execsB_of_classified_ctx0_out0 hmcaE hdoms hdurable hout0 hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified_access ofList_wellFormed_any
        (fun hi => hnoAlloc hi) (fun hi => hnoCrash hi) (fun hi => hnoLockWait hi)
        (fun hi => hnoJoin hi) (fun hi => hnoLockAcquire hi)
        (fun hi => ⟨(hnoAccessEv hi).1, (hnoAccessEv hi).2.1⟩))
      (fun i l v hi => hnoFault hi)
      (fun i hi => hnoCrash hi)
      (fun i cell w hi => hnoNoise hi)
      (fun i l hi => hnoWriteBack hi)
      (fun i l hi => hnoDrain hi)
      (fun i hh e hi => hnoDevWrite hi)
      (fun i c c' hs hi => hnoPreempt hi)
      (fun i c m hi => by
        obtain ⟨-, -, rfl⟩ := hnoRecvEv hi
        exact ⟨hlabel0.symm, by
          show (0 : Nat) < 2 ^ 64
          have h512 := pow64_ge_512
          omega⟩)
      (fun i hh e a d hi hout => by
        have hctx : e.ctx = 0 := (hnoAccessEv hi).2.2
        rw [hctx, hout0] at hout
        cases hout)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (hnoAlloc hi).elim)
  refine ⟨rB10, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB10_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xAskB10, hexecs, ?_⟩
  intro hg
  have h9 : AskProvenance xAskB10 := hg
  obtain ⟨-, -, q, hev, -, -, -⟩ :=
    h9 1 storeEvB10 0 0 ⟨0, 0, 0⟩ rfl rfl rfl
  exact hnoAsk hev

end Gabbro.Core.Goal.M1.RefAB3
