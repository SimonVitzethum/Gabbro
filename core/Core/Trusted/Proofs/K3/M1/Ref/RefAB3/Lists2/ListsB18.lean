module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB17
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB17b
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on the protocol text `r28`: a constant `1`
  into register `0`, then a send of question `1` on channel `0`
  (`ProtocolsKept`, index `27`), walking off the declared protocol
  whose first question is `0`.
-/

/-- The send event of the protocol refuter: question `1`, payload `0`,
    channel `0`, not released. -/
def sendEv28 : Ev := .send 0 ⟨1, 0, 0⟩ 0 false none

/-- The events of the protocol refuter: the constant's tick and touch,
    the send, its tick and touch. -/
def evsProto28 : List Ev := [tickEvN, touchEvN, sendEv28, tickEvN, touchEvN]

/-- The execution of `r28`. -/
def xProto28 : Execution := Execution.ofList evsProto28 (fun _ => 0) none

/-- Every event of the protocol list, with its index. -/
theorem evsProto28_cases {i : Nat} {e : Ev} (h : evsProto28[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨ (i = 2 ∧ e = sendEv28) ∨
      (i = 3 ∧ e = tickEvN) ∨ (i = 4 ∧ e = touchEvN) := by
  have hi : i < 5 := (List.getElem_of_getElem? h).1
  interval_cases i
  · simp only [evsProto28, List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  · simp only [evsProto28, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h
    exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
  · simp only [evsProto28, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))
  · simp only [evsProto28, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))
  · simp only [evsProto28, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h.symm⟩)))

/-- NV:230 index `27` (`ProtocolsKept`): the send of `r28` asks question
    `1` on channel `0`, whose protocol begins with question `0`. -/
theorem k3m1_nv230_j27 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r28 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 27 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hrow : ∀ i ∈ rowsOfText r28, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r28 = [] := by
      show rowsOfText (printTextOf r28D r28S) = []
      rw [rowsOfText_printTextOf r28_declPrintable r28_textOk r28_ne]
      simp only [r28D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r28 = 0 := by
    show osOfText (printTextOf r28D r28S) = 0
    rw [osOfText_printTextOf r28_declPrintable r28_textOk r28_ne]
    rfl
  have hrowsH : M.rowsHold r28 h :=
    rowsHold_printHeader hE r28_declPrintable r28_textOk r28_ne hplat hblind
      hholds hrow hos
  have hcode : M.code r28 = elaborateText r28 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r28D r28S) = []
      rw [devicesOfText_printTextOf r28_declPrintable r28_textOk r28_ne]
      rfl)
  have hpc : (TCtl.init (M.code r28) 0).pc = 1 := by
    show (M.code r28).entry 0 = 1
    rw [hcode]
    exact entry_printTextOf_default r28_declPrintable r28_textOk r28_ne 0 (by
      simp only [r28D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr0 : (M.code r28).instr (TCtl.init (M.code r28) 0).pc =
      some (.const 0 1) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r28_textOk r28_ne (i := 0)
      (s := .const (.num 0) 1) (by simp only [r28S, List.getElem?_cons_zero])
    simpa only [r28, elaborateStmt, elaborateOperand,
      show r28D.length + 0 = 1 from rfl] using h0
  set t1 : TCtl := ((((TCtl.init (M.code r28) 0).atJoin (M.code r28).joinAt).put 0 1
    ((TCtl.init (M.code r28) 0).atJoin (M.code r28).joinAt).ctlLab).next) with ht1def
  have hpc1 : t1.pc = 2 := by
    show (TCtl.init (M.code r28) 0).pc + 1 = 2
    rw [hpc]
  have hinstr1 : (M.code r28).instr t1.pc =
      some (.send 0 1 0 0 false none) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr r28_textOk r28_ne (i := 1)
      (s := .send (.num 0) (.num 1) 0 0 false none)
      (by simp only [r28S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r28, elaborateStmt, elaborateOperand,
      show r28D.length + 1 = 2 from rfl, Option.map_none] using h0
  have hno : ∀ {i : Nat} {e : Ev}, evsProto28[i]? = some e →
      e = tickEvN ∨ e = touchEvN ∨ e = sendEv28 := by
    intro i e hi
    have hc := evsProto28_cases hi
    rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hnoAlloc : ∀ {i c b s g o l p du shp : Nat} {kd : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      evsProto28[i]? = some (.alloc c b s g o l kd p du ly shp) → False := by
    intro i c b s g o l p du shp kd ly hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoAccess : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      evsProto28[i]? = some (.access hh e a d) → False := by
    intro i hh e a d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoFault : ∀ {i l v : Nat}, evsProto28[i]? = some (.fault l v) → False := by
    intro i l v hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoCrash : ∀ {i : Nat}, evsProto28[i]? = some .crash → False := by
    intro i hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoNoise : ∀ {i cell w : Nat}, evsProto28[i]? = some (.noise cell w) → False := by
    intro i cell w hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoWriteBack : ∀ {i l : Nat}, evsProto28[i]? = some (.writeBack l) → False := by
    intro i l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDrain : ∀ {i l : Nat}, evsProto28[i]? = some (.drainDev l) → False := by
    intro i l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDevWrite : ∀ {i : Nat} {hh : Handle} {e : Event}, evsProto28[i]? = some (.devWrite hh e) → False := by
    intro i hh e hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoPreempt : ∀ {i c c' : Nat} {hs : List Handle} shp,
      evsProto28[i]? = some (.preempt c c' hs shp) → False := by
    intro i c c' hs hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockWait : ∀ {i c l : Nat}, evsProto28[i]? = some (.lockWait c l) → False := by
    intro i c l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoJoin : ∀ {i c c' : Nat}, evsProto28[i]? = some (.join c c') → False := by
    intro i c c' hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockAcquire : ∀ {i c l r : Nat},
      evsProto28[i]? = some (.lockAcquire c l r) → False := by
    intro i c l r hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoRecv : ∀ {i c : Nat} {m : Message},
      evsProto28[i]? = some (.recv c m) → False := by
    intro i c m hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSwitch : ∀ {i c d : Nat} shp, evsProto28[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSpawn : ∀ {i c₀ c d : Nat}, evsProto28[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv28, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hctxOf : ∀ e ∈ evsProto28, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsProto28, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsProto28[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, xProto28.DomainAt 0 i 0 :=
    fun i => domainAt_zero_ofList (fun j c d hi => hnoSwitch hi)
      (fun j c₀ c d hi => hnoSpawn hi) i
  have hu0 : xProto28.uarchAt 0 (h.timingCell 0) = 0 := rfl
  have hu1 : xProto28.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu3 : xProto28.uarchAt 3 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu4 : xProto28.uarchAt 4 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hemits1 : Emits xProto28 h (fun ins' => h.dur ins' 0 (t1.view ins')) 0 2
      (t1.atJoin (M.code r28).joinAt) (.send 0 1 0 0 false none) sendEv28
      ((t1.atJoin (M.code r28).joinAt).next) := by
    convert Emits.send (x := xProto28) (hw := h)
      (dur := fun ins' => h.dur ins' 0 (t1.view ins')) (c := 0) (i := 2)
      (t := (t1.atJoin (M.code r28).joinAt))
      0 1 0 0 false none none rfl using 2
    rw [ht1def]
    simp only [sendEv28, joinLabel, TCtl.next, TCtl.atJoin, TCtl.put, TCtl.init, ↓reduceIte,
      TCtl.ctlLab, List.filter_nil, List.foldl_nil, Nat.zero_or, Nat.or_zero,
      show (1 : Nat) % 2 ^ 64 = 1 from rfl, show ¬ (0 : Nat) = 1 by omega,
      show ¬ (1 : Nat) = 0 by omega, Bool.false_and, Bool.false_eq_true]
  have hthread : Thread xProto28 (M.code r28) h 0 (TCtl.init (M.code r28) 0)
      (idxFrom 0 evsProto28) :=
    thread_silent_tick_touch0 rfl hinstr0 (Silent.const 0 1) (hdom 0) hu0 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0)
      (thread_emit_tick_touch0 rfl hinstr1 hemits1 (hdom 2) hu3 (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0) (Thread.done _))
  have hout0 : (M.decl r28).outside 0 = false := by
    show (Decl.ofText (printTextOf r28D r28S)).outside 0 = false
    rw [decl_outside_printTextOf r28_declPrintable r28_textOk r28_ne]
    rfl
  have hdoms : ∀ c, M.initDom r28 c = 0 := by
    intro c
    show domainsOfText r28 c = 0
    rw [show r28 = printTextOf r28D r28S from rfl,
      domainsOfText_printTextOf r28_declPrintable r28_textOk r28_ne]
    rfl
  have hdurable : durableOfText r28 = none := by
    rw [show r28 = printTextOf r28D r28S from rfl,
      durableOfText_printTextOf r28_declPrintable r28_textOk r28_ne]
    rfl
  have hexecs : M.execsB r28 h xProto28 :=
    execsB_of_classified_ctx0_out0 hmcaE hdoms hdurable hout0 hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified (fun hi => hnoAlloc hi)
        (fun hi => hnoAccess hi) (fun hi => hnoCrash hi)
        (fun hi => hnoLockWait hi) (fun hi => hnoJoin hi)
        (fun hi => hnoLockAcquire hi))
      (fun i l v hi => hnoFault hi)
      (fun i hi => hnoCrash hi)
      (fun i cell w hi => hnoNoise hi)
      (fun i l hi => hnoWriteBack hi)
      (fun i l hi => hnoDrain hi)
      (fun i hh e hi => hnoDevWrite hi)
      (fun i c c' hs hi => hnoPreempt hi)
      (fun i c m hi => (hnoRecv hi).elim)
      (fun i hh e a d hi _ => (hnoAccess hi).elim)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (hnoAlloc hi).elim)
  refine ⟨r28, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r28_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xProto28, hexecs, ?_⟩
  intro hg
  have h27 : Execution.ProtocolsKept xProto28 (M.decl r28).protocol := hg
  have hproto : (M.decl r28).protocol 0 = some [(0, 0, 1)] := by
    show (Decl.ofText (printTextOf r28D r28S)).protocol 0 = some [(0, 0, 1)]
    rw [decl_protocol_printTextOf r28_declPrintable r28_textOk r28_ne]
    rfl
  have hchan : xProto28.ChannelCrashIs 0 [sendEv28] := by
    refine ⟨[2], ?_, ?_, rfl⟩
    · apply List.Pairwise.cons
      · intro p hp
        exact absurd hp List.not_mem_nil
      · exact List.Pairwise.nil
    · intro i
      constructor
      · intro hi
        simp only [List.mem_singleton] at hi
        subst hi
        exact ⟨sendEv28, rfl, Or.inl ⟨0, ⟨1, 0, 0⟩, false, none, rfl⟩⟩
      · rintro ⟨e, he, hor⟩
        have hc := evsProto28_cases he
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hor with ⟨c, m, r, a, hce⟩ | hce
          · simp only [tickEvN, reduceCtorEq] at hce
          · simp only [tickEvN, reduceCtorEq] at hce
        · rcases hor with ⟨c, m, r, a, hce⟩ | hce
          · simp only [touchEvN, reduceCtorEq] at hce
          · simp only [touchEvN, reduceCtorEq] at hce
        · simp only [List.mem_singleton]
        · rcases hor with ⟨c, m, r, a, hce⟩ | hce
          · simp only [tickEvN, reduceCtorEq] at hce
          · simp only [tickEvN, reduceCtorEq] at hce
        · rcases hor with ⟨c, m, r, a, hce⟩ | hce
          · simp only [touchEvN, reduceCtorEq] at hce
          · simp only [touchEvN, reduceCtorEq] at hce
  have hwalk := (h27 0 [(0, 0, 1)] hproto).2 [sendEv28] hchan
  have hsent : sentOnEvs 0 [sendEv28] = [some 1] := rfl
  rw [hsent] at hwalk
  cases hwalk with
  | step hmem _ =>
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨-, h10, -⟩ := hmem
    omega

end Gabbro.Core.Goal.M1.RefAB3
