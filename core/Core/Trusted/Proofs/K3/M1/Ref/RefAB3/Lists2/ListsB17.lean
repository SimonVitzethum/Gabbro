module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB16

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on a new two-instruction text: a clock read
  into register `2`, then a store of register `2` through the empty
  handle (`StoresWithinLabel`, index `20`). The clock value carries the
  top label bit, which the empty handle's cell (label `0`) may not
  receive.
-/

/-- The body of the stores refuter: read the clock into register `2`,
    then store register `2` through handle register `0`. -/
def rB7S : List Stmt := [.clock (.num 2), .store (.num 0) (.num 0) (.num 2) .sc 0 1 none]

/-- The stores refuter text. -/
def rB7 : String := printTextOf [] rB7S

theorem rB7_ne : ([] : List DeclLine).length + rB7S.length ≠ 0 := by
  simp only [rB7S, List.length_cons, List.length_nil]; omega

theorem stmtTextOk_clockB7 : StmtTextOk (.clock (.num 2)) := by
  refine ⟨True.intro, ?_⟩
  intro w hw
  simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact wordOk_clock_word
  · exact wordOk_numWord 2

theorem rB7_textOk : ∀ s ∈ rB7S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_clockB7
  · have h3 := List.mem_singleton.mp h
    subst h3
    exact stmtTextOk_store

theorem rB7_wellFormed : WellFormedText rB7 :=
  wellFormed_printNil rB7_textOk rB7_ne (by rfl) (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_singleton.mp h
      subst h3
      rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The clock event of the stores refuter: value `0` at index `0`. -/
def clockEvB7 : Ev := .clockRead 0 0

/-- The store event of the stores refuter: a sequentially consistent
    write of `0` through the empty handle at the top label, duration
    `1`, citing no answer. -/
def storeEvB7 : Ev :=
  .access noHandle ⟨0, .write, 0, .sc, 0, none, 1, 0, 1 <<< 64⟩ none 1

/-- The events of the stores refuter: clock and store, each with tick
    and touch. -/
def evsClkB7 : List Ev := [clockEvB7, tickEvN, touchEvN, storeEvB7, tickEvN, touchEvN]

/-- The execution of `rB7`. -/
def xClkB7 : Execution := Execution.ofList evsClkB7 (fun _ => 0) none

/-- Every event of the stores list is one of its four distinct events. -/
theorem evsClkB7_cases {i : Nat} {e : Ev} (h : evsClkB7[i]? = some e) :
    e = clockEvB7 ∨ e = tickEvN ∨ e = touchEvN ∨ e = storeEvB7 := by
  have hm : e ∈ evsClkB7 := List.mem_of_getElem? h
  simp only [evsClkB7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- NV:230 index `20` (`StoresWithinLabel`): the store of `rB7` writes
    clock data (top label) through the empty handle, whose cell has
    label `0`. -/
theorem k3m1_nv230_j20 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB7 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 20 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, hwallE, htcellE,
      _, hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code rB7 = elaborateText rB7 :=
    code_eq_elaborate hE (devices_printNil rB7_textOk rB7_ne)
  have hpc : (TCtl.init (M.code rB7) 0).pc = 0 := by
    show (M.code rB7).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB7_textOk rB7_ne 0 (by rfl)
  have hinstr0 : (M.code rB7).instr (TCtl.init (M.code rB7) 0).pc =
      some (.clock 2) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 0)
      (s := .clock (.num 2)) (by simp only [rB7S, List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil] using h0
  set t1 : TCtl := ((((TCtl.init (M.code rB7) 0).atJoin (M.code rB7).joinAt).put 2 0
    (joinLabel (1 <<< 64)
      ((TCtl.init (M.code rB7) 0).atJoin (M.code rB7).joinAt).ctlLab)).next) with ht1def
  have hpc1 : t1.pc = 1 := by
    show (TCtl.init (M.code rB7) 0).pc + 1 = 1
    rw [hpc]
  have hinstr1 : (M.code rB7).instr t1.pc =
      some (.store 0 0 2 .sc 0 1 none) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 1)
      (s := .store (.num 0) (.num 0) (.num 2) .sc 0 1 none)
      (by simp only [rB7S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none]
      using h0
  have hnoAlloc : ∀ {i c b s g o l p du shp : Nat} {kd : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      evsClkB7[i]? = some (.alloc c b s g o l kd p du ly shp) → False := by
    intro i c b s g o l p du shp kd ly hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoAccessEv : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      evsClkB7[i]? = some (.access hh e a d) →
        e.rf = none ∧ e.kind = .write ∧ e.ctx = 0 := by
    intro i hh e a d hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase
    · simp only [clockEvB7, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [storeEvB7, Ev.access.injEq] at hcase
      obtain ⟨-, rfl, -, -⟩ := hcase
      exact ⟨rfl, rfl, rfl⟩
  have hnoFault : ∀ {i l v : Nat}, evsClkB7[i]? = some (.fault l v) → False := by
    intro i l v hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoCrash : ∀ {i : Nat}, evsClkB7[i]? = some .crash → False := by
    intro i hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoNoise : ∀ {i cell w : Nat}, evsClkB7[i]? = some (.noise cell w) → False := by
    intro i cell w hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoWriteBack : ∀ {i l : Nat}, evsClkB7[i]? = some (.writeBack l) → False := by
    intro i l hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoPreempt : ∀ {i c c' : Nat} {hs : List Handle},
      evsClkB7[i]? = some (.preempt c c' hs) → False := by
    intro i c c' hs hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockWait : ∀ {i c l : Nat}, evsClkB7[i]? = some (.lockWait c l) → False := by
    intro i c l hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoJoin : ∀ {i c c' : Nat}, evsClkB7[i]? = some (.join c c') → False := by
    intro i c c' hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockAcquire : ∀ {i c l r : Nat},
      evsClkB7[i]? = some (.lockAcquire c l r) → False := by
    intro i c l r hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoRecv : ∀ {i c : Nat} {m : Message},
      evsClkB7[i]? = some (.recv c m) → False := by
    intro i c m hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSwitch : ∀ {i c d : Nat}, evsClkB7[i]? ≠ some (Ev.switchDomain c d) := by
    intro i c d hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSpawn : ∀ {i c₀ c d : Nat}, evsClkB7[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := evsClkB7_cases hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hctxOf : ∀ e ∈ evsClkB7, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsClkB7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsClkB7[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, xClkB7.DomainAt 0 i 0 :=
    fun i => domainAt_zero_ofList (fun j c d hi => hnoSwitch hi)
      (fun j c₀ c d hi => hnoSpawn hi) i
  have hu1 : xClkB7.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu4 : xClkB7.uarchAt 4 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hclock : ∃ dm, xClkB7.DomainAt 0 0 dm ∧
      (h.isolated dm = false → (0 : Nat) = h.wall (xClkB7.timelineBefore 0)) ∧
      (h.isolated dm = true → ∃ f : Nat → Nat,
        (∀ k c' d rd, k < 0 → xClkB7.event k = some (.tick c' d rd) →
          xClkB7.DomainAt c' k (f k)) ∧ (0 : Nat) = xClkB7.elapsedWith f dm 0) := by
    refine ⟨0, hdom 0, fun _ => ?_, fun _ => ?_⟩
    · show (0 : Nat) = h.wall []
      rw [hwallE]
      rfl
    · exact ⟨fun _ => 0, fun k _ _ _ hk => absurd hk (Nat.not_lt_zero k), rfl⟩
  have hemits0 : Emits xClkB7 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB7) 0).view ins')) 0 0
      ((TCtl.init (M.code rB7) 0).atJoin (M.code rB7).joinAt) (.clock 2) clockEvB7
      t1 :=
    Emits.clock 2 0 hclock
  have hemits1 : Emits xClkB7 h (fun ins' => h.dur ins' 0 (t1.view ins')) 0 3
      (t1.atJoin (M.code rB7).joinAt) (.store 0 0 2 .sc 0 1 none) storeEvB7
      ((t1.atJoin (M.code rB7).joinAt).next) := by
    convert Emits.store (x := xClkB7) (hw := h)
      (dur := fun ins' => h.dur ins' 0 (t1.view ins')) (c := 0) (i := 3)
      (t := (t1.atJoin (M.code rB7).joinAt))
      0 0 2 .sc 0 1 none none rfl using 2
    rw [ht1def]
    simp only [storeEvB7, hdur, joinLabel, TCtl.next, TCtl.atJoin, TCtl.put, TCtl.init,
      TCtl.addr, wrapLoc, ↓reduceIte, TCtl.ctlLab, List.filter_nil, List.foldl_nil,
      Nat.zero_or, Nat.or_zero, Nat.add_zero, Nat.zero_mod, noHandle,
      show ¬ (0 : Nat) = 2 by omega]
  have hthread : Thread xClkB7 (M.code rB7) h 0 (TCtl.init (M.code rB7) 0)
      (idxFrom 0 evsClkB7) :=
    thread_emit_tick_touch0 rfl hinstr0 hemits0 (hdom 0) hu1 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0)
      (thread_emit_tick_touch0 rfl hinstr1 hemits1 (hdom 3) hu4 (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0) (Thread.done _))
  have hout0 : (M.decl rB7).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB7S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB7_textOk rB7_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB7 c = 0 := by
    intro c
    show domainsOfText rB7 c = 0
    rw [show rB7 = printTextOf [] rB7S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB7_textOk rB7_ne]
    rfl
  have hdurable : durableOfText rB7 = none := by
    rw [show rB7 = printTextOf [] rB7S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB7_textOk rB7_ne]
    rfl
  have hrowsH : M.rowsHold rB7 h :=
    rowsHold_printNil hE rB7_textOk rB7_ne hplat hblind hholds
  have hexecs : M.execsB rB7 h xClkB7 :=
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
      (fun i c c' hs hi => hnoPreempt hi)
      (fun i c m hi => (hnoRecv hi).elim)
      (fun i hh e a d hi hout => by
        have hctx : e.ctx = 0 := (hnoAccessEv hi).2.2
        rw [hctx, hout0] at hout
        cases hout)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (hnoAlloc hi).elim)
  refine ⟨rB7, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB7_wellFormed, hrowsH, xClkB7, hexecs, ?_⟩
  intro hg
  have h20 : StoresWithinLabel xClkB7 := hg
  have hcell : xClkB7.CellLabel noHandle 0 :=
    Or.inr ⟨fun a s o l kd pu hc => by
      obtain ⟨c, du, ly, _, ha⟩ := hc
      exact hnoAlloc ha, rfl⟩
  have hflow := h20 3 noHandle ⟨0, .write, 0, .sc, 0, none, 1, 0, 1 <<< 64⟩ none 1 rfl rfl 0 hcell
  simp only [Nat.and_zero] at hflow
  have hpos : 0 < 1 <<< 64 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos (by omega) (Nat.two_pow_pos 64)
  exact (Nat.ne_of_gt hpos) hflow.symm

end Gabbro.Core.Goal.M1.RefAB3
