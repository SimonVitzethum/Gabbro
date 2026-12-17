module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB35
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The `Erasure` refutation (index `13`) on `rB13`: a secret-labelled
  clock value is stored through the allocated cell, and the context
  then switches domain with no erasure and no crash.
-/
/-- NV:230 index `13` (`Erasure`): the store at `8` writes secret data
    at the top label through the cell from the allocation at `2`, and
    the switch at `11` has no erasure, covering creation or fault
    between them and no crash. -/
theorem k3m1_nv230_j13 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB13 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 13 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, hwallE, htcellE,
      _, hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hrowsH : M.rowsHold rB13 h :=
    rowsHold_printNil hE rB13_textOk rB13_ne hplat hblind hholds
  have hcode : M.code rB13 = elaborateText rB13 :=
    code_eq_elaborate hE (devices_printNil rB13_textOk rB13_ne)
  have hpc : (TCtl.init (M.code rB13) 0).pc = 0 := by
    show (M.code rB13).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB13_textOk rB13_ne 0 (by rfl)
  have hinstr0 : (M.code rB13).instr (TCtl.init (M.code rB13) 0).pc =
      some (.const 0 512) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB13_textOk rB13_ne (i := 0)
      (s := .const (.num 0) 512) (by simp only [rB13S, List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand, List.length_nil] using h0
  set t1 : TCtl := ((((TCtl.init (M.code rB13) 0).atJoin (M.code rB13).joinAt).put 0 512
    ((TCtl.init (M.code rB13) 0).atJoin (M.code rB13).joinAt).ctlLab).next) with ht1def
  have hpc1 : t1.pc = 1 := by show (TCtl.init (M.code rB13) 0).pc + 1 = 1; rw [hpc]
  have hinstr1 : (M.code rB13).instr t1.pc =
      some (.allocS 1 3 0 1 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr rB13_textOk rB13_ne (i := 1)
      (s := .allocS (.num 1) (.num 3) (.num 0) 1 0 0 false)
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hreg0 : (t1.atJoin (M.code rB13).joinAt).reg 0 = 512 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte,
      show (512 : Nat) % 2 ^ 64 = 512 from rfl]
  have hlab0 : (t1.atJoin (M.code rB13).joinAt).lab 0 = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte, TCtl.init, TCtl.ctlLab,
      List.filter_nil, List.foldl_nil]
  have hctlLab1 : (t1.atJoin (M.code rB13).joinAt).ctlLab = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, TCtl.ctlLab, TCtl.init,
      List.filter_nil, List.foldl_nil]
  set t2 : TCtl := ({ (t1.atJoin (M.code rB13).joinAt) with
    cap := fun r => if r = 1 then (⟨0, 0, true⟩ : Handle)
      else (t1.atJoin (M.code rB13).joinAt).cap r,
    capLab := fun r => if r = 1 then
        joinLabel (joinLabel ((t1.atJoin (M.code rB13).joinAt).lab 0)
          ((t1.atJoin (M.code rB13).joinAt).ctlLab)) (xEraseB13.shapeAt 2)
      else (t1.atJoin (M.code rB13).joinAt).capLab r,
    pc := (t1.atJoin (M.code rB13).joinAt).pc + 1 }).put 3 1
    (joinLabel (joinLabel ((t1.atJoin (M.code rB13).joinAt).lab 0)
      ((t1.atJoin (M.code rB13).joinAt).ctlLab)) (xEraseB13.shapeAt 2)) with ht2def
  have hpc2 : t2.pc = 2 := by show t1.pc + 1 = 2; rw [hpc1]
  have hreg3t2 : ((t2).atJoin (M.code rB13).joinAt).reg 3 ≠ 0 := by
    show t2.reg 3 ≠ 0
    rw [ht2def]
    simp only [TCtl.put, ↓reduceIte]
    omega
  set t2b : TCtl := (t2.atJoin (M.code rB13).joinAt).branched 3 4 with ht2bdef
  have hpc2b : t2b.pc = 4 := rfl
  have hinstrB : (M.code rB13).instr t2.pc = some (.branch 3 4) := by
    rw [hpc2, hcode]
    have h0 := elaborateText_printTextOf_instr rB13_textOk rB13_ne (i := 2) (s := .branch (.num 3) 4)
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand, List.length_nil, show (0 : Nat) + 2 = 2 from rfl] using h0
  have hinstr2 : (M.code rB13).instr t2b.pc = some (.clock 2) := by
    rw [hpc2b, hcode]
    have h0 := elaborateText_printTextOf_instr rB13_textOk rB13_ne (i := 4) (s := .clock (.num 2))
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand, List.length_nil, show (0 : Nat) + 4 = 4 from rfl] using h0
  set t3 : TCtl := ((((t2b.atJoin (M.code rB13).joinAt).put 2 3
    (joinLabel (1 <<< 64) ((t2b.atJoin (M.code rB13).joinAt).ctlLab))).next)) with ht3def
  have hpc3 : t3.pc = 5 := by show t2b.pc + 1 = 5; rw [hpc2b]
  have hinstr3 : (M.code rB13).instr t3.pc =
      some (.store 1 0 2 .sc 0 1 none) := by
    rw [hpc3, hcode]
    have h0 := elaborateText_printTextOf_instr rB13_textOk rB13_ne (i := 5)
      (s := .store (.num 1) (.num 0) (.num 2) .sc 0 1 none)
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none,
      show (0 : Nat) + 5 = 5 from rfl] using h0
  set t4 : TCtl := (((t3.atJoin (M.code rB13).joinAt).next)) with ht4def
  have hpc4 : t4.pc = 6 := by show t3.pc + 1 = 6; rw [hpc3]
  have hinstr4 : (M.code rB13).instr t4.pc = some (.switchDomain 1) := by
    rw [hpc4, hcode]
    have h0 := elaborateText_printTextOf_instr rB13_textOk rB13_ne (i := 6) (s := .switchDomain 1)
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand, List.length_nil, show (0 : Nat) + 6 = 6 from rfl] using h0
  have hnoAllocEv : ∀ {i : Nat} {c b s g o l p du shp : Nat} {kd : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      evsEraseB13[i]? = some (.alloc c b s g o l kd p du ly shp) →
        i = 2 ∧ 0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro i c b s g o l p du shp kd ly hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [allocEvB13, Ev.alloc.injEq] at hcase
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcase
      refine ⟨rfl, by omega, ?_⟩
      have h512 := pow64_ge_512
      omega
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [clockEvB13, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [storeEvB13, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [switchEvB13, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hnoAccessEv : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      evsEraseB13[i]? = some (.access hh e a d) →
        e.rf = none ∧ e.kind = .write ∧ e.ctx = 0 := by
    intro i hh e a d hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [allocEvB13, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [clockEvB13, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [storeEvB13, Ev.access.injEq] at hcase
      obtain ⟨-, rfl, -, -⟩ := hcase
      exact ⟨rfl, rfl, rfl⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [switchEvB13, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hnoFault : ∀ {i l v : Nat}, evsEraseB13[i]? = some (.fault l v) → False := by
    intro i l v hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ <;>
      simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoCrash : ∀ {i : Nat}, evsEraseB13[i]? = some .crash → False := by
    intro i hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ <;>
      simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoNoise : ∀ {i cell w : Nat}, evsEraseB13[i]? = some (.noise cell w) → False := by
    intro i cell w hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ <;>
      simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoWriteBack : ∀ {i l : Nat}, evsEraseB13[i]? = some (.writeBack l) → False := by
    intro i l hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ <;>
      simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoPreempt : ∀ {i c c' : Nat} {hs : List Handle},
      evsEraseB13[i]? = some (.preempt c c' hs) → False := by
    intro i c c' hs hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ <;>
      simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoLockWait : ∀ {i c l : Nat}, evsEraseB13[i]? = some (.lockWait c l) → False := by
    intro i c l hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ <;>
      simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoJoin : ∀ {i c c' : Nat}, evsEraseB13[i]? = some (.join c c') → False := by
    intro i c c' hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ <;>
      simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoLockAcquire : ∀ {i c l r : Nat},
      evsEraseB13[i]? = some (.lockAcquire c l r) → False := by
    intro i c l r hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ <;>
      simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoRecv : ∀ {i c : Nat} {m : Message}, evsEraseB13[i]? = some (.recv c m) → False := by
    intro i c m hi
    have hc := evsEraseB13_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ <;>
      simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hctxOf : ∀ e ∈ evsEraseB13, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsEraseB13, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsEraseB13[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, i ≤ 13 → xEraseB13.DomainAt 0 i 0 := by
    intro i hi
    refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
    · intro s d' hpo hs
      have hc := evsEraseB13_cases hs
      rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
        ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ |
        ⟨-, hcase⟩
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [allocEvB13, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [clockEvB13, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [storeEvB13, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · have hlt : 13 < i := hpo.1
        exact absurd hlt (by omega)
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, touchEvB11, reduceCtorEq] at hcase
    · intro s c₀ d' hs _
      have hc := evsEraseB13_cases hs
      rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
        ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
        ⟨-, hcase⟩ <;>
        simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, spawnEvB11, Ev.spawn.injEq,
          tickEvN, touchEvN, reduceCtorEq, false_and, and_false] at hcase
  have hu0 : xEraseB13.uarchAt 0 (h.timingCell 0) = 0 := rfl
  have hu3 : xEraseB13.uarchAt 3 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hu6 : xEraseB13.uarchAt 6 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hu9 : xEraseB13.uarchAt 9 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hu12 : xEraseB13.uarchAt 12 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hu8 : xEraseB13.uarchAt 8 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hu11 : xEraseB13.uarchAt 11 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hu14 : xEraseB13.uarchAt 14 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hclock : ∃ dm, xEraseB13.DomainAt 0 7 dm ∧
      (h.isolated dm = false → (3 : Nat) = h.wall (xEraseB13.timelineBefore 7)) ∧
      (h.isolated dm = true → ∃ f : Nat → Nat,
        (∀ k c' d rd, k < 7 → xEraseB13.event k = some (.tick c' d rd) →
          xEraseB13.DomainAt c' k (f k)) ∧ (3 : Nat) = xEraseB13.elapsedWith f dm 7) := by
    refine ⟨0, hdom 7 (by omega), fun _ => ?_, fun _ => ?_⟩
    · rw [hwallE]
      rfl
    · refine ⟨fun _ => 0, ?_, rfl⟩
      intro k c' d rd hk hev
      have hc := evsEraseB13_cases hev
      rcases hc with ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ |
        ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨-, hcase⟩
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 0 (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [allocEvB13, reduceCtorEq] at hcase
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 3 (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 5 (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [clockEvB13, reduceCtorEq] at hcase
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 8 (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [storeEvB13, reduceCtorEq] at hcase
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 11 (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [switchEvB13, reduceCtorEq] at hcase
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 14 (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcase
<<<<<<< HEAD
  have hl3t2 : t2.lab 3 = 0 := by
    rw [ht2def]
    simp only [TCtl.put, ↓reduceIte, if_true, TCtl.atJoin, ht1def, TCtl.next, TCtl.put, TCtl.init,
      TCtl.ctlLab, List.filter_nil, List.foldl_nil, joinLabel_zero_right,
      show xEraseB13.shapeAt 2 = 0 from rfl]
  have hctl2b : t2b.ctl = [(0, 2)] := by
    rw [ht2bdef]
    simp only [TCtl.branched, TCtl.atJoin, ht2def, ht1def, TCtl.next, TCtl.put, TCtl.init,
      TCtl.ctlLab, List.filter_nil, List.foldl_cons, List.foldl_nil, ↓reduceIte, if_true,
      List.find?_nil, Option.map_none, Option.getD_none, hl3t2, Nat.or_zero,
      joinLabel_zero_right, show xEraseB13.shapeAt 2 = 0 from rfl,
      show (M.code rB13).entry 0 = 0 from hpc]
=======
  have hlab0 : (t1.atJoin (M.code rB13).joinAt).lab 0 = 0 := rfl
  have hctl0 : (t1.atJoin (M.code rB13).joinAt).ctlLab = 0 := rfl; have hshape2 : xEraseB13.shapeAt 2 = 0 := rfl
  have hl3t2 : t2.lab 3 = 0 := by
    rw [ht2def]
    simp only [TCtl.put, ↓reduceIte, if_true, TCtl.atJoin, ht1def, TCtl.next, TCtl.put, TCtl.init,
      TCtl.ctlLab, List.filter_nil, List.foldl_nil, joinLabel_zero_right, hshape2]
  have hctl2b : t2b.ctl = [(0, 2)] := by
    rw [ht2bdef]
    simp only [TCtl.branched, TCtl.atJoin, ht2def, ht1def, TCtl.next, TCtl.put, TCtl.init, TCtl.ctlLab,
      List.filter_nil, List.foldl_cons, List.foldl_nil, ↓reduceIte, if_true, List.find?_nil, joinLabel_zero_right,
      Option.map_none, Option.getD_none, hl3t2, hshape2, Nat.or_zero, show (M.code rB13).entry 0 = 0 from hpc]
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
  have hj2 : (M.code rB13).joinAt 2 = some 7 := by rw [hcode]; exact rB13_joinAt2
  have hatJoin2b : ((t2b).atJoin (M.code rB13).joinAt).ctl = [(0, 2)] := by
    show List.filter (fun e => (M.code rB13).joinAt e.2 != some t2b.pc) t2b.ctl = [(0, 2)]
    simp only [hctl2b, List.filter_cons, List.filter_nil, hj2, hpc2b]; rfl
  have hctlLab2b : ((t2b).atJoin (M.code rB13).joinAt).ctlLab = 0 := by
<<<<<<< HEAD
    show List.foldl (fun a e => a ||| e.1) 0 (((t2b).atJoin (M.code rB13).joinAt).ctl) = 0
    rw [hatJoin2b]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]
  have hctl3 : t3.ctl = [(0, 2)] := hatJoin2b
  have hatJoin3 : ((t3).atJoin (M.code rB13).joinAt).ctl = [(0, 2)] := by
    show List.filter (fun e => (M.code rB13).joinAt e.2 != some t3.pc) t3.ctl = [(0, 2)]
    simp only [hctl3, List.filter_cons, List.filter_nil, hj2, hpc3]; rfl
  have hctlLab3 : ((t3).atJoin (M.code rB13).joinAt).ctlLab = 0 := by
    show List.foldl (fun a e => a ||| e.1) 0 (((t3).atJoin (M.code rB13).joinAt).ctl) = 0
    rw [hatJoin3]
=======
    show List.foldl (fun a e => a ||| e.1) 0 (((t2b).atJoin (M.code rB13).joinAt).ctl) = 0; rw [hatJoin2b]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]
  have hctl3 : t3.ctl = [(0, 2)] := hatJoin2b; have hatJoin3 : ((t3).atJoin (M.code rB13).joinAt).ctl = [(0, 2)] := by
    show List.filter (fun e => (M.code rB13).joinAt e.2 != some t3.pc) t3.ctl = [(0, 2)]
    simp only [hctl3, List.filter_cons, List.filter_nil, hj2, hpc3]; rfl
  have hctlLab3 : ((t3).atJoin (M.code rB13).joinAt).ctlLab = 0 := by
    show List.foldl (fun a e => a ||| e.1) 0 (((t3).atJoin (M.code rB13).joinAt).ctl) = 0; rw [hatJoin3]
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]
  have hemits1 : Emits xEraseB13 h (fun ins' => h.dur ins' 0 (t1.view ins')) 0 2
      (t1.atJoin (M.code rB13).joinAt) (.allocS 1 3 0 1 0 0 (fun _ => some (0, 1)) false)
      allocEvB13 t2 := by
    rw [ht2def]
    convert Emits.allocS (x := xEraseB13) (hw := h)
      (dur := fun ins' => h.dur ins' 0 (t1.view ins')) (c := 0) (i := 2)
      (t := (t1.atJoin (M.code rB13).joinAt))
      1 3 0 1 0 0 (fun _ => some (0, 1)) false 0 0 0 (hdom 2 (by omega))
      (by rw [hreg0]; omega) (fun _ _ => rfl)
      (by rw [hreg0]; have h512 := pow64_ge_512; omega)
      (by
        intro b n hc
        rw [show xEraseB13.durRegion = none from rfl] at hc
        cases hc)
      rfl using 2
<<<<<<< HEAD
    simp only [allocEvB13, hdur, hreg0, hlab0, hctlLab1, cellKindOf, CellKind.withExec,
      joinLabel_zero_right, joinLabel_zero_left, show xEraseB13.shapeAt 2 = 0 from rfl]
=======
    all_goals simp only [allocEvB13, hdur, hreg0, cellKindOf, CellKind.withExec, hlab0,
      hctl0, hshape2, joinLabel, Nat.or_zero, Nat.zero_or]
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
  have hemits2 : Emits xEraseB13 h (fun ins' => h.dur ins' 0 (t2b.view ins')) 0 7
      (t2b.atJoin (M.code rB13).joinAt) (.clock 2) clockEvB13 t3 :=
    Emits.clock 2 3 hclock
  have hemits3 : Emits xEraseB13 h (fun ins' => h.dur ins' 0 (t3.view ins')) 0 10
      (t3.atJoin (M.code rB13).joinAt) (.store 1 0 2 .sc 0 1 none) storeEvB13
      ((t3.atJoin (M.code rB13).joinAt).next) := by
    convert Emits.store (x := xEraseB13) (hw := h)
      (dur := fun ins' => h.dur ins' 0 (t3.view ins')) (c := 0) (i := 10)
      (t := (t3.atJoin (M.code rB13).joinAt))
      1 0 2 .sc 0 1 none none rfl using 2
    rw [ht3def, ht2bdef, ht2def, ht1def]
    simp only [storeEvB13, hdur, joinLabel, TCtl.next, TCtl.atJoin, TCtl.branched, TCtl.put,
      TCtl.init, TCtl.addr, wrapLoc, ↓reduceIte, if_true, TCtl.ctlLab, List.filter_cons,
      List.filter_nil, List.foldl_cons, List.foldl_nil, List.find?_nil, Option.map_none,
<<<<<<< HEAD
      Option.getD_none, hj2, hpc2b, hpc3, hl3t2, show xEraseB13.shapeAt 2 = 0 from rfl,
=======
      Option.getD_none, hj2, hpc2b, hpc3, hl3t2, hshape2,
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      show ((some (7 : Nat)) != some 4) = true from rfl,
      show ((some (7 : Nat)) != some 5) = true from rfl,
      Nat.zero_or, Nat.or_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mod, Nat.or_self,
      joinLabel_zero_right,
      show (512 : Nat) % 2 ^ 64 = 512 from rfl, show (3 : Nat) % 2 ^ 64 = 3 from rfl,
      show ¬ (0 : Nat) = 2 by omega, show ¬ (2 : Nat) = 1 by omega,
      show ¬ (1 : Nat) = 2 by omega, show ¬ (0 : Nat) = 1 by omega,
      show ¬ (0 : Nat) = 3 by omega, show ¬ (2 : Nat) = 3 by omega,
      show (M.code rB13).entry 0 = 0 from hpc]
  have hemits4 : Emits xEraseB13 h (fun ins' => h.dur ins' 0 (t4.view ins')) 0 13
      (t4.atJoin (M.code rB13).joinAt) (.switchDomain 1) switchEvB13
      (((t4.atJoin (M.code rB13).joinAt)).cleared) :=
    Emits.switchDomain 1
  have hthread : Thread xEraseB13 (M.code rB13) h 0 (TCtl.init (M.code rB13) 0)
      (idxFrom 0 evsEraseB13) :=
    thread_silent_tick_touch0 rfl hinstr0 (Silent.const 0 512) (hdom 0 (by omega)) hu0
      (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
      (thread_emit_tick_touch0 rfl hinstr1 hemits1 (hdom 2 (by omega)) hu3 (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0)
        (thread_silent_tick_touch0 rfl hinstrB (Silent.branchTaken 3 4 hreg3t2) (hdom 5 (by omega))
          hu6 (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
          (thread_emit_tick_touch0 rfl hinstr2 hemits2 (hdom 7 (by omega)) hu8 (hdur _ _ _) rfl
            (htouch _ _ _) (tcell 0)
            (thread_emit_tick_touch0 rfl hinstr3 hemits3 ((hdom 10 (by omega))) hu11
              (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
              (thread_emit_tick_touch0 rfl hinstr4 hemits4 ((hdom 13 (by omega))) hu14
                (hdur _ _ _) rfl (htouch _ _ _) (tcell 0) (Thread.done _))))))
  have hout0 : (M.decl rB13).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB13S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB13_textOk
      rB13_ne]
    rfl
  have houtall : ∀ c, (M.decl rB13).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] rB13S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB13_textOk
      rB13_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB13 c = 0 := by
    intro c
    show domainsOfText rB13 c = 0
    rw [show rB13 = printTextOf [] rB13S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB13_textOk
        rB13_ne]
    rfl
  have hdurable : durableOfText rB13 = none := by
    rw [show rB13 = printTextOf [] rB13S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB13_textOk
        rB13_ne]
    rfl
  have hexecs : M.execsB rB13 h xEraseB13 :=
    execsB_of_classified_ctx0_out0 hmcaE hdoms hdurable hout0 hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified_alloc_access ofList_wellFormed_any
        (fun hi => hnoCrash hi) (fun hi => hnoLockWait hi) (fun hi => hnoJoin hi)
        (fun hi => hnoLockAcquire hi) (fun hi => hnoAllocEv hi)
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
      (fun i c base size gen owner label kind purpose du ly shp hi hout =>
        absurd hout (by rw [houtall c]; exact Bool.false_ne_true))
  refine ⟨rB13, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB13_wellFormed, hrowsH, (hholds 3 List.mem_cons_self), xEraseB13, hexecs, ?_⟩
  intro hg
  have h13 : Erasure xEraseB13 (M.decl rB13).outside := hg
  have hpos : 0 < 1 <<< 64 := by rw [Nat.shiftLeft_eq]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos 64)
  have hcon := h13.1 13 0 1 rfl 0 (hdom 13 (by omega)) 10 ⟨0, 0, true⟩
    ⟨0, .write, 512, .sc, 3, none, 1, 0, 1 <<< 64⟩ none 1 rfl rfl hpos
    (hdom 10 (by omega)) (by omega)
  rcases hcon with hleft | hright
  · obtain ⟨z, hz⟩ := hleft
    rcases hz with hz | hz
    · obtain ⟨⟨c, hh, hez, -⟩, hb1, hb2⟩ := hz
      have hz1 : 10 < z := ofList_wellFormed_any.hbForward 10 z hb1
      have hz2 : z < 13 := ofList_wellFormed_any.hbForward z 13 hb2
      interval_cases z <;>
        first
          | (rw [show xEraseB13.event 11 = some tickEvN from rfl] at hez
             simp only [tickEvN, Option.some.injEq, reduceCtorEq] at hez)
          | (rw [show xEraseB13.event 12 = some touchEvN from rfl] at hez
             simp only [touchEvN, Option.some.injEq, reduceCtorEq] at hez)
    · obtain ⟨hz1, hzw, hzi⟩ := hz
      rcases hz1 with hz1 | hz1
      · obtain ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, hez, -, -, -⟩ := hz1
<<<<<<< HEAD
        have hz1' : 10 < z := hzw
        have hc := evsEraseB13_cases hez
        rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · omega
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [clockEvB13, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [storeEvB13, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [switchEvB13, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
=======
        interval_cases z <;>
          first
            | (rw [show xEraseB13.event 11 = some tickEvN from rfl] at hez
               simp only [tickEvN, Option.some.injEq, reduceCtorEq] at hez)
            | (rw [show xEraseB13.event 12 = some touchEvN from rfl] at hez
               simp only [touchEvN, Option.some.injEq, reduceCtorEq] at hez)
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      · obtain ⟨v, hfault, -⟩ := hz1
        have hfev : xEraseB13.event z = some (.fault 512 v) := hfault
        have hc := evsEraseB13_cases hfev
        rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
          simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
            reduceCtorEq] at hcase
  · obtain ⟨hcrash, -⟩ := hright
    obtain ⟨k, hkcrash, -, -⟩ := hcrash
    exact hnoCrash hkcrash

end Gabbro.Core.Goal.M1.RefAB3
