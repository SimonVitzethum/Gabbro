module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB17

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The stores refuter theorem for `rB7` (from `ListsB17`): the store of
  clock data through the allocated label-`0` cell breaks
  `StoresWithinLabel` (NV:230 index `20`).
-/

/-- NV:230 index `20` (`StoresWithinLabel`): the store of `rB7` writes
    clock data (top label) through the allocated handle, whose cell has
    label `0`. -/
theorem k3m1_nv230_j20 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB7 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 20 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, hwallE, htcellE,
      _, hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun ins w v => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code rB7 = elaborateText rB7 :=
    code_eq_elaborate hE (devices_printNil rB7_textOk rB7_ne)
  have hpc : (TCtl.init (M.code rB7) 0).pc = 0 := by
    show (M.code rB7).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB7_textOk rB7_ne 0 (by rfl)
  have hinstr0 : (M.code rB7).instr (TCtl.init (M.code rB7) 0).pc =
      some (.const 3 512) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 0)
      (s := .const (.num 3) 512) (by simp only [rB7S, List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil] using h0
  set t1 : TCtl := ((((TCtl.init (M.code rB7) 0).atJoin (M.code rB7).joinAt).put 3 512
    ((TCtl.init (M.code rB7) 0).atJoin (M.code rB7).joinAt).ctlLab).next) with ht1def
  have hpc1 : t1.pc = 1 := by
    show (TCtl.init (M.code rB7) 0).pc + 1 = 1
    rw [hpc]
  have hinstr1 : (M.code rB7).instr t1.pc =
      some (.allocS 0 4 3 0 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 1)
      (s := .allocS (.num 0) (.num 4) (.num 3) 0 0 0 false)
      (by simp only [rB7S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 1 = 1 from rfl] using h0
  have hreg3 : (t1.atJoin (M.code rB7).joinAt).reg 3 = 512 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte,
      show (512 : Nat) % 2 ^ 64 = 512 from rfl]
  have hlab3 : (t1.atJoin (M.code rB7).joinAt).lab 3 = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte, TCtl.init, TCtl.ctlLab,
      List.filter_nil, List.foldl_nil]
  have hctlLab1 : (t1.atJoin (M.code rB7).joinAt).ctlLab = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, TCtl.ctlLab, TCtl.init,
      List.filter_nil, List.foldl_nil]
  set t2 : TCtl := ({ (t1.atJoin (M.code rB7).joinAt) with
    cap := fun r => if r = 0 then (⟨0, 0, true⟩ : Handle)
      else (t1.atJoin (M.code rB7).joinAt).cap r,
    capLab := fun r => if r = 0 then
        joinLabel (joinLabel ((t1.atJoin (M.code rB7).joinAt).lab 3)
          ((t1.atJoin (M.code rB7).joinAt).ctlLab)) (xClkB7.shapeAt 2)
      else (t1.atJoin (M.code rB7).joinAt).capLab r,
    pc := (t1.atJoin (M.code rB7).joinAt).pc + 1 }).put 4 1
    (joinLabel (joinLabel ((t1.atJoin (M.code rB7).joinAt).lab 3)
      ((t1.atJoin (M.code rB7).joinAt).ctlLab)) (xClkB7.shapeAt 2)) with ht2def
  have hpc2 : t2.pc = 2 := by show t1.pc + 1 = 2; rw [hpc1]
  have hreg4t2 : ((t2).atJoin (M.code rB7).joinAt).reg 4 ≠ 0 := by
    show t2.reg 4 ≠ 0
    rw [ht2def]
    simp only [TCtl.put, ↓reduceIte]
    omega
  set t2b : TCtl := (t2.atJoin (M.code rB7).joinAt).branched 4 4 with ht2bdef
  have hpc2b : t2b.pc = 4 := rfl
  have hinstrB : (M.code rB7).instr t2.pc = some (.branch 4 4) := by
    rw [hpc2, hcode]
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 2)
      (s := .branch (.num 4) 4)
      (by simp only [rB7S, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 2 = 2 from rfl] using h0
  have hinstr2 : (M.code rB7).instr t2b.pc = some (.clock 2) := by
    rw [hpc2b, hcode]
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 4)
      (s := .clock (.num 2))
      (by simp only [rB7S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 4 = 4 from rfl] using h0
  set t3 : TCtl := ((((t2b.atJoin (M.code rB7).joinAt).put 2 3
    (joinLabel (1 <<< 64) ((t2b.atJoin (M.code rB7).joinAt).ctlLab))).next)) with ht3def
  have hpc3 : t3.pc = 5 := by show t2b.pc + 1 = 5; rw [hpc2b]
  have hinstr3 : (M.code rB7).instr t3.pc =
      some (.store 0 0 2 .sc 0 1 none) := by
    rw [hpc3, hcode]
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 5)
      (s := .store (.num 0) (.num 0) (.num 2) .sc 0 1 none)
      (by simp only [rB7S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none,
      show (0 : Nat) + 5 = 5 from rfl] using h0
  have hnoAllocEv : ∀ {i : Nat} {c b s g o l p du shp : Nat} {kd : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      evsClkB7[i]? = some (.alloc c b s g o l kd p du ly shp) →
        i = 2 ∧ 0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro i c b s g o l p du shp kd ly hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [allocEvB7, Ev.alloc.injEq] at hcase
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcase
      refine ⟨rfl, by omega, ?_⟩
      have h512 := pow64_ge_512
      omega
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [clockEvB7, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [storeEvB7, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hnoAccessEv : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      evsClkB7[i]? = some (.access hh e a d) →
        e.rf = none ∧ e.kind = .write ∧ e.ctx = 0 := by
    intro i hh e a d hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [allocEvB7, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [clockEvB7, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [storeEvB7, Ev.access.injEq] at hcase
      obtain ⟨-, rfl, -, -⟩ := hcase
      exact ⟨rfl, rfl, rfl⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hnoFault : ∀ {i l v : Nat}, evsClkB7[i]? = some (.fault l v) → False := by
    intro i l v hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoCrash : ∀ {i : Nat}, evsClkB7[i]? = some .crash → False := by
    intro i hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoNoise : ∀ {i cell w : Nat}, evsClkB7[i]? = some (.noise cell w) → False := by
    intro i cell w hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoWriteBack : ∀ {i l : Nat}, evsClkB7[i]? = some (.writeBack l) → False := by
    intro i l hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDrain : ∀ {i l : Nat}, evsClkB7[i]? = some (.drainDev l) → False := by
    intro i l hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDevWrite : ∀ {i : Nat} {hh : Handle} {e : Event}, evsClkB7[i]? = some (.devWrite hh e) → False := by
    intro i hh e hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoPreempt : ∀ {i c c' : Nat} {hs : List Handle} shp,
      evsClkB7[i]? = some (.preempt c c' hs shp) → False := by
    intro i c c' hs hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockWait : ∀ {i c l : Nat}, evsClkB7[i]? = some (.lockWait c l) → False := by
    intro i c l hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoJoin : ∀ {i c c' : Nat}, evsClkB7[i]? = some (.join c c') → False := by
    intro i c c' hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockAcquire : ∀ {i c l r : Nat},
      evsClkB7[i]? = some (.lockAcquire c l r) → False := by
    intro i c l r hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoRecv : ∀ {i c : Nat} {m : Message}, evsClkB7[i]? = some (.recv c m) → False := by
    intro i c m hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSwitch : ∀ {i c d : Nat} shp, evsClkB7[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSpawn : ∀ {i c₀ c d : Nat}, evsClkB7[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := evsClkB7_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEvB7, clockEvB7, storeEvB7, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hctxOf : ∀ e ∈ evsClkB7, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsClkB7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsClkB7[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, xClkB7.DomainAt 0 i 0 :=
    fun i => domainAt_zero_ofList (fun j c d hi => hnoSwitch hi)
      (fun j c₀ c d hi => hnoSpawn hi) i
  have hu0 : xClkB7.uarchAt 0 (h.timingCell 0) = 0 := rfl
  have hu3 : xClkB7.uarchAt 3 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hu5 : xClkB7.uarchAt 5 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hu8 : xClkB7.uarchAt 8 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hu11 : xClkB7.uarchAt 11 (h.timingCell 0) = 0 := by rw [tcell 0]; rfl
  have hclock : ∃ dm, xClkB7.DomainAt 0 7 dm ∧
      (h.isolated dm = false → (3 : Nat) = h.wall (xClkB7.timelineBefore 7)) ∧
      (h.isolated dm = true → ∃ f : Nat → Nat,
        (∀ k c' d rd, k < 7 → xClkB7.event k = some (.tick c' d rd) →
          xClkB7.DomainAt c' k (f k)) ∧ (3 : Nat) = xClkB7.elapsedWith f dm 7) := by
    refine ⟨0, hdom 7, fun _ => ?_, fun _ => ?_⟩
    · rw [hwallE]
      rfl
    · refine ⟨fun _ => 0, ?_, rfl⟩
      intro k c' d rd hk hev
      have hc := evsClkB7_cases hev
      rcases hc with ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 0
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [allocEvB7, reduceCtorEq] at hcase
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 3
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 5
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [clockEvB7, reduceCtorEq] at hcase
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 8
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [storeEvB7, reduceCtorEq] at hcase
      · simp only [tickEvN, Ev.tick.injEq] at hcase
        obtain ⟨rfl, -, -⟩ := hcase
        exact hdom 11
      · simp only [touchEvN, reduceCtorEq] at hcase
  have hl4t2 : t2.lab 4 = 0 := by
    rw [ht2def]
    simp only [TCtl.put, ↓reduceIte, if_true, TCtl.atJoin, ht1def, TCtl.next, TCtl.put, TCtl.init,
      TCtl.ctlLab, List.filter_nil, List.foldl_nil, joinLabel_zero_right,
      show xClkB7.shapeAt 2 = 0 from rfl]
  have hctl2b : t2b.ctl = [(0, 2)] := by
    rw [ht2bdef]
    simp only [TCtl.branched, TCtl.atJoin, ht2def, ht1def, TCtl.next, TCtl.put, TCtl.init,
      TCtl.ctlLab, List.filter_nil, List.foldl_cons, List.foldl_nil, ↓reduceIte, if_true,
      List.find?_nil, Option.map_none, Option.getD_none, hl4t2, Nat.or_zero,
      joinLabel_zero_right, show xClkB7.shapeAt 2 = 0 from rfl,
      show (M.code rB7).entry 0 = 0 from hpc]
  have hj2 : (M.code rB7).joinAt 2 = some 6 := by rw [hcode]; exact rB7_joinAt2
  have hatJoin2b : ((t2b).atJoin (M.code rB7).joinAt).ctl = [(0, 2)] := by
    show List.filter (fun e => (M.code rB7).joinAt e.2 != some t2b.pc) t2b.ctl = [(0, 2)]
    simp only [hctl2b, List.filter_cons, List.filter_nil, hj2, hpc2b]; rfl
  have hctlLab2b : ((t2b).atJoin (M.code rB7).joinAt).ctlLab = 0 := by
    show List.foldl (fun a e => a ||| e.1) 0 (((t2b).atJoin (M.code rB7).joinAt).ctl) = 0
    rw [hatJoin2b]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]
  have hctl3 : t3.ctl = [(0, 2)] := hatJoin2b
  have hatJoin3 : ((t3).atJoin (M.code rB7).joinAt).ctl = [(0, 2)] := by
    show List.filter (fun e => (M.code rB7).joinAt e.2 != some t3.pc) t3.ctl = [(0, 2)]
    simp only [hctl3, List.filter_cons, List.filter_nil, hj2, hpc3]; rfl
  have hctlLab3 : ((t3).atJoin (M.code rB7).joinAt).ctlLab = 0 := by
    show List.foldl (fun a e => a ||| e.1) 0 (((t3).atJoin (M.code rB7).joinAt).ctl) = 0
    rw [hatJoin3]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]
  have hemits1 : Emits xClkB7 h (fun ins' => h.dur ins' 0 (t1.view ins')) 0 2
      (t1.atJoin (M.code rB7).joinAt) (.allocS 0 4 3 0 0 0 (fun _ => some (0, 1)) false)
      allocEvB7 t2 := by
    rw [ht2def]
    convert Emits.allocS (x := xClkB7) (hw := h)
      (dur := fun ins' => h.dur ins' 0 (t1.view ins')) (c := 0) (i := 2)
      (t := (t1.atJoin (M.code rB7).joinAt))
      0 4 3 0 0 0 (fun _ => some (0, 1)) false 0 0 0 (hdom 2)
      (by rw [hreg3]; omega) (fun _ _ => rfl)
      (by rw [hreg3]; have h512 := pow64_ge_512; omega)
      (by
        intro b n hc
        rw [show xClkB7.durRegion = none from rfl] at hc
        cases hc)
      rfl using 2
    simp only [allocEvB7, hdur, hreg3, hlab3, hctlLab1, cellKindOf, CellKind.withExec,
      joinLabel_zero_right, joinLabel_zero_left, show xClkB7.shapeAt 2 = 0 from rfl]
  have hemits2 : Emits xClkB7 h (fun ins' => h.dur ins' 0 (t2b.view ins')) 0 7
      (t2b.atJoin (M.code rB7).joinAt) (.clock 2) clockEvB7 t3 :=
    Emits.clock 2 3 hclock
  have hemits3 : Emits xClkB7 h (fun ins' => h.dur ins' 0 (t3.view ins')) 0 10
      (t3.atJoin (M.code rB7).joinAt) (.store 0 0 2 .sc 0 1 none) storeEvB7
      ((t3.atJoin (M.code rB7).joinAt).next) := by
    convert Emits.store (x := xClkB7) (hw := h)
      (dur := fun ins' => h.dur ins' 0 (t3.view ins')) (c := 0) (i := 10)
      (t := (t3.atJoin (M.code rB7).joinAt))
      0 0 2 .sc 0 1 none none rfl using 2
    rw [ht3def, ht2bdef, ht2def, ht1def]
    simp only [storeEvB7, hdur, joinLabel, TCtl.next, TCtl.atJoin, TCtl.branched, TCtl.put,
      TCtl.init, TCtl.addr, wrapLoc, ↓reduceIte, if_true, TCtl.ctlLab, List.filter_cons,
      List.filter_nil, List.foldl_cons, List.foldl_nil, List.find?_nil, Option.map_none,
      Option.getD_none, hj2, hpc2b, hpc3, hl4t2, show xClkB7.shapeAt 2 = 0 from rfl,
      show ((some (6 : Nat)) != some 4) = true from rfl,
      show ((some (6 : Nat)) != some 5) = true from rfl,
      Nat.zero_or, Nat.or_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mod, Nat.or_self,
      joinLabel_zero_right,
      show (512 : Nat) % 2 ^ 64 = 512 from rfl, show (3 : Nat) % 2 ^ 64 = 3 from rfl,
      show ¬ (0 : Nat) = 2 by omega, show ¬ (0 : Nat) = 3 by omega,
      show ¬ (0 : Nat) = 4 by omega, show ¬ (2 : Nat) = 0 by omega,
      show ¬ (2 : Nat) = 3 by omega, show ¬ (2 : Nat) = 4 by omega,
      show ¬ (3 : Nat) = 0 by omega, show ¬ (3 : Nat) = 2 by omega,
      show ¬ (3 : Nat) = 4 by omega, show ¬ (4 : Nat) = 0 by omega,
      show ¬ (4 : Nat) = 2 by omega, show ¬ (4 : Nat) = 3 by omega,
      show (M.code rB7).entry 0 = 0 from hpc]
  have hthread : Thread xClkB7 (M.code rB7) h 0 (TCtl.init (M.code rB7) 0)
      (idxFrom 0 evsClkB7) :=
    thread_silent_tick_touch0 rfl hinstr0 (Silent.const 3 512) (hdom 0) hu0
      (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
      (thread_emit_tick_touch0 rfl hinstr1 hemits1 (hdom 2) hu3 (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0)
        (thread_silent_tick_touch0 rfl hinstrB (Silent.branchTaken 4 4 hreg4t2) (hdom 5)
          hu5 (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
          (thread_emit_tick_touch0 rfl hinstr2 hemits2 (hdom 7) hu8 (hdur _ _ _) rfl
            (htouch _ _ _) (tcell 0)
            (thread_emit_tick_touch0 rfl hinstr3 hemits3 (hdom 10) hu11
              (hdur _ _ _) rfl (htouch _ _ _) (tcell 0) (Thread.done _)))))
  have hout0 : (M.decl rB7).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB7S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB7_textOk
      rB7_ne]
    rfl
  have houtall : ∀ c, (M.decl rB7).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] rB7S)).outside c = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB7_textOk
      rB7_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB7 c = 0 := by
    intro c
    show domainsOfText rB7 c = 0
    rw [show rB7 = printTextOf [] rB7S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB7_textOk
        rB7_ne]
    rfl
  have hdurable : durableOfText rB7 = none := by
    rw [show rB7 = printTextOf [] rB7S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB7_textOk
        rB7_ne]
    rfl
  have hrowsH : M.rowsHold rB7 h :=
    rowsHold_printNil hE rB7_textOk rB7_ne hplat hblind hholds
  have hexecs : M.execsB rB7 h xClkB7 :=
    execsB_of_classified_ctx0_out0 hmcaE hdoms hdurable hout0 hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_alloc_access_b7 ofList_wellFormed_any
        (fun hi => hnoCrash hi) (fun hi => hnoLockWait hi) (fun hi => hnoJoin hi)
        (fun hi => hnoLockAcquire hi) (fun hi => hnoAllocEv hi)
        (fun hi => ⟨(hnoAccessEv hi).1, (hnoAccessEv hi).2.1⟩))
      (fun i l v hi => hnoFault hi)
      (fun i hi => hnoCrash hi)
      (fun i cell w hi => hnoNoise hi)
      (fun i l hi => hnoWriteBack hi)
      (fun i l hi => hnoDrain hi)
      (fun i hh e hi => hnoDevWrite hi)
      (fun i c c' hs hi => hnoPreempt hi)
      (fun i c m hi => (hnoRecv hi).elim)
      (fun i hh e a d hi hout => by
        have hctx : e.ctx = 0 := (hnoAccessEv hi).2.2
        rw [hctx, hout0] at hout
        cases hout)
      (fun i c base size gen owner label kind purpose du ly shp hi hout =>
        absurd hout (by rw [houtall c]; exact Bool.false_ne_true))
  refine ⟨rB7, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB7_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xClkB7, hexecs, ?_⟩
  intro hg
  have h20 : StoresWithinLabel xClkB7 := hg
  have hcell : xClkB7.CellLabel 10 ⟨0, 0, true⟩ 0 :=
    Or.inl ⟨2, 512, 0, .data, 0, .live, ⟨0, 1, (fun _ => some (0, 1)), 0, rfl⟩, rfl,
      fun h => by cases h⟩
  have hflow := h20 10 ⟨0, 0, true⟩ ⟨0, .write, 0, .sc, 3, none, 1, 0, 1 <<< 64⟩ none 1 rfl rfl 0 hcell
  simp only [Nat.and_zero] at hflow
  have hpos : 0 < 1 <<< 64 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos (by omega) (Nat.two_pow_pos 64)
  exact (Nat.ne_of_gt hpos) hflow.symm


end Gabbro.Core.Goal.M1.RefAB3
