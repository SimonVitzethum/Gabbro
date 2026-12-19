module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB15
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  Runtime consistency of a classified execution with one allocation of
  positive size inside the address word and no access, crash, lock wait,
  join or lock acquisition; then the `MemoryWithin` refutation (index
  `19`) on the allocation text `r16`, whose `512`-word cell exceeds the
  limit of `1`.
-/

/-- Runtime consistency when the only allocation stands at index `k0`,
    every allocation has positive size inside the address word, and
    there is no access, crash, lock wait, join or lock acquisition. -/
theorem runtime_of_classified_alloc {x : Execution} {k0 : Nat} (hx : x.WellFormed)
    (hnoAccess : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      x.event k = some (.access hh e a d) → False)
    (hnoCrash : ∀ {k : Nat}, x.event k = some .crash → False)
    (hnoWait : ∀ {k c l : Nat}, x.event k = some (.lockWait c l) → False)
    (hnoJoin : ∀ {k c c' : Nat}, x.event k = some (.join c c') → False)
    (hnoAcq : ∀ {k c l r : Nat}, x.event k = some (.lockAcquire c l r) → False)
    (halloc : ∀ {k c base size gen owner label purpose du shp : Nat}
      {kind : CellKind} {ly : Nat → Option (Nat × Nat)},
      x.event k = some (.alloc c base size gen owner label kind purpose du ly shp) →
        k = k0 ∧ 0 < size ∧ base + size ≤ 2 ^ 64) :
    Runtime x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a b s g o l kd p hc
      obtain ⟨c, du, ly, _, ha⟩ := hc
      exact ⟨(halloc ha).2.1, (halloc ha).2.2⟩
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 hc2 hne
      obtain ⟨c, du, ly, _, ha1⟩ := hc1
      obtain ⟨c', du', ly', _, ha2⟩ := hc2
      exact (hne ((halloc ha1).1.trans (halloc ha2).1.symm)).elim
  · intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ hne ha hb
    exact hne ((halloc ha).1.trans (halloc hb).1.symm)
  · intro j hh e a d w hj
    exact (hnoAccess hj).elim
  · intro j hh e a d w hj
    exact (hnoAccess hj).elim
  · intro i j c c' l r r' hi
    exact (hnoAcq hi).elim
  · intro j hh e a d hj
    exact (hnoAccess hj).elim
  · intro k i hk
    exact (hnoCrash hk).elim
  · intro i j c c' l hi
    exact (hnoWait hi).elim
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ hw1
    exact (hnoWait hw1).elim
  · refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
      fun i j k h1 h2 => Nat.lt_trans h1 h2, ?_,
      fun i j _ _ hb => hx.hbForward i j hb, ?_⟩
    · intro i j _ _ hij
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact Or.inl h
      · exact absurd h hij
      · exact Or.inr h
    · intro j hh e a d w v hj
      exact (hnoAccess hj).elim
  · intro j c c' hj
    exact (hnoJoin hj).elim
  · intro a c l r ha
    exact (hnoAcq ha).elim
  · intro w₁ w₂ c l hw1
    exact (hnoWait hw1).elim

/-- The allocation event of the memory refuter: `512` words at base `0`,
    generation `0`, owner `0`, label `0`, data, purpose `0`, duration
    `1`, with the flat layout. -/
def allocEv16 : Ev := .alloc 0 0 512 0 0 0 .data 0 1 (fun _ => some (0, 1)) 0

/-- The events of the memory refuter: the constant's tick and touch,
    the allocation, its tick and touch. -/
def evsAlloc16 : List Ev := [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN]

/-- The execution of `r16`. -/
def xAlloc16 : Execution := Execution.ofList evsAlloc16 (fun _ => 0) none

/-- Every event of the memory list, with its index. -/
theorem evsAlloc16_cases {i : Nat} {e : Ev} (h : evsAlloc16[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨ (i = 2 ∧ e = allocEv16) ∨
      (i = 3 ∧ e = tickEvN) ∨ (i = 4 ∧ e = touchEvN) := by
  have hi : i < 5 := (List.getElem_of_getElem? h).1
  interval_cases i
  · simp only [evsAlloc16, List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  · simp only [evsAlloc16, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h
    exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
  · simp only [evsAlloc16, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))
  · simp only [evsAlloc16, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))
  · simp only [evsAlloc16, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h.symm⟩)))

/-- NV:230 index `19` (`MemoryWithin`): the `512`-word allocation of
    `r16` stands in domain `0`, whose memory limit is `1`. -/
theorem k3m1_nv230_j19 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r16 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 19 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hrow : ∀ i ∈ rowsOfText r16, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r16 = [] := by
      show rowsOfText (printTextOf r16D r16S) = []
      rw [rowsOfText_printTextOf r16_declPrintable r16_textOk r16_ne]
      simp only [r16D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r16 = 0 := by
    show osOfText (printTextOf r16D r16S) = 0
    rw [osOfText_printTextOf r16_declPrintable r16_textOk r16_ne]
    rfl
  have hrowsH : M.rowsHold r16 h :=
    rowsHold_printHeader hE r16_declPrintable r16_textOk r16_ne hplat hblind
      hholds hrow hos
  have hcode : M.code r16 = elaborateText r16 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r16D r16S) = []
      rw [devicesOfText_printTextOf r16_declPrintable r16_textOk r16_ne]
      rfl)
  have hpc : (TCtl.init (M.code r16) 0).pc = 1 := by
    show (M.code r16).entry 0 = 1
    rw [hcode]
    exact entry_printTextOf_default r16_declPrintable r16_textOk r16_ne 0 (by
      simp only [r16D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr0 : (M.code r16).instr (TCtl.init (M.code r16) 0).pc =
      some (.const 0 512) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r16_textOk r16_ne (i := 0)
      (s := .const (.num 0) 512) (by simp only [r16S, List.getElem?_cons_zero])
    simpa only [r16, elaborateStmt, elaborateOperand,
      show r16D.length + 0 = 1 from rfl] using h0
  set t1 : TCtl := ((((TCtl.init (M.code r16) 0).atJoin (M.code r16).joinAt).put 0 512
    ((TCtl.init (M.code r16) 0).atJoin (M.code r16).joinAt).ctlLab).next) with ht1def
  have hpc1 : t1.pc = 2 := by
    show (TCtl.init (M.code r16) 0).pc + 1 = 2
    rw [hpc]
  have hinstr1 : (M.code r16).instr t1.pc =
      some (.allocS 1 2 0 0 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr r16_textOk r16_ne (i := 1)
      (s := .allocS (.num 1) (.num 2) (.num 0) 0 0 0 false)
      (by simp only [r16S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r16, elaborateStmt, elaborateOperand,
      show r16D.length + 1 = 2 from rfl] using h0
  have hnoAllocEv : ∀ {i : Nat} {c b s g o l p du shp : Nat} {kd : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      evsAlloc16[i]? = some (.alloc c b s g o l kd p du ly shp) →
        i = 2 ∧ 0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro i c b s g o l p du shp kd ly hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [allocEv16, Ev.alloc.injEq] at hcase
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcase
      refine ⟨rfl, by omega, ?_⟩
      have h512 := pow64_ge_512
      omega
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hnoAccess : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      evsAlloc16[i]? = some (.access hh e a d) → False := by
    intro i hh e a d hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoFault : ∀ {i l v : Nat}, evsAlloc16[i]? = some (.fault l v) → False := by
    intro i l v hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoCrash : ∀ {i : Nat}, evsAlloc16[i]? = some .crash → False := by
    intro i hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoNoise : ∀ {i cell w : Nat}, evsAlloc16[i]? = some (.noise cell w) → False := by
    intro i cell w hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoWriteBack : ∀ {i l : Nat}, evsAlloc16[i]? = some (.writeBack l) → False := by
    intro i l hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDrain : ∀ {i l : Nat}, evsAlloc16[i]? = some (.drainDev l) → False := by
    intro i l hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDevWrite : ∀ {i : Nat} {hh : Handle} {e : Event}, evsAlloc16[i]? = some (.devWrite hh e) → False := by
    intro i hh e hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoPreempt : ∀ {i c c' : Nat} {hs : List Handle} shp,
      evsAlloc16[i]? = some (.preempt c c' hs shp) → False := by
    intro i c c' hs hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockWait : ∀ {i c l : Nat}, evsAlloc16[i]? = some (.lockWait c l) → False := by
    intro i c l hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoJoin : ∀ {i c c' : Nat}, evsAlloc16[i]? = some (.join c c') → False := by
    intro i c c' hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockAcquire : ∀ {i c l r : Nat},
      evsAlloc16[i]? = some (.lockAcquire c l r) → False := by
    intro i c l r hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoRecv : ∀ {i c : Nat} {m : Message},
      evsAlloc16[i]? = some (.recv c m) → False := by
    intro i c m hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSwitch : ∀ {i c d : Nat} shp, evsAlloc16[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSpawn : ∀ {i c₀ c d : Nat}, evsAlloc16[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := evsAlloc16_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ <;>
      simp only [allocEv16, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hctxOf : ∀ e ∈ evsAlloc16, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsAlloc16, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsAlloc16[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, xAlloc16.DomainAt 0 i 0 :=
    fun i => domainAt_zero_ofList (fun j c d hi => hnoSwitch hi)
      (fun j c₀ c d hi => hnoSpawn hi) i
  have hu0 : xAlloc16.uarchAt 0 (h.timingCell 0) = 0 := rfl
  have hu1 : xAlloc16.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu3 : xAlloc16.uarchAt 3 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu4 : xAlloc16.uarchAt 4 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hreg0 : (t1.atJoin (M.code r16).joinAt).reg 0 = 512 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte,
      show (512 : Nat) % 2 ^ 64 = 512 from rfl]
  have hlab0 : (t1.atJoin (M.code r16).joinAt).lab 0 = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte, TCtl.init, TCtl.ctlLab,
      List.filter_nil, List.foldl_nil]
  have hctlLab1 : (t1.atJoin (M.code r16).joinAt).ctlLab = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, TCtl.ctlLab, TCtl.init,
      List.filter_nil, List.foldl_nil]
  have hemits1 : Emits xAlloc16 h (fun ins' => h.dur ins' 0 (t1.view ins')) 0 2
      (t1.atJoin (M.code r16).joinAt) (.allocS 1 2 0 0 0 0 (fun _ => some (0, 1)) false)
      allocEv16
      (({ (t1.atJoin (M.code r16).joinAt) with
        cap := fun r => if r = 1 then (⟨0, 0, true⟩ : Handle)
          else (t1.atJoin (M.code r16).joinAt).cap r,
        capLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t1.atJoin (M.code r16).joinAt).lab 0)
              ((t1.atJoin (M.code r16).joinAt).ctlLab)) (xAlloc16.shapeAt 2)
          else (t1.atJoin (M.code r16).joinAt).capLab r,
        pc := (t1.atJoin (M.code r16).joinAt).pc + 1 }).put 2 1
        (joinLabel (joinLabel ((t1.atJoin (M.code r16).joinAt).lab 0)
          ((t1.atJoin (M.code r16).joinAt).ctlLab)) (xAlloc16.shapeAt 2))) := by
    convert Emits.allocS (x := xAlloc16) (hw := h)
      (dur := fun ins' => h.dur ins' 0 (t1.view ins')) (c := 0) (i := 2)
      (t := (t1.atJoin (M.code r16).joinAt))
      1 2 0 0 0 0 (fun _ => some (0, 1)) false 0 0 0 (hdom 2)
      (by rw [hreg0]; omega) (fun _ _ => rfl)
      (by rw [hreg0]; have h512 := pow64_ge_512; omega)
      (by
        intro b n hc
        rw [show xAlloc16.durRegion = none from rfl] at hc
        cases hc)
      rfl using 2
    simp only [allocEv16, hdur, hreg0, hlab0, hctlLab1, cellKindOf, CellKind.withExec,
      joinLabel_zero_right, joinLabel_zero_left]
  have hthread : Thread xAlloc16 (M.code r16) h 0 (TCtl.init (M.code r16) 0)
      (idxFrom 0 evsAlloc16) :=
    thread_silent_tick_touch0 rfl hinstr0 (Silent.const 0 512) (hdom 0) hu0 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0)
      (thread_emit_tick_touch0 rfl hinstr1 hemits1 (hdom 2) hu3 (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0) (Thread.done _))
  have hout0 : (M.decl r16).outside 0 = false := by
    show (Decl.ofText (printTextOf r16D r16S)).outside 0 = false
    rw [decl_outside_printTextOf r16_declPrintable r16_textOk r16_ne]
    rfl
  have hdoms : ∀ c, M.initDom r16 c = 0 := by
    intro c
    show domainsOfText r16 c = 0
    rw [show r16 = printTextOf r16D r16S from rfl,
      domainsOfText_printTextOf r16_declPrintable r16_textOk r16_ne]
    rfl
  have hdurable : durableOfText r16 = none := by
    rw [show r16 = printTextOf r16D r16S from rfl,
      durableOfText_printTextOf r16_declPrintable r16_textOk r16_ne]
    rfl
  have houtall : ∀ c, (M.decl r16).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf r16D r16S)).outside c = false
    rw [decl_outside_printTextOf r16_declPrintable r16_textOk r16_ne]
    rfl
  have hexecs : M.execsB r16 h xAlloc16 :=
    execsB_of_classified_ctx0_out0 hmcaE hdoms hdurable hout0 hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      (runtime_of_classified_alloc ofList_wellFormed_any
        (fun hi => hnoAccess hi) (fun hi => hnoCrash hi) (fun hi => hnoLockWait hi)
        (fun hi => hnoJoin hi) (fun hi => hnoLockAcquire hi)
        (fun hi => hnoAllocEv hi))
      (fun i l v hi => hnoFault hi)
      (fun i hi => hnoCrash hi)
      (fun i cell w hi => hnoNoise hi)
      (fun i l hi => hnoWriteBack hi)
      (fun i l hi => hnoDrain hi)
      (fun i hh e hi => hnoDevWrite hi)
      (fun i c c' hs hi => hnoPreempt hi)
      (fun i c m hi => (hnoRecv hi).elim)
      (fun i hh e a d hi _ => (hnoAccess hi).elim)
      (fun i c base size gen owner label kind purpose du ly shp hi hout =>
        absurd hout (by rw [houtall c]; exact Bool.false_ne_true))
  refine ⟨r16, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r16_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xAlloc16, hexecs, ?_⟩
  intro hg
  have h19 : MemoryWithin xAlloc16 (M.decl r16).memLimit := hg
  have hlim : (M.decl r16).memLimit 0 = some 1 := by
    show (Decl.ofText (printTextOf r16D r16S)).memLimit 0 = some 1
    rw [decl_memLimit_printTextOf r16_declPrintable r16_textOk r16_ne]
    rfl
  have hnodup : ([2] : List Nat).Nodup :=
    List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  have hle := h19 2 0 1 hlim [2] hnodup (by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    refine ⟨0, 0, 512, 0, 0, .data, 0, 1, fun _ => some (0, 1), 0, rfl, hdom 2, Or.inr rfl, ?_⟩
    rintro ⟨k, hk, -, -⟩
    exact hnoCrash hk)
  have hsum : ([2].map xAlloc16.allocSize).sum = 512 := rfl
  omega

end Gabbro.Core.Goal.M1.RefAB3
