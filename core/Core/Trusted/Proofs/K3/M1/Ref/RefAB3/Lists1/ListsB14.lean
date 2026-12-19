module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB13

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  Runtime consistency of a classified execution whose accesses are all
  writes reading no source (`rf = none`), with no allocation, crash, lock
  wait, join or lock acquisition; then the `Current` refutation (index
  `5`) on the store text `r1`, whose store cites answer `1`, where no
  reception stands.
-/

/-- Runtime consistency when every access is a write with `rf = none` and
    there is no allocation, crash, lock wait, join or lock acquisition:
    the read, freshness and coherence fields are vacuous, and the
    sequentially-consistent order is the index order. -/
theorem runtime_of_classified_access {x : Execution} (hx : x.WellFormed)
    (hnoAlloc : ∀ {k c base size gen owner label purpose du shp : Nat}
      {kind : CellKind} {ly : Nat → Option (Nat × Nat)},
      x.event k = some (.alloc c base size gen owner label kind purpose du ly shp) →
      False)
    (hnoCrash : ∀ {k : Nat}, x.event k = some .crash → False)
    (hnoWait : ∀ {k c l : Nat}, x.event k = some (.lockWait c l) → False)
    (hnoJoin : ∀ {k c c' : Nat}, x.event k = some (.join c c') → False)
    (hnoAcq : ∀ {k c l r : Nat}, x.event k = some (.lockAcquire c l r) → False)
    (hacc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      x.event k = some (.access hh e a d) → e.rf = none ∧ e.kind = .write) :
    Runtime x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a b s g o l k p hc
      obtain ⟨c, du, ly, _, ha⟩ := hc
      exact (hnoAlloc ha).elim
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1
      obtain ⟨c, du, ly, _, ha⟩ := hc1
      exact (hnoAlloc ha).elim
  · intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ _ ha _
    exact (hnoAlloc ha).elim
  · intro j hh e a d w hj hw
    have hrf := (hacc hj).1
    rw [hrf] at hw
    cases hw
  · intro j hh e a d w hj hw
    have hrf := (hacc hj).1
    rw [hrf] at hw
    cases hw
  · intro i j c c' l r r' hi
    exact (hnoAcq hi).elim
  · intro j hh e a d hj hk _ _ _
    exact (hk (hacc hj).2).elim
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
    · intro j hh e a d w v hj _ hk hw
      have hrf := (hacc hj).1
      rw [hrf] at hw
      cases hw
  · intro j c c' hj
    exact (hnoJoin hj).elim
  · intro a c l r ha
    exact (hnoAcq ha).elim
  · intro w₁ w₂ c l hw1
    exact (hnoWait hw1).elim

/-- The store event of the current refuter: a sequentially consistent
    write of `0` through the empty handle, citing answer `1`, at
    duration `1`. -/
def storeEvR1 : Ev :=
  .access noHandle ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩ (some 1) 1

/-- The events of the current refuter, with tick and touch. -/
def evsStoreR1 : List Ev := [storeEvR1, tickEvN, touchEvN]

/-- The execution of the store of `r1`. -/
def xStoreR1 : Execution := Execution.ofList evsStoreR1 (fun _ => 0) none

/-- NV:230 index `5` (`Current`): the store of `r1` cites answer `1`,
    where the tick stands, not a reception. -/
theorem k3m1_nv230_j5 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r1 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 5 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code r1 = elaborateText r1 :=
    code_eq_elaborate hE (devices_printNil r1_textOk r1_ne)
  have hpc : (TCtl.init (M.code r1) 0).pc = 0 := by
    show (M.code r1).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r1_textOk r1_ne 0 (by rfl)
  have hinstr : (M.code r1).instr (TCtl.init (M.code r1) 0).pc =
      some (.store 0 0 0 .sc 0 1 (some 0)) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r1_textOk r1_ne (i := 0)
      (s := .store (.num 0) (.num 0) (.num 0) .sc 0 1 (some (.num 0)))
      (by simp only [r1S, List.getElem?_cons_zero])
    simpa only [r1, elaborateStmt, elaborateOperand, List.length_nil, Option.map_some]
      using h0
  have hauth : AuthIdx xStoreR1 0 0
      ((TCtl.init (M.code r1) 0).atJoin (M.code r1).joinAt) (some 0) (some 1) :=
    Or.inr ⟨1, rfl, Nat.zero_lt_one, fun k' m _ _ hb =>
      (Nat.not_lt_zero k' (ofList_wellFormed_any.hbForward k' 0 hb)).elim⟩
  have hemits : Emits xStoreR1 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code r1) 0).view ins')) 0 0
      ((TCtl.init (M.code r1) 0).atJoin (M.code r1).joinAt) (.store 0 0 0 .sc 0 1 (some 0))
      storeEvR1
      (((TCtl.init (M.code r1) 0).atJoin (M.code r1).joinAt).next) := by
    convert Emits.store (x := xStoreR1) (hw := h)
      (dur := fun ins' => h.dur ins' 0 ((TCtl.init (M.code r1) 0).view ins')) (c := 0) (i := 0)
      (t := ((TCtl.init (M.code r1) 0).atJoin (M.code r1).joinAt))
      0 0 0 .sc 0 1 (some 0) (some 1) hauth using 2
    simp only [storeEvR1, hdur, TCtl.atJoin, TCtl.init, TCtl.addr, wrapLoc, joinLabel]
    simp only [noHandle, Nat.add_zero, Nat.zero_mod, TCtl.ctlLab, Nat.zero_or, Nat.or_zero,
      List.filter_nil, List.foldl_nil]
  have hnoAlloc : ∀ {i c b s g o l p du shp : Nat} {k : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      evsStoreR1[i]? = some (.alloc c b s g o l k p du ly shp) → False := by
    intro i c b s g o l p du shp k ly hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoAccessEv : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      evsStoreR1[i]? = some (.access hh e a d) →
        e.rf = none ∧ e.kind = .write ∧ e.ctx = 0 := by
    intro i hh e a d hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase
    · simp only [storeEvR1, Ev.access.injEq] at hcase
      obtain ⟨-, rfl, -, -⟩ := hcase
      exact ⟨rfl, rfl, rfl⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hnoFault : ∀ {i l v : Nat}, evsStoreR1[i]? = some (.fault l v) → False := by
    intro i l v hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoCrash : ∀ {i : Nat}, evsStoreR1[i]? = some .crash → False := by
    intro i hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoNoise : ∀ {i cell w : Nat}, evsStoreR1[i]? = some (.noise cell w) → False := by
    intro i cell w hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoWriteBack : ∀ {i l : Nat}, evsStoreR1[i]? = some (.writeBack l) → False := by
    intro i l hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDrain : ∀ {i l : Nat}, evsStoreR1[i]? = some (.drainDev l) → False := by
    intro i l hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDevWrite : ∀ {i : Nat} {hh : Handle} {e : Event}, evsStoreR1[i]? = some (.devWrite hh e) → False := by
    intro i hh e hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoPreempt : ∀ {i c c' : Nat} {hs : List Handle} shp,
      evsStoreR1[i]? = some (.preempt c c' hs shp) → False := by
    intro i c c' hs hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockWait : ∀ {i c l : Nat}, evsStoreR1[i]? = some (.lockWait c l) → False := by
    intro i c l hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoJoin : ∀ {i c c' : Nat}, evsStoreR1[i]? = some (.join c c') → False := by
    intro i c c' hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockAcquire : ∀ {i c l r : Nat},
      evsStoreR1[i]? = some (.lockAcquire c l r) → False := by
    intro i c l r hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoRecv : ∀ {i c : Nat} {m : Message}, evsStoreR1[i]? = some (.recv c m) → False := by
    intro i c m hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSwitch : ∀ {i c d : Nat} shp, evsStoreR1[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSpawn : ∀ {i c₀ c d : Nat}, evsStoreR1[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := three_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [storeEvR1, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hctxOf : ∀ e ∈ evsStoreR1, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsStoreR1, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsStoreR1[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : xStoreR1.DomainAt 0 0 0 :=
    domainAt_zero_ofList (fun i c d hi => hnoSwitch hi) (fun i c₀ c d hi => hnoSpawn hi) 0
  have hu : xStoreR1.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hthread : Thread xStoreR1 (M.code r1) h 0 (TCtl.init (M.code r1) 0)
      (idxFrom 0 evsStoreR1) :=
    thread_emit_tick_touch0 rfl hinstr hemits hdom hu (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0) (Thread.done _)
  have hout0 : (M.decl r1).outside 0 = false := by
    show (Decl.ofText (printTextOf [] r1S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) r1_textOk r1_ne]
    rfl
  have hdoms : ∀ c, M.initDom r1 c = 0 := by
    intro c
    show domainsOfText r1 c = 0
    rw [show r1 = printTextOf [] r1S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r1_textOk r1_ne]
    rfl
  have hdurable : durableOfText r1 = none := by
    rw [show r1 = printTextOf [] r1S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r1_textOk r1_ne]
    rfl
  have hrowsH : M.rowsHold r1 h :=
    rowsHold_printNil hE r1_textOk r1_ne hplat hblind hholds
  have hexecs : M.execsB r1 h xStoreR1 :=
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
      (fun i c m hi => (hnoRecv hi).elim)
      (fun i hh e a d hi hout => by
        have hctx : e.ctx = 0 := (hnoAccessEv hi).2.2
        rw [hctx, hout0] at hout
        cases hout)
      (fun i c base size gen owner label kind purpose du ly shp hi _ =>
        (hnoAlloc hi).elim)
  refine ⟨r1, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r1_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xStoreR1, hexecs, ?_⟩
  intro hg
  have h5 : Current xStoreR1 := hg
  have hcur := h5.1 0 noHandle ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩ 1 1 rfl
  obtain ⟨c, m, hev, -⟩ := hcur
  rw [show xStoreR1.event 1 = some tickEvN from rfl] at hev
  simp only [tickEvN, Option.some.injEq, reduceCtorEq] at hev

end Gabbro.Core.Goal.M1.RefAB3
