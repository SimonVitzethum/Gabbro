module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB22
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on the leak text `r2`: a `512`-word cell is
  allocated and the context stops without ending it (`NoLeak`, index
  `6`).
-/

/-- NV:230 index `6` (`NoLeak`): in `r2` context `0` ends holding the
    allocated cell, which was never ended. -/
theorem k3m1_nv230_j6 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r2 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 6 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code r2 = elaborateText r2 :=
    code_eq_elaborate hE (devices_printNil r2_textOk r2_ne)
  have hpc : (TCtl.init (M.code r2) 0).pc = 0 := by
    show (M.code r2).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r2_textOk r2_ne 0 (by rfl)
  have hinstr0 : (M.code r2).instr (TCtl.init (M.code r2) 0).pc =
      some (.const 0 512) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r2_textOk r2_ne (i := 0)
      (s := .const (.num 0) 512) (by simp only [r2S, List.getElem?_cons_zero])
    simpa only [r2, elaborateStmt, elaborateOperand, List.length_nil] using h0
  set t1 : TCtl := ((((TCtl.init (M.code r2) 0).atJoin (M.code r2).joinAt).put 0 512
    ((TCtl.init (M.code r2) 0).atJoin (M.code r2).joinAt).ctlLab).next) with ht1def
  have hpc1 : t1.pc = 1 := by
    show (TCtl.init (M.code r2) 0).pc + 1 = 1
    rw [hpc]
  have hinstr1 : (M.code r2).instr t1.pc =
      some (.allocS 1 2 0 0 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr r2_textOk r2_ne (i := 1)
      (s := .allocS (.num 1) (.num 2) (.num 0) 0 0 0 false)
      (by simp only [r2S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r2, elaborateStmt, elaborateOperand, List.length_nil] using h0
  set t2 : TCtl := ({ (t1.atJoin (M.code r2).joinAt) with
    cap := fun r => if r = 1 then (⟨0, 0, true⟩ : Handle)
      else (t1.atJoin (M.code r2).joinAt).cap r,
    capLab := fun r => if r = 1 then
        joinLabel (joinLabel ((t1.atJoin (M.code r2).joinAt).lab 0)
          ((t1.atJoin (M.code r2).joinAt).ctlLab)) (xLeak2.shapeAt 2)
      else (t1.atJoin (M.code r2).joinAt).capLab r,
    pc := (t1.atJoin (M.code r2).joinAt).pc + 1 }).put 2 1
    (joinLabel (joinLabel ((t1.atJoin (M.code r2).joinAt).lab 0)
      ((t1.atJoin (M.code r2).joinAt).ctlLab)) (xLeak2.shapeAt 2)) with ht2def
  have hpc2 : t2.pc = 2 := by
    show (TCtl.init (M.code r2) 0).pc + 1 + 1 = 2
    rw [hpc]
  have hreg2t2 : ((t2).atJoin (M.code r2).joinAt).reg 2 ≠ 0 := by
    show t2.reg 2 ≠ 0
    rw [ht2def]
    simp only [TCtl.put, ↓reduceIte]
    omega
  set t2b : TCtl := (t2.atJoin (M.code r2).joinAt).branched 2 4 with ht2bdef
  have hpc2b : t2b.pc = 4 := rfl
  have hinstrB : (M.code r2).instr t2.pc = some (.branch 2 4) := by
    rw [hpc2, hcode]
    have h0 := elaborateText_printTextOf_instr r2_textOk r2_ne (i := 2)
      (s := .branch (.num 2) 4)
      (by simp only [r2S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r2, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 2 = 2 from rfl] using h0
  have hinstr2 : (M.code r2).instr t2b.pc = some .stop := by
    rw [hpc2b, hcode]
    have h0 := elaborateText_printTextOf_instr r2_textOk r2_ne (i := 4)
      (s := .stop)
      (by simp only [r2S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r2, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 4 = 4 from rfl] using h0
  have hno : ∀ {i : Nat} {e : Ev}, evsLeak2[i]? = some e →
      e = tickEvN ∨ e = touchEvN ∨ e = allocEv16 ∨ e = endEvB6 := by
    intro i e hi
    have hc := evsLeak2_cases hi
    rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hnoAllocEv : ∀ {i c b s g o l p du shp : Nat} {kd : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      evsLeak2[i]? = some (.alloc c b s g o l kd p du ly shp) →
        i = 2 ∧ 0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro i c b s g o l p du shp kd ly hi
    have hc := evsLeak2_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [allocEv16, Ev.alloc.injEq] at hcase
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcase
      refine ⟨rfl, by omega, ?_⟩
      have h512 := pow64_ge_512
      omega
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [endEvB6, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hnoAccess : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      evsLeak2[i]? = some (.access hh e a d) → False := by
    intro i hh e a d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoFault : ∀ {i l v : Nat}, evsLeak2[i]? = some (.fault l v) → False := by
    intro i l v hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoCrash : ∀ {i : Nat}, evsLeak2[i]? = some .crash → False := by
    intro i hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoNoise : ∀ {i cell w : Nat}, evsLeak2[i]? = some (.noise cell w) → False := by
    intro i cell w hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoWriteBack : ∀ {i l : Nat}, evsLeak2[i]? = some (.writeBack l) → False := by
    intro i l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDrain : ∀ {i l : Nat}, evsLeak2[i]? = some (.drainDev l) → False := by
    intro i l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoDevWrite : ∀ {i : Nat} {hh : Handle} {e : Event}, evsLeak2[i]? = some (.devWrite hh e) → False := by
    intro i hh e hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoPreempt : ∀ {i c c' : Nat} {hs : List Handle} shp,
      evsLeak2[i]? = some (.preempt c c' hs shp) → False := by
    intro i c c' hs hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockWait : ∀ {i c l : Nat}, evsLeak2[i]? = some (.lockWait c l) → False := by
    intro i c l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoJoin : ∀ {i c c' : Nat}, evsLeak2[i]? = some (.join c c') → False := by
    intro i c c' hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoLockAcquire : ∀ {i c l r : Nat},
      evsLeak2[i]? = some (.lockAcquire c l r) → False := by
    intro i c l r hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoRecv : ∀ {i c : Nat} {m : Message},
      evsLeak2[i]? = some (.recv c m) → False := by
    intro i c m hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSwitch : ∀ {i c d : Nat} shp, evsLeak2[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hnoSpawn : ∀ {i c₀ c d : Nat}, evsLeak2[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase <;>
      simp only [allocEv16, endEvB6, tickEvN, touchEvN, reduceCtorEq] at hcase
  have hctxOf : ∀ e ∈ evsLeak2, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsLeak2, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsLeak2[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, xLeak2.DomainAt 0 i 0 :=
    fun i => domainAt_zero_ofList (fun j c d hi => hnoSwitch hi)
      (fun j c₀ c d hi => hnoSpawn hi) i
  have hu0 : xLeak2.uarchAt 0 (h.timingCell 0) = 0 := rfl
  have hu1 : xLeak2.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu3 : xLeak2.uarchAt 3 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu4 : xLeak2.uarchAt 4 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu5 : xLeak2.uarchAt 5 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu6 : xLeak2.uarchAt 6 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hreg0 : (t1.atJoin (M.code r2).joinAt).reg 0 = 512 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte,
      show (512 : Nat) % 2 ^ 64 = 512 from rfl]
  have hlab0 : (t1.atJoin (M.code r2).joinAt).lab 0 = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte, TCtl.init, TCtl.ctlLab,
      List.filter_nil, List.foldl_nil]
  have hctlLab1 : (t1.atJoin (M.code r2).joinAt).ctlLab = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, TCtl.ctlLab, TCtl.init,
      List.filter_nil, List.foldl_nil]
  have hemits1 : Emits xLeak2 h (fun ins' => h.dur ins' 0 (t1.view ins')) 0 2
      (t1.atJoin (M.code r2).joinAt) (.allocS 1 2 0 0 0 0 (fun _ => some (0, 1)) false)
      allocEv16 t2 := by
    convert Emits.allocS (x := xLeak2) (hw := h)
      (dur := fun ins' => h.dur ins' 0 (t1.view ins')) (c := 0) (i := 2)
      (t := (t1.atJoin (M.code r2).joinAt))
      1 2 0 0 0 0 (fun _ => some (0, 1)) false 0 0 0 (hdom 2)
      (by rw [hreg0]; omega) (fun _ _ => rfl)
      (by rw [hreg0]; have h512 := pow64_ge_512; omega)
      (by
        intro b n hc
        rw [show xLeak2.durRegion = none from rfl] at hc
        cases hc)
      rfl using 2
    simp only [allocEv16, hdur, hreg0, hlab0, hctlLab1, cellKindOf, CellKind.withExec,
      joinLabel_zero_right, joinLabel_zero_left]
  have htail : StopTail xLeak2 h 0 0 t2b [(8, tickEvN), (9, touchEvN)] := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inr (Or.inl (by simp only [tickEvN, hdur]))
      · exact Or.inr (Or.inr (by simp only [touchEvN, htouch, tcell]))
    · intro p hp q hq hp' hq'
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl
      · rcases hq with rfl | rfl
        · rfl
        · simp only [tickEvN, touchEvN, reduceCtorEq, exists_false] at hq'
      · rcases hq with rfl | rfl
        · simp only [tickEvN, touchEvN, reduceCtorEq, exists_false] at hp'
        · rfl
    · intro p hp q hq hp' hq'
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl
      · rcases hq with rfl | rfl
        · rfl
        · simp only [tickEvN, touchEvN, reduceCtorEq, exists_false] at hp'
      · rcases hq with rfl | rfl
        · simp only [tickEvN, touchEvN, reduceCtorEq, exists_false] at hq'
        · rfl
  have hthread : Thread xLeak2 (M.code r2) h 0 (TCtl.init (M.code r2) 0)
      (idxFrom 0 evsLeak2) :=
    thread_silent_tick_touch0 rfl hinstr0 (Silent.const 0 512) (hdom 0) hu0 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0)
      (thread_emit_tick_touch0 rfl hinstr1 hemits1 (hdom 2) hu3 (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0)
        (thread_silent_tick_touch0 rfl hinstrB (Silent.branchTaken 2 4 hreg2t2) (hdom 5) hu5
          (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
          (Thread.stop 0 rfl hinstr2 (hdom 7) htail)))
  have hout0 : (M.decl r2).outside 0 = false := by
    show (Decl.ofText (printTextOf [] r2S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) r2_textOk r2_ne]
    rfl
  have hdoms : ∀ c, M.initDom r2 c = 0 := by
    intro c
    show domainsOfText r2 c = 0
    rw [show r2 = printTextOf [] r2S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r2_textOk r2_ne]
    rfl
  have hdurable : durableOfText r2 = none := by
    rw [show r2 = printTextOf [] r2S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r2_textOk r2_ne]
    rfl
  have hrowsH : M.rowsHold r2 h :=
    rowsHold_printNil hE r2_textOk r2_ne hplat hblind hholds
  have hexecs : M.execsB r2 h xLeak2 :=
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
        absurd hout (by
          have houtall : (M.decl r2).outside c = false := by
            show (Decl.ofText (printTextOf [] r2S)).outside c = false
            rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil)
              r2_textOk r2_ne]
            rfl
          rw [houtall]; exact Bool.false_ne_true))
  refine ⟨r2, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r2_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xLeak2, hexecs, ?_⟩
  intro hg
  have h6 : NoLeak xLeak2 := hg
  have hHb25 : Hb xLeak2 2 7 :=
    Hb.po ⟨by omega, allocEv16, endEvB6, rfl, rfl, rfl, rfl, rfl⟩
  have hholds : xLeak2.Holds 0 ⟨0, 0, true⟩ 7 := by
    refine ⟨2, hHb25, ?_, ?_⟩
    · exact Or.inl ⟨512, 0, 0, .data, 0, 1, fun _ => some (0, 1), 0, rfl, rfl⟩
    · intro l hl1 hl2 hlose
      have hl3 : 2 < l := ofList_wellFormed_any.hbForward 2 l hl1
      have hl5 : l < 7 := ofList_wellFormed_any.hbForward l 7 hl2
      interval_cases l <;>
        rcases hlose with ⟨d, a, shp, he⟩ | ⟨d, shp, he⟩ | he | he | he | he | he | ⟨c0, hs, he⟩ |
          ⟨d, he⟩ <;>
        simp only [show xLeak2.event 3 = some tickEvN from rfl,
          show xLeak2.event 4 = some touchEvN from rfl,
          show xLeak2.event 5 = some tickEvN from rfl,
          show xLeak2.event 6 = some touchEvN from rfl, tickEvN, touchEvN,
          Option.some.injEq, reduceCtorEq] at he
  have hcond : ∀ n c' size o lb kd pu du ly shp,
      xLeak2.event n = some (.alloc c' 0 size 0 o lb kd pu du ly shp) →
        c' = 0 ∨ ∃ s c₀ d, xLeak2.event s = some (.spawn c₀ c' d) ∧ s < 7 ∧
          ∀ k, s < k → k < 7 → xLeak2.event k ≠ some .crash := by
    intro n c' size o lb kd pu du ly shp he
    have hc := evsLeak2_cases he
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [allocEv16, Ev.alloc.injEq] at hcase
      obtain ⟨rfl, -⟩ := hcase
      exact Or.inl rfl
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [endEvB6, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  obtain ⟨f, hends, hb⟩ := h6.1 7 0 ⟨0, 0, true⟩ rfl hholds hcond
  have hf : f < 7 := ofList_wellFormed_any.hbForward f 7 hb
  interval_cases f <;>
    rcases hends with ⟨c, hh, d, shp, he⟩ | ⟨c, hh, he⟩ | ⟨c, hh, he⟩ <;>
    simp only [show xLeak2.event 0 = some tickEvN from rfl,
      show xLeak2.event 1 = some touchEvN from rfl,
      show xLeak2.event 2 = some allocEv16 from rfl,
      show xLeak2.event 3 = some tickEvN from rfl,
      show xLeak2.event 4 = some touchEvN from rfl,
      show xLeak2.event 5 = some tickEvN from rfl,
      show xLeak2.event 6 = some touchEvN from rfl, allocEv16, tickEvN, touchEvN,
      Option.some.injEq, reduceCtorEq, false_and] at he

end Gabbro.Core.Goal.M1.RefAB3
