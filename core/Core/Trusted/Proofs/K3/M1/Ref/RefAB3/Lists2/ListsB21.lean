module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB20
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on a new lock text: acquire lock `0` at rank
  `1`, release it, acquire it again at rank `2` (`LockRanked`, index
  `31`). Each acquisition is preceded by its wait, and the release
  stands between them in program order.
-/

/-- NV:230 index `31` (`LockRanked`): lock `0` is acquired at rank `1`
    and at rank `2` in `rB9`. -/
theorem k3m1_nv230_j31 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB9 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 31 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code rB9 = elaborateText rB9 :=
    code_eq_elaborate hE (devices_printNil rB9_textOk rB9_ne)
  have hpc : (TCtl.init (M.code rB9) 0).pc = 0 := by
    show (M.code rB9).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      rB9_textOk rB9_ne 0 (by rfl)
  have hinstr0 : (M.code rB9).instr (TCtl.init (M.code rB9) 0).pc =
      some (.lock 0 1) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr rB9_textOk rB9_ne (i := 0)
      (s := .lock 0 1) (by simp only [rB9S, List.getElem?_cons_zero])
    simpa only [rB9, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hinstr1 : (M.code rB9).instr
        ((((TCtl.init (M.code rB9) 0).atJoin (M.code rB9).joinAt)).next).pc =
      some (.unlock 0) := by
    have hpc1 : ((((TCtl.init (M.code rB9) 0).atJoin (M.code rB9).joinAt)).next).pc = 1 := by
      show (TCtl.init (M.code rB9) 0).pc + 1 = 1
      rw [hpc]
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr rB9_textOk rB9_ne (i := 1)
      (s := .unlock 0)
      (by simp only [rB9S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB9, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hinstr2 : (M.code rB9).instr
        (((((TCtl.init (M.code rB9) 0).atJoin (M.code rB9).joinAt)).next).next).pc =
      some (.lock 0 2) := by
    have hpc2 : (((((TCtl.init (M.code rB9) 0).atJoin (M.code rB9).joinAt)).next).next).pc =
        2 := by
      show (TCtl.init (M.code rB9) 0).pc + 1 + 1 = 2
      rw [hpc]
    rw [hpc2, hcode]
    have h0 := elaborateText_printTextOf_instr rB9_textOk rB9_ne (i := 2)
      (s := .lock 0 2)
      (by simp only [rB9S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB9, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hno : ∀ {i : Nat} {e : Ev}, evsLockB9[i]? = some e →
      e = lockWaitEvB9 ∨ e = tickEvN ∨ e = touchEvN ∨ e = lockAcq1EvB9 ∨
        e = lockRelEvB9 ∨ e = lockAcq2EvB9 := by
    intro i e hi
    have hc := evsLockB9_cases hi
    rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hnoAlloc : ∀ {i c b s g o l p du shp : Nat} {kd : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      evsLockB9[i]? = some (.alloc c b s g o l kd p du ly shp) → False := by
    intro i c b s g o l p du shp kd ly hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoAccess : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      evsLockB9[i]? = some (.access hh e a d) → False := by
    intro i hh e a d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoFault : ∀ {i l v : Nat}, evsLockB9[i]? = some (.fault l v) → False := by
    intro i l v hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoCrash : ∀ {i : Nat}, evsLockB9[i]? = some .crash → False := by
    intro i hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoNoise : ∀ {i cell w : Nat}, evsLockB9[i]? = some (.noise cell w) → False := by
    intro i cell w hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoWriteBack : ∀ {i l : Nat}, evsLockB9[i]? = some (.writeBack l) → False := by
    intro i l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoDrain : ∀ {i l : Nat}, evsLockB9[i]? = some (.drainDev l) → False := by
    intro i l hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoDevWrite : ∀ {i : Nat} {hh : Handle} {e : Event}, evsLockB9[i]? = some (.devWrite hh e) → False := by
    intro i hh e hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoPreempt : ∀ {i c c' : Nat} {hs : List Handle} shp,
      evsLockB9[i]? = some (.preempt c c' hs shp) → False := by
    intro i c c' hs hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoJoin : ∀ {i c c' : Nat}, evsLockB9[i]? = some (.join c c') → False := by
    intro i c c' hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoRecv : ∀ {i c : Nat} {m : Message},
      evsLockB9[i]? = some (.recv c m) → False := by
    intro i c m hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoSwitch : ∀ {i c d : Nat} shp, evsLockB9[i]? ≠ some (Ev.switchDomain c d shp) := by
    intro i c d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hnoSpawn : ∀ {i c₀ c d : Nat}, evsLockB9[i]? ≠ some (Ev.spawn c₀ c d) := by
    intro i c₀ c d hi
    have hc := hno hi
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase <;>
      simp only [lockWaitEvB9, lockAcq1EvB9, lockAcq2EvB9, lockRelEvB9, tickEvN, touchEvN,
        reduceCtorEq] at hcase
  have hwait : ∀ {i c l : Nat}, evsLockB9[i]? = some (.lockWait c l) →
      (i = 0 ∨ i = 9) ∧ c = 0 ∧ l = 0 := by
    intro i c l hi
    have hc := evsLockB9_cases hi
    rcases hc with ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
    · simp only [lockWaitEvB9, Ev.lockWait.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      exact ⟨Or.inl rfl, rfl, rfl⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [lockAcq1EvB9, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [lockRelEvB9, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [lockWaitEvB9, Ev.lockWait.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      exact ⟨Or.inr rfl, rfl, rfl⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [lockAcq2EvB9, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hacq : ∀ {i c l r : Nat}, evsLockB9[i]? = some (.lockAcquire c l r) →
      ((i = 3 ∧ r = 1) ∨ (i = 12 ∧ r = 2)) ∧ c = 0 ∧ l = 0 := by
    intro i c l r hi
    have hc := evsLockB9_cases hi
    rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
      ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
    · simp only [lockWaitEvB9, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [lockAcq1EvB9, Ev.lockAcquire.injEq] at hcase
      obtain ⟨rfl, rfl, rfl⟩ := hcase
      exact ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [lockRelEvB9, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [lockWaitEvB9, reduceCtorEq] at hcase
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
    · simp only [lockAcq2EvB9, Ev.lockAcquire.injEq] at hcase
      obtain ⟨rfl, rfl, rfl⟩ := hcase
      exact ⟨Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · simp only [tickEvN, reduceCtorEq] at hcase
    · simp only [touchEvN, reduceCtorEq] at hcase
  have hctxOf : ∀ e ∈ evsLockB9, e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [evsLockB9, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), evsLockB9[i]? = some e → e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  have hdom : ∀ i, xLockB9.DomainAt 0 i 0 :=
    fun i => domainAt_zero_ofList (fun j c d hi => hnoSwitch hi)
      (fun j c₀ c d hi => hnoSpawn hi) i
  have hu1 : xLockB9.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu4 : xLockB9.uarchAt 4 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu7 : xLockB9.uarchAt 7 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu10 : xLockB9.uarchAt 10 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu13 : xLockB9.uarchAt 13 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  set t1 : TCtl := (((TCtl.init (M.code rB9) 0).atJoin (M.code rB9).joinAt).next) with ht1def
  set t2 : TCtl := (t1.next) with ht2def
  have hemitsW0 : Emits xLockB9 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB9) 0).view ins')) 0 0
      ((TCtl.init (M.code rB9) 0).atJoin (M.code rB9).joinAt) (.lock 0 1) lockWaitEvB9
      ((TCtl.init (M.code rB9) 0).atJoin (M.code rB9).joinAt) :=
    Emits.lockWait 0 1
  have hemitsA0 : Emits xLockB9 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code rB9) 0).view ins')) 0 3
      ((TCtl.init (M.code rB9) 0).atJoin (M.code rB9).joinAt) (.lock 0 1) lockAcq1EvB9
      (((TCtl.init (M.code rB9) 0).atJoin (M.code rB9).joinAt).next) :=
    Emits.lock 0 1
  have hemitsR : Emits xLockB9 h (fun ins' => h.dur ins' 0 (t1.view ins')) 0 6
      (t1.atJoin (M.code rB9).joinAt) (.unlock 0) lockRelEvB9
      ((t1.atJoin (M.code rB9).joinAt).next) :=
    Emits.unlock 0
  have hemitsW1 : Emits xLockB9 h (fun ins' => h.dur ins' 0 (t2.view ins')) 0 9
      (t2.atJoin (M.code rB9).joinAt) (.lock 0 2) lockWaitEvB9
      (t2.atJoin (M.code rB9).joinAt) :=
    Emits.lockWait 0 2
  have hemitsA1 : Emits xLockB9 h (fun ins' => h.dur ins' 0 (t2.view ins')) 0 12
      (t2.atJoin (M.code rB9).joinAt) (.lock 0 2) lockAcq2EvB9
      ((t2.atJoin (M.code rB9).joinAt).next) :=
    Emits.lock 0 2
  have hthread : Thread xLockB9 (M.code rB9) h 0 (TCtl.init (M.code rB9) 0)
      (idxFrom 0 evsLockB9) :=
    thread_emit_tick_touch0 rfl hinstr0 hemitsW0 (hdom 0) hu1 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0)
      (thread_emit_tick_touch0 rfl hinstr0 hemitsA0 (hdom 3) hu4 (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0)
        (thread_emit_tick_touch0 rfl hinstr1 hemitsR (hdom 6) hu7 (hdur _ _ _) rfl
          (htouch _ _ _) (tcell 0)
          (thread_emit_tick_touch0 rfl hinstr2 hemitsW1 (hdom 9) hu10 (hdur _ _ _) rfl
            (htouch _ _ _) (tcell 0)
            (thread_emit_tick_touch0 rfl hinstr2 hemitsA1 (hdom 12) hu13 (hdur _ _ _) rfl
              (htouch _ _ _) (tcell 0) (Thread.done _)))))
  have hout0 : (M.decl rB9).outside 0 = false := by
    show (Decl.ofText (printTextOf [] rB9S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB9_textOk rB9_ne]
    rfl
  have hdoms : ∀ c, M.initDom rB9 c = 0 := by
    intro c
    show domainsOfText rB9 c = 0
    rw [show rB9 = printTextOf [] rB9S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB9_textOk rB9_ne]
    rfl
  have hdurable : durableOfText rB9 = none := by
    rw [show rB9 = printTextOf [] rB9S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) rB9_textOk rB9_ne]
    rfl
  have hrowsH : M.rowsHold rB9 h :=
    rowsHold_printNil hE rB9_textOk rB9_ne hplat hblind hholds
  have hHb03 : Hb xLockB9 0 3 :=
    Hb.po ⟨by omega, lockWaitEvB9, lockAcq1EvB9, rfl, rfl, rfl, rfl, rfl⟩
  have hHb09 : Hb xLockB9 0 9 :=
    Hb.po ⟨by omega, lockWaitEvB9, lockWaitEvB9, rfl, rfl, rfl, rfl, rfl⟩
  have hHb36 : Hb xLockB9 3 6 :=
    Hb.po ⟨by omega, lockAcq1EvB9, lockRelEvB9, rfl, rfl, rfl, rfl, rfl⟩
  have hHb39 : Hb xLockB9 3 9 :=
    Hb.po ⟨by omega, lockAcq1EvB9, lockWaitEvB9, rfl, rfl, rfl, rfl, rfl⟩
  have hHb612 : Hb xLockB9 6 12 :=
    Hb.po ⟨by omega, lockRelEvB9, lockAcq2EvB9, rfl, rfl, rfl, rfl, rfl⟩
  have hHb912 : Hb xLockB9 9 12 :=
    Hb.po ⟨by omega, lockWaitEvB9, lockAcq2EvB9, rfl, rfl, rfl, rfl, rfl⟩
  have hruntime : Runtime xLockB9 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro a b s g o l kd p hc
        obtain ⟨c, du, ly, _, ha⟩ := hc
        exact (hnoAlloc ha).elim
      · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1
        obtain ⟨c, du, ly, _, ha⟩ := hc1
        exact (hnoAlloc ha).elim
    · intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ _ ha _
      exact (hnoAlloc ha).elim
    · intro j hh e a d w hj
      exact (hnoAccess hj).elim
    · intro j hh e a d w hj
      exact (hnoAccess hj).elim
    · intro i j c c' l r r' hi hj hij
      obtain ⟨hi3, rfl, rfl⟩ := hacq hi
      obtain ⟨hj3, rfl, -⟩ := hacq hj
      rcases hi3 with ⟨h3, -⟩ | ⟨h12, -⟩ <;> rcases hj3 with ⟨h3', -⟩ | ⟨h12', -⟩
      · exact absurd (h3.trans h3'.symm) hij
      · subst h3
        subst h12'
        exact Or.inl ⟨6, rfl, hHb36, hHb612⟩
      · subst h12
        subst h3'
        exact Or.inr (Or.inl ⟨6, rfl, hHb36, hHb612⟩)
      · exact absurd (h12.trans h12'.symm) hij
    · intro j hh e a d hj
      exact (hnoAccess hj).elim
    · intro k i hk
      exact (hnoCrash hk).elim
    · intro i j c c' l hi hj hij
      obtain ⟨hi09, -, -⟩ := hwait hi
      obtain ⟨hj09, -, -⟩ := hwait hj
      rcases hi09 with rfl | rfl <;> rcases hj09 with rfl | rfl
      · exact absurd rfl hij
      · exact Or.inl hHb09
      · exact Or.inr hHb09
      · exact absurd rfl hij
    · intro w₁ w₂ a₂ c₁ c₂ l r₂ hw1 hw2 hc _ _ _
      obtain ⟨-, rfl, -⟩ := hwait hw1
      obtain ⟨-, hc2, -⟩ := hwait hw2
      exact absurd hc2.symm hc
    · refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
        fun i j k h1 h2 => Nat.lt_trans h1 h2, ?_,
        fun i j _ _ hb => ofList_wellFormed_any.hbForward i j hb, ?_⟩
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
      obtain ⟨ha3, rfl, rfl⟩ := hacq ha
      rcases ha3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨0, rfl, hHb03, ?_, ?_⟩
        · rintro ⟨k, hk, -, -⟩
          exact hnoCrash hk
        · intro k r' hk _ h2
          obtain ⟨hk3, -, -⟩ := hacq hk
          rcases hk3 with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact absurd (ofList_wellFormed_any.hbForward 3 3 h2) (Nat.lt_irrefl 3)
          · exact absurd (ofList_wellFormed_any.hbForward 12 3 h2) (by omega)
      · refine ⟨9, rfl, hHb912, ?_, ?_⟩
        · rintro ⟨k, hk, -, -⟩
          exact hnoCrash hk
        · intro k r' hk hwk h2
          obtain ⟨hk3, -, -⟩ := hacq hk
          rcases hk3 with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact absurd (ofList_wellFormed_any.hbForward 9 3 hwk)
              (by omega)
          · exact absurd (ofList_wellFormed_any.hbForward 12 12 h2) (Nat.lt_irrefl 12)
    · intro w₁ w₂ c l hw1 hw2 hb
      obtain ⟨hw09, rfl, rfl⟩ := hwait hw1
      obtain ⟨hw09', -, -⟩ := hwait hw2
      rcases hw09 with rfl | rfl <;> rcases hw09' with rfl | rfl
      · exact absurd (ofList_wellFormed_any.hbForward 0 0 hb) (Nat.lt_irrefl 0)
      · exact Or.inr ⟨3, 1, rfl, hHb03, hHb39⟩
      · exact absurd (ofList_wellFormed_any.hbForward 9 0 hb) (by omega)
      · exact absurd (ofList_wellFormed_any.hbForward 9 9 hb) (Nat.lt_irrefl 9)
  have hexecs : M.execsB rB9 h xLockB9 :=
    execsB_of_classified_ctx0_out0 hmcaE hdoms hdurable hout0 hctx0
      (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
      hthread
      hruntime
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
  refine ⟨rB9, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB9_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xLockB9, hexecs, ?_⟩
  intro hg
  have h31 : LockRanked xLockB9 := hg
  have h12 := h31 3 12 0 0 0 1 2 rfl rfl
  omega

end Gabbro.Core.Goal.M1.RefAB3
