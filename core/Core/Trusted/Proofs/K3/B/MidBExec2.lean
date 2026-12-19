module

public import Core.Trusted.Proofs.K3.B.MidBExec

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

theorem threadWB {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xWB (M0.code p0) hw 0 (TCtl.init (M0.code p0) 0)
      [(0, tickEvN), (1, touchEvN), (2, sendEvN), (4, tickEvN), (5, touchEvN)] := by
  have hpc : (TCtl.init (M0.code p0) 0).pc = 3 := p0_code_entry 0
  have hinstrC : (M0.code p0).instr (TCtl.init (M0.code p0) 0).pc =
      some (.const 0 0) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  have hdomC : xWB.DomainAt 0
      (nextIndex xWB [(0, tickEvN), (1, touchEvN), (2, sendEvN), (4, tickEvN), (5, touchEvN)]) 0 :=
    memWB_domainAt_zero (fun i e hi => evsWB_cases hi) _
  have hpc1 : (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
      (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.pc = 4 := by
    show (TCtl.init (M0.code p0) 0).pc + 1 = 4
    rw [hpc]
  have hinstrS : (M0.code p0).instr
        ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc1, p0_code_instr]
    simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte, ↓reduceIte]
  have hemits : Emits xWB hw (fun ins' => hw.dur ins' 0
        (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
          (M0.code p0).joinAt).view ins')) 0 2
      ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
        (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
        (M0.code p0).joinAt)
      (.send 0 0 0 0 false none) sendEvN
      ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
        (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
        (M0.code p0).joinAt).next :=
    Emits.send 0 0 0 0 false none none rfl
  have hdomS : xWB.DomainAt 0 2 0 := memWB_domainAt_zero (fun i e hi => evsWB_cases hi) 2
  have hrest : Thread xWB (M0.code p0) hw 0
      { (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
          (M0.code p0).joinAt).next) with
        owed := some ⟨.send 0 0 0 0 false none,
          ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
            (.send 0 0 0 0 false none),
          ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
            (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
              (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩ }
      [(4, tickEvN), (5, touchEvN)] := by
    have hu : xWB.uarchAt 4 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread xWB (M0.code p0) hw 0
        { (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
            (M0.code p0).joinAt).next) with
          owed := some ⟨.send 0 0 0 0 false none,
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, true⟩ }
        [(5, touchEvN)] := by
      rw [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xWB.uarchAt 5 (hw.timingCell 0)) (.send 0 0 0 0 false none)
            (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xWB (M0.code p0) hw 0 _ ⟨.send 0 0 0 0 false none,
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, true⟩
            5 [] rfl rfl (Thread.done _)
    rw [show tickEvN = .tick 0 (hw.dur (.send 0 0 0 0 false none) 0
        (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
          (.send 0 0 0 0 false none))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xWB (M0.code p0) hw 0 _ ⟨.send 0 0 0 0 false none,
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩
            4 [(5, touchEvN)] rfl rfl hu htick
  have hsend : Thread xWB (M0.code p0) hw 0
      ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
        (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
      [(2, sendEvN), (4, tickEvN), (5, touchEvN)] :=
    Thread.emit 0 0 rfl hinstrS hemits hdomS hrest
  have htouchC : Thread xWB (M0.code p0) hw 0
      { ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next) with
        owed := some ⟨.const 0 0, (TCtl.init (M0.code p0) 0).view (.const 0 0),
          (TCtl.init (M0.code p0) 0).touchOf
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
            (.const 0 0), hw.timingCell 0, 0, true⟩ }
      [(1, touchEvN), (2, sendEvN), (4, tickEvN), (5, touchEvN)] := by
    nth_rewrite 1 [show touchEvN = .touch 0 (hw.timingCell 0)
        (hw.touch (xWB.uarchAt 1 (hw.timingCell 0)) (.const 0 0)
          ((TCtl.init (M0.code p0) 0).touchOf
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
            (.const 0 0))) from by
      simp only [touchEvN, tcell 0, htouch]]
    exact @Thread.touch xWB (M0.code p0) hw 0
        { ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next) with
          owed := some ⟨.const 0 0, (TCtl.init (M0.code p0) 0).view (.const 0 0),
            (TCtl.init (M0.code p0) 0).touchOf
              ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
              (.const 0 0), hw.timingCell 0, 0, true⟩ } ⟨.const 0 0,
          (TCtl.init (M0.code p0) 0).view (.const 0 0),
          (TCtl.init (M0.code p0) 0).touchOf
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
            (.const 0 0), hw.timingCell 0, 0, true⟩
        1 [(2, sendEvN), (4, tickEvN), (5, touchEvN)] rfl rfl hsend
  have hu0 : xWB.uarchAt 0 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  nth_rewrite 1 [show tickEvN = .tick 0 (hw.dur (.const 0 0) 0
      ((TCtl.init (M0.code p0) 0).view (.const 0 0))) false from by
    simp only [tickEvN, hdur]]
  exact Thread.silent 0 0 rfl hinstrC (Silent.const 0 0) hdomC
    (@Thread.tick xWB (M0.code p0) hw 0 _ ⟨.const 0 0,
      (TCtl.init (M0.code p0) 0).view (.const 0 0),
      (TCtl.init (M0.code p0) 0).touchOf
        ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
        (.const 0 0), hw.timingCell 0, 0, false⟩ 0
      [(1, touchEvN), (2, sendEvN), (4, tickEvN), (5, touchEvN)] rfl rfl hu0 htouchC)

theorem execsBWB_of_mem {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {evs0 : List (Nat × Ev)} (hev0 : (Execution.ofList evs (fun _ => 0) none).EventsOf 0 evs0)
    {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0)
    (htouches : ∀ cell, hw.outsideTouches cell = true)
    (hcrash : hw.crashes = true)
    (hthread : Thread (Execution.ofList evs (fun _ => 0) none) (M0.code p0) hw 0
      (TCtl.init (M0.code p0) 0) evs0) :
    M0.execsB p0 hw (Execution.ofList evs (fun _ => 0) none) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdomains, -⟩ :=
    p0_decl
  have houtside : ∀ c, (M0.decl p0).outside c = false := fun c => p0_decl.1 c
  have hpre : ∀ j c₀ hs, (Execution.ofList evs (fun _ => 0) none).event j =
      some (.preempt c₀ 0 hs) → ∀ p ∈ evs0, j < p.1 →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
        (Execution.ofList evs (fun _ => 0) none).event k = some .crash :=
    fun j c₀ hs hj => (memWB_no_preempt hmem hj).elim
  have hpre2 : ∀ j c₀ hs, (Execution.ofList evs (fun _ => 0) none).event j =
      some (.preempt c₀ 0 hs) → ∀ p ∈ evs0, p.1 < j →
      (∀ q ∈ evs0, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv 0 m) →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs hj => (memWB_no_preempt hmem hj).elim
  refine ⟨⟨ofList_wellFormed evs _ (memWB_no_sw hmem), ?_, memWB_runtime hmem,
    fun i l v hi => (memWB_no_fault hmem hi).elim,
    fun i hi => (memWB_no_crash hmem hi).elim, fun _ => memWB_mca hmem,
    fun i cell w hi => htouches cell,
    fun _ _ _ => hcrash, fun i l hi => (memWB_no_drainDev hmem hi).elim,
    fun i h e hi => (memWB_no_devWrite hmem hi).elim, ?_, rfl⟩,
    (p0_selections.2.2.1).symm, fun i c m hi => (memWB_no_recv hmem hi).elim,
    fun i hh e a d hi => (memWB_no_access hmem hi).elim,
    fun i l v hi => (memWB_no_fault hmem hi).elim,
    fun i c base size gen owner label kind purpose dur ly shp hi =>
      (memWB_no_alloc hmem hi).elim⟩
  · funext c
    exact (hdomains c).symm
  · intro c
    by_cases hc : c = 0
    · subst hc
      exact ⟨evs0, hev0, fun _ => ⟨hthread, fun hne => absurd rfl hne, hpre, hpre2⟩,
        fun ht => absurd ht (by rw [houtside 0]; exact Bool.false_ne_true)⟩
    · have hpreC : ∀ j c₀ hs, (Execution.ofList evs (fun _ => 0) none).event j =
          some (.preempt c₀ c hs) → ∀ p ∈ ([] : List (Nat × Ev)), j < p.1 →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
            (Execution.ofList evs (fun _ => 0) none).event k = some .crash :=
        fun j c₀ hs hj => (memWB_no_preempt hmem hj).elim
      have hpreC2 : ∀ j c₀ hs, (Execution.ofList evs (fun _ => 0) none).event j =
          some (.preempt c₀ c hs) → ∀ p ∈ ([] : List (Nat × Ev)), p.1 < j →
          (∀ q ∈ ([] : List (Nat × Ev)), p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
            (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
            ∃ pc r v h, p.2 = .glitch c pc r v h :=
        fun j c₀ hs hj => (memWB_no_preempt hmem hj).elim
      exact ⟨[], memWB_eventsOf_ne_zero hmem hc,
        fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, hpreC, hpreC2⟩,
        fun ht => absurd ht (by rw [houtside c]; exact Bool.false_ne_true)⟩

/-- The write-back execution is an execution of `p0` in B under crashing hardware with unit
    durations and touches, one timing cell, and the outside touching every timing cell. -/
theorem xWB_execsB {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0)
    (htouches : ∀ cell, hw.outsideTouches cell = true) (hcrash : hw.crashes = true) :
    M0.execsB p0 hw xWB :=
  execsBWB_of_mem (fun i e hi => evsWB_cases hi) xWB_eventsOf_zero hdur htouch tcell
    htouches hcrash (threadWB hdur htouch tcell)

end Gabbro.Core.Goal
