module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.FlowB307a

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread and the flows refuter over B (NV:307), continued from `FlowB307a`: the
  send/tick/touch thread of `r305` and the breaking of `FlowsKeptB` at its first step.
-/

/-- The thread of context `0` for the one-send execution: the send instruction, its
    tick and its touch. -/
theorem thread305 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread x305 (M.code r305) hw 0 (TCtl.init (M.code r305) 0)
      [(0, sendEv305), (1, tickEv305), (2, touchEv305)] := by
  have hpc : (TCtl.init (M.code r305) 0).pc = 0 := by
    simp only [TCtl.init, r305_entry hE]
  have hinstr : (M.code r305).instr (TCtl.init (M.code r305) 0).pc =
      some (.send 0 0 1 0 false none) := by
    rw [hpc, r305_code hE]
    simp only [↓reduceIte]
  have hemits0 : Emits x305 hw (fun ins' => hw.dur ins' 0
        ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt |>.view ins')) 0 0
      ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt)
      (.send 0 0 1 0 false none)
      (.send 0 ⟨((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).reg 0,
        joinLabel (joinLabel (joinLabel 1
          (((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).lab 0))
          (if false && ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).rel 0
            then 0 else ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).lab 0))
        (((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).ctlLab),
        ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).reg 0⟩
        0 false none)
      ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next :=
    Emits.send 0 0 1 0 false none none rfl
  rw [show ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).reg 0 = 0 from rfl,
    show ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).lab 0 = 0 from rfl,
    show ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).rel 0 = false from rfl,
    show ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).ctlLab = 0 from rfl] at hemits0
  simp only [joinLabel, Nat.or_zero, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hemits0
  have hemits : Emits x305 hw (fun ins' => hw.dur ins' 0
        ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt |>.view ins')) 0 0
      ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt)
      (.send 0 0 1 0 false none) sendEv305
      ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next := hemits0
  have hdom : x305.DomainAt 0 0 0 := domainAt305 0
  have hrest : Thread x305 (M.code r305) hw 0
      { ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next with
        owed := some ⟨.send 0 0 1 0 false none,
          (TCtl.init (M.code r305) 0).view (.send 0 0 1 0 false none),
          (TCtl.init (M.code r305) 0).touchOf
            ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next
            (.send 0 0 1 0 false none), hw.timingCell 0, 0, false⟩ }
      [(1, tickEv305), (2, touchEv305)] := by
    have hu : x305.uarchAt 1 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread x305 (M.code r305) hw 0
        { ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next with
          owed := some ⟨.send 0 0 1 0 false none,
            (TCtl.init (M.code r305) 0).view (.send 0 0 1 0 false none),
            (TCtl.init (M.code r305) 0).touchOf
              ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next
              (.send 0 0 1 0 false none), hw.timingCell 0, 0, true⟩ }
        [(2, touchEv305)] := by
      rw [show touchEv305 = .touch 0 (hw.timingCell 0)
          (hw.touch (x305.uarchAt 2 (hw.timingCell 0)) (.send 0 0 1 0 false none)
            ((TCtl.init (M.code r305) 0).touchOf
              ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next
              (.send 0 0 1 0 false none))) from by
        simp only [touchEv305, tcell 0, htouch]]
      exact @Thread.touch x305 (M.code r305) hw 0 _ ⟨.send 0 0 1 0 false none,
            (TCtl.init (M.code r305) 0).view (.send 0 0 1 0 false none),
            (TCtl.init (M.code r305) 0).touchOf
              ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next
              (.send 0 0 1 0 false none), hw.timingCell 0, 0, true⟩ 2 [] rfl rfl
            (Thread.done _)
    rw [show tickEv305 = .tick 0 (hw.dur (.send 0 0 1 0 false none) 0
        ((TCtl.init (M.code r305) 0).view (.send 0 0 1 0 false none))) false from by
      simp only [tickEv305, hdur]]
    exact @Thread.tick x305 (M.code r305) hw 0 _ ⟨.send 0 0 1 0 false none,
          (TCtl.init (M.code r305) 0).view (.send 0 0 1 0 false none),
          (TCtl.init (M.code r305) 0).touchOf
            ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next
            (.send 0 0 1 0 false none), hw.timingCell 0, 0, false⟩ 1
          [(2, touchEv305)] rfl rfl hu htick
  exact Thread.emit 0 0 rfl hinstr hemits hdom hrest

/-- NV:307: a refused well-formed text breaking the flow leg over B. -/
theorem k3m1_nv307 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r305 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ¬ FlowsKeptB (M.execsB p h) (M.code p) h (M.decl p).outside (M.decl p).level := by
  obtain ⟨h, hplat, -, -, -, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by simp only [hdurEq]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by simp only [htouchEq]
  have htcell : ∀ d, h.timingCell d = 0 := fun d => by simp only [htcellEq]
  have hrows : M.rowsHold r305 h := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [r305_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have hmem7 : (7 : Nat) ∈ [3, 5, 7, 10, 12, 15] :=
          List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self)
        exact hholds 7 hmem7
      · have hmem3 : (3 : Nat) ∈ [3, 5, 7, 10, 12, 15] := List.mem_cons_self
        exact hholds 3 hmem3
    · have hos : osOfText r305 = 0 := by
        show osOfText (printTextOf [] r305S) = 0
        rw [osOfText_printTextOf r305_declPrintable r305_textOk r305_ne]
        rfl
      rw [hblindH, hos]
      rfl
  have hthread : Thread x305 (M.code r305) h 0 (TCtl.init (M.code r305) 0)
      [(0, sendEv305), (1, tickEv305), (2, touchEv305)] :=
    thread305 hE hdur htouch htcell
  have hpre : ∀ j c₀ hs, x305.event j = some (.preempt c₀ 0 hs) →
      ∀ p ∈ [(0, sendEv305), (1, tickEv305), (2, touchEv305)], j < p.1 →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
        x305.event k = some .crash :=
    fun j c₀ hs hj => (no305_preempt hj).elim
  have hpre2 : ∀ j c₀ hs, x305.event j = some (.preempt c₀ 0 hs) →
      ∀ p ∈ [(0, sendEv305), (1, tickEv305), (2, touchEv305)], p.1 < j →
      (∀ q ∈ [(0, sendEv305), (1, tickEv305), (2, touchEv305)], p.1 < q.1 → q.1 < j →
        ∃ m, q.2 = .recv 0 m) →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs hj => (no305_preempt hj).elim
  have houtside : ∀ c, (M.decl r305).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] r305S)).outside c = false
    rw [decl_outside_printTextOf r305_declPrintable r305_textOk r305_ne]
    rfl
  have hx305 : M.execsB r305 h x305 := by
    refine ⟨⟨ofList_wellFormed evs305 _ no305_sw, ?_, runtime305,
      fun i l v hi => (no305_fault hi).elim,
      fun i hi => (no305_crash hi).elim, fun _ => mca305,
      fun i cell w hi => (no305_noise hi).elim,
      fun i l hi => (no305_writeBack hi).elim, ?_, rfl⟩,
      ?_, fun i c m hi => (no305_recv hi).elim,
      fun i hh e a d hi => (no305_access hi).elim,
      fun i l v hi => (no305_fault hi).elim,
      fun i c base size gen owner label kind purpose du ly shp hi =>
        (no305_alloc hi).elim⟩
    · funext c
      show (fun _ => 0) c = domainsOfText r305 c
      show (0 : Nat) = domainsOfText (printTextOf [] r305S) c
      rw [domainsOfText_printTextOf r305_declPrintable r305_textOk r305_ne]
      rfl
    · intro c
      by_cases hc : c = 0
      · subst hc
        exact ⟨[(0, sendEv305), (1, tickEv305), (2, touchEv305)], eventsOf305_zero,
          fun _ => ⟨hthread, fun hne => absurd rfl hne, hpre, hpre2⟩,
          fun ht => absurd ht (by rw [houtside 0]; exact Bool.false_ne_true)⟩
      · have hpreC : ∀ j c₀ hs, x305.event j = some (.preempt c₀ c hs) →
            ∀ p ∈ ([] : List (Nat × Ev)), j < p.1 →
            (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
              x305.event k = some .crash :=
          fun j c₀ hs hj => (no305_preempt hj).elim
        have hpreC2 : ∀ j c₀ hs, x305.event j = some (.preempt c₀ c hs) →
            ∀ p ∈ ([] : List (Nat × Ev)), p.1 < j →
            (∀ q ∈ ([] : List (Nat × Ev)), p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
            (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨
              (∃ cell w, p.2 = .touch c cell w) ∨
              (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
              ∃ pc r v h, p.2 = .glitch c pc r v h :=
          fun j c₀ hs hj => (no305_preempt hj).elim
        exact ⟨[], eventsOf305_ne hc,
          fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, hpreC,
            hpreC2⟩,
          fun ht => absurd ht (by rw [houtside c]; exact Bool.false_ne_true)⟩
    · show none = durableOfText r305
      show none = durableOfText (printTextOf [] r305S)
      rw [durableOfText_printTextOf r305_declPrintable r305_textOk r305_ne]
      rfl
  refine ⟨r305, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r305_wellFormed, hrows, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  intro hfk
  have hpcInit : (TCtl.init (M.code r305) 0).pc = 0 := by
    simp only [TCtl.init, r305_entry hE]
  have hinstr : (M.code r305).instr (TCtl.init (M.code r305) 0).pc =
      some (.send 0 0 1 0 false none) := by
    rw [hpcInit, r305_code hE]
    simp only [↓reduceIte]
  have hemits0 : Emits x305 h (fun ins' => h.dur ins' 0
        ((TCtl.init (M.code r305) 0).view ins')) 0 0
      (TCtl.init (M.code r305) 0) (.send 0 0 1 0 false none)
      (.send 0 ⟨(TCtl.init (M.code r305) 0).reg 0,
        joinLabel (joinLabel (joinLabel 1 ((TCtl.init (M.code r305) 0).lab 0))
          (if false && (TCtl.init (M.code r305) 0).rel 0
            then 0 else (TCtl.init (M.code r305) 0).lab 0))
        ((TCtl.init (M.code r305) 0).ctlLab),
        (TCtl.init (M.code r305) 0).reg 0⟩ 0 false none)
      (TCtl.init (M.code r305) 0).next :=
    Emits.send 0 0 1 0 false none none rfl
  rw [show (TCtl.init (M.code r305) 0).reg 0 = 0 from rfl,
    show (TCtl.init (M.code r305) 0).lab 0 = 0 from rfl,
    show (TCtl.init (M.code r305) 0).rel 0 = false from rfl,
    show (TCtl.init (M.code r305) 0).ctlLab = 0 from rfl] at hemits0
  simp only [joinLabel, Nat.or_zero, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hemits0
  have hemits : Emits x305 h (fun ins' => h.dur ins' 0
        ((TCtl.init (M.code r305) 0).view ins')) 0 0
      (TCtl.init (M.code r305) 0) (.send 0 0 1 0 false none) sendEv305
      (TCtl.init (M.code r305) 0).next := hemits0
  have hvisits : ShadowVisits x305 (M.code r305) h 0 (TCtl.init (M.code r305) 0)
      Shadow.empty [(0, sendEv305), (1, tickEv305), (2, touchEv305)]
      (TCtl.init (M.code r305) 0) Shadow.empty
      [(0, sendEv305), (1, tickEv305), (2, touchEv305)] :=
    ShadowVisits.here hthread
  have hfl : Flows ((Shadow.empty.at (TCtl.init (M.code r305) 0).pc).sendLab 0 0 1 false
      ((TCtl.init (M.code r305) 0).rel 0)) 0 :=
    hfk.1 x305 hx305 0 [(0, sendEv305), (1, tickEv305), (2, touchEv305)]
      (TCtl.init (M.code r305) 0) Shadow.empty 0 sendEv305
      [(1, tickEv305), (2, touchEv305)] (.send 0 0 1 0 false none) 0
      (TCtl.init (M.code r305) 0).next (houtside 0) eventsOf305_zero hvisits rfl
      hinstr hemits
  have hsendlab : ((Shadow.empty (α := Nat)).at (TCtl.init (M.code r305) 0).pc).sendLab 0 0 1 false
      ((TCtl.init (M.code r305) 0).rel 0) = 1 := by
    simp only [Shadow.sendLab, Shadow.at, Shadow.ctlLab, Shadow.empty, TCtl.init,
      List.filter_nil, List.foldl_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Nat.or_zero, Nat.zero_or]
  rw [hsendlab] at hfl
  exact absurd hfl (by decide)

end Gabbro.Core.Goal.M1.RefNamed
