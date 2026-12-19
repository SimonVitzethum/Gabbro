module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB2
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuters (NV:230), the bridge from a classified single-context
  execution: an execution built from an event list all of whose events lie in
  context `0`, with no fault, crash, noise, write-back or forced exit, whose
  context-`0` thread follows the code and which is runtime-consistent, is an
  execution of B (`execsB_of_classified_ctx0`), once and for all such lists.
  The classification of the plain send/tick/touch list and its thread for the
  reach refuter `r29` follow, then the `ReachKept` refutation (index `28`).
-/

/-- The bridge: a classified single-context execution is an execution of B. -/
theorem execsB_of_classified_ctx0 {M : CodeModel} {p : String} {hw : Hw}
    {evs : List Ev} {idx : List (Nat × Ev)}
    (hmca : hw.mca = false) (hdoms : ∀ c, M.initDom p c = 0)
    (hdurable : durableOfText p = none)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hctx0 : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e.ctx = 0)
    (hEvents : (Execution.ofList evs (fun _ => 0) none).EventsOf 0 idx)
    (hThread : Thread (Execution.ofList evs (fun _ => 0) none) (M.code p) hw 0
      (TCtl.init (M.code p) 0) idx)
    (hRuntime : Runtime (Execution.ofList evs (fun _ => 0) none))
    (hNoFault : ∀ (i l v : Nat), evs[i]? = some (.fault l v) → False)
    (hNoCrash : ∀ i : Nat, evs[i]? = some .crash → False)
    (hNoNoise : ∀ (i cell w : Nat), evs[i]? = some (.noise cell w) → False)
    (hNoWriteBack : ∀ (i l : Nat), evs[i]? = some (.writeBack l) → False)
    (hNoDrain : ∀ (i l : Nat), evs[i]? = some (.drainDev l) → False)
    (hNoDevWrite : ∀ (i : Nat) (hh : Handle) (e : Event),
      evs[i]? = some (.devWrite hh e) → False)
    (hNoPreempt : ∀ (i c c' : Nat) (hs : List Handle) shp,
      evs[i]? = some (.preempt c c' hs shp) → False)
    (hRecv : ∀ (i c : Nat) (m : Message), evs[i]? = some (.recv c m) →
      m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64)
    (hAccess : ∀ (i : Nat) (hh : Handle) (e : Event) (a : Option Nat) (d : Nat),
      evs[i]? = some (.access hh e a d) → (M.decl p).outside e.ctx = true →
      e.value < 2 ^ 64)
    (hAlloc : ∀ (i c base size gen owner label purpose du shp : Nat)
      (kind : CellKind) (ly : Nat → Option (Nat × Nat)),
      evs[i]? = some (.alloc c base size gen owner label kind purpose du ly shp) →
      (M.decl p).outside c = true →
      label = (M.decl p).clearance c ∧ owner = M.initDom p c ∧
        (∀ (i : Nat) (c d : Ctx) (h : Handle) (a : Option Nat) (shp : Nat),
          (Execution.ofList evs (fun _ => 0) none).event i = some (.grant c d h a shp) →
            (M.decl p).outside c = true → shp = (M.decl p).clearance c) ∧
        ∀ (i : Nat) (c d : Ctx) (h : Handle) (shp : Nat),
          (Execution.ofList evs (fun _ => 0) none).event i = some (.share c d h shp) →
            (M.decl p).outside c = true → shp = (M.decl p).clearance c) :
    M.execsB p hw (Execution.ofList evs (fun _ => 0) none) := by
  have hpre : ∀ j c₀ hs shp, (Execution.ofList evs (fun _ => 0) none).event j =
      some (.preempt c₀ 0 hs shp) → ∀ p ∈ idx, j < p.1 →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨
        ∃ k, j < k ∧ k < p.1 ∧
          (Execution.ofList evs (fun _ => 0) none).event k = some .crash :=
    fun j c₀ hs hj => (hNoPreempt j c₀ 0 hs hj).elim
  have hpre2 : ∀ j c₀ hs shp, (Execution.ofList evs (fun _ => 0) none).event j =
      some (.preempt c₀ 0 hs shp) → ∀ p ∈ idx, p.1 < j →
      (∀ q ∈ idx, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv 0 m) →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs hj => (hNoPreempt j c₀ 0 hs hj).elim
  refine ⟨⟨ofList_wellFormed_any, ?_, hRuntime,
    fun i l v hi => (hNoFault i l v hi).elim,
    fun i hi => (hNoCrash i hi).elim,
    fun hm => absurd hm (by rw [hmca]; exact Bool.false_ne_true),
    fun i cell w hi => (hNoNoise i cell w hi).elim,
    fun i l hi => (hNoWriteBack i l hi).elim,
    fun i l hi => (hNoDrain i l hi).elim,
    fun i hh e hi => (hNoDevWrite i hh e hi).elim, ?_, rfl⟩,
    ?_, fun i c m hi => hRecv i c m hi,
    fun i hh e a d hi => hAccess i hh e a d hi,
    fun i l v hi => (hNoFault i l v hi).elim,
    fun i c base size gen owner label kind purpose du ly shp hi =>
      hAlloc i c base size gen owner label purpose du shp kind ly hi⟩
  · funext c
    show (0 : Nat) = M.initDom p c
    exact (hdoms c).symm
  · intro c
    by_cases hc : c = 0
    · subst hc
      exact ⟨idx, hEvents,
        fun _ => ⟨hThread, fun hne => absurd rfl hne, hpre, hpre2⟩,
        fun ht => absurd ht (by rw [hout 0]; exact Bool.false_ne_true)⟩
    · exact ⟨[], eventsOf_empty_of_ctx0 hc hctx0 hNoCrash,
        fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil,
          fun j c₀ hs hj => (hNoPreempt j c₀ c hs hj).elim,
          fun j c₀ hs hj => (hNoPreempt j c₀ c hs hj).elim⟩,
        fun ht => absurd ht (by rw [hout c]; exact Bool.false_ne_true)⟩
  · show none = durableOfText p
    rw [hdurable]

/-- The events of context `0` in the plain send execution are its three
    events. -/
theorem eventsOfPlain3_zero :
    xPlain.EventsOf 0 [(0, sendEvN), (1, tickEvN), (2, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsPlain[a]? = some ea →
      evsPlain[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false →
      eb.ofHw = false → Hb xPlain a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi3 : i < 3 := (List.getElem_of_getElem? hi).1
    have hc := evsPlain_cases hi
    rcases hc with rfl | rfl | rfl | rfl <;> interval_cases i <;>
      first
        | exact List.mem_cons_self
        | exact List.mem_cons_of_mem _ List.mem_cons_self
        | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        | (rw [show xPlain.event 0 = some sendEvN from rfl] at hi; cases hi)
        | (rw [show xPlain.event 1 = some tickEvN from rfl] at hi; cases hi)
        | (rw [show xPlain.event 2 = some touchEvN from rfl] at hi; cases hi)
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        subst hp
        exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- The thread of context `0` for the single send of `r29`: the send, its tick
    and its touch. -/
theorem threadSend29 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xPlain (M.code r29) hw 0 (TCtl.init (M.code r29) 0)
      [(0, sendEvN), (1, tickEvN), (2, touchEvN)] := by
  have hcode : M.code r29 = elaborateText r29 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r29D r29S) = []
      rw [devicesOfText_printTextOf r29_declPrintable r29_textOk r29_ne]
      rfl)
  have hpc : (TCtl.init (M.code r29) 0).pc = 2 := by
    show (M.code r29).entry 0 = 2
    rw [hcode]
    exact entry_printTextOf_default r29_declPrintable r29_textOk r29_ne 0 (by
      simp only [r29D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr : (M.code r29).instr (TCtl.init (M.code r29) 0).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r29_textOk r29_ne (i := 0)
      (s := .send (.num 0) (.num 0) 0 0 false none)
      (by simp only [r29S, List.getElem?_cons_zero])
    simpa only [r29, elaborateStmt, elaborateOperand, Option.map_none,
      show r29D.length + 0 = 2 from rfl] using h0
  have hemits : Emits xPlain hw (fun ins' => hw.dur ins' 0
        ((TCtl.init (M.code r29) 0).atJoin (M.code r29).joinAt |>.view ins')) 0 0
      ((TCtl.init (M.code r29) 0).atJoin (M.code r29).joinAt)
      (.send 0 0 0 0 false none) sendEvN
      ((TCtl.init (M.code r29) 0).atJoin (M.code r29).joinAt).next := by
    convert Emits.send 0 0 0 0 false none none rfl using 2
    simp only [sendEvN, TCtl.atJoin, TCtl.init, TCtl.ctlLab, List.filter_nil,
      List.foldl_nil, joinLabel_zero_left, joinLabel_zero_right, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  have hdom : xPlain.DomainAt 0 0 0 :=
    mem4_domainAt_zero (fun i e hi => evsPlain_cases hi) 0
  have hrest : Thread xPlain (M.code r29) hw 0
      { ((TCtl.init (M.code r29) 0).atJoin (M.code r29).joinAt).next with
        owed := some ⟨.send 0 0 0 0 false none,
          (TCtl.init (M.code r29) 0).view (.send 0 0 0 0 false none),
          (TCtl.init (M.code r29) 0).touchOf
            (((TCtl.init (M.code r29) 0).atJoin (M.code r29).joinAt).next)
            (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩ }
      [(1, tickEvN), (2, touchEvN)] := by
    have hu : xPlain.uarchAt 1 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread xPlain (M.code r29) hw 0
        { ((TCtl.init (M.code r29) 0).atJoin (M.code r29).joinAt).next with
          owed := some ⟨.send 0 0 0 0 false none,
            (TCtl.init (M.code r29) 0).view (.send 0 0 0 0 false none),
            (TCtl.init (M.code r29) 0).touchOf
              (((TCtl.init (M.code r29) 0).atJoin (M.code r29).joinAt).next)
              (.send 0 0 0 0 false none), hw.timingCell 0, 0, true⟩ }
        [(2, touchEvN)] := by
      rw [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xPlain.uarchAt 2 (hw.timingCell 0)) (.send 0 0 0 0 false none)
            ((TCtl.init (M.code r29) 0).touchOf
              (((TCtl.init (M.code r29) 0).atJoin (M.code r29).joinAt).next)
              (.send 0 0 0 0 false none))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xPlain (M.code r29) hw 0 _ ⟨.send 0 0 0 0 false none,
            (TCtl.init (M.code r29) 0).view (.send 0 0 0 0 false none),
            (TCtl.init (M.code r29) 0).touchOf
              (((TCtl.init (M.code r29) 0).atJoin (M.code r29).joinAt).next)
              (.send 0 0 0 0 false none), hw.timingCell 0, 0, true⟩
        2 [] rfl rfl (Thread.done _)
    rw [show tickEvN = .tick 0 (hw.dur (.send 0 0 0 0 false none) 0
        ((TCtl.init (M.code r29) 0).view (.send 0 0 0 0 false none))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xPlain (M.code r29) hw 0 _ ⟨.send 0 0 0 0 false none,
            (TCtl.init (M.code r29) 0).view (.send 0 0 0 0 false none),
            (TCtl.init (M.code r29) 0).touchOf
              (((TCtl.init (M.code r29) 0).atJoin (M.code r29).joinAt).next)
              (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩
        1 [(2, touchEvN)] rfl rfl hu htick
  exact Thread.emit 0 0 rfl hinstr hemits hdom hrest

/-- NV:230 index `28` (`ReachKept`): the send of `r29` is on channel `0`,
    outside the declared reach `[1]` of context `0`. -/
theorem k3m1_nv230_j28 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r29 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 28 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _,
      htcellE, _, hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hmem4 : ∀ (i : Nat) (e : Ev), evsPlain[i]? = some e →
      e = sendEvN ∨ e = noiseEvN ∨ e = tickEvN ∨ e = touchEvN :=
    fun i e hi => evsPlain_cases hi
  have hctx0 : ∀ (i : Nat) (e : Ev), evsPlain[i]? = some e → e.ctx = 0 := by
    intro i e hi
    have hm := List.mem_of_getElem? hi
    simp only [evsPlain, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hm
    rcases hm with rfl | rfl | rfl <;> rfl
  have houtall : ∀ c, (M.decl r29).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf r29D r29S)).outside c = false
    rw [decl_outside_printTextOf r29_declPrintable r29_textOk r29_ne]
    rfl
  have hdoms : ∀ c, M.initDom r29 c = 0 := by
    intro c
    show domainsOfText r29 c = 0
    rw [show r29 = printTextOf r29D r29S from rfl,
      domainsOfText_printTextOf r29_declPrintable r29_textOk r29_ne]
    rfl
  have hdurable : durableOfText r29 = none := by
    rw [show r29 = printTextOf r29D r29S from rfl,
      durableOfText_printTextOf r29_declPrintable r29_textOk r29_ne]
    rfl
  have hrow : ∀ i ∈ rowsOfText r29, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r29 = [] := by
      show rowsOfText (printTextOf r29D r29S) = []
      rw [rowsOfText_printTextOf r29_declPrintable r29_textOk r29_ne]
      simp only [r29D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r29 = 0 := by
    show osOfText (printTextOf r29D r29S) = 0
    rw [osOfText_printTextOf r29_declPrintable r29_textOk r29_ne]
    rfl
  have hrowsH : M.rowsHold r29 h :=
    rowsHold_printHeader hE r29_declPrintable r29_textOk r29_ne hplat hblind
      hholds hrow hos
  have hexecs : M.execsB r29 h xPlain :=
    execsB_of_classified_ctx0 hmcaE hdoms hdurable houtall hctx0
      eventsOfPlain3_zero (threadSend29 hE hdur htouch tcell)
      (mem4_runtime hmem4)
      (fun i l v hi => mem4_no_fault hmem4 hi)
      (fun i hi => mem4_no_crash hmem4 hi)
      (fun i cell w hi => by
        have hm := List.mem_of_getElem? hi
        simp only [evsPlain, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false, sendEvN, tickEvN, touchEvN, reduceCtorEq] at hm)
      (fun i l hi => mem4_no_writeBack hmem4 hi)
      (fun i l hi => mem4_no_drainDev hmem4 hi)
      (fun i hh e hi => mem4_no_devWrite hmem4 hi)
      (fun i c c' hs hi => mem4_no_preempt hmem4 hi)
      (fun i c m hi => (mem4_no_recv hmem4 hi).elim)
      (fun i hh e a d hi _ => (mem4_no_access hmem4 hi).elim)
      (fun i c base size gen owner label purpose du shp kind ly hi _ =>
        (mem4_no_alloc hmem4 hi).elim)
  refine ⟨r29, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r29_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xPlain, hexecs, ?_⟩
  intro hg
  have h28 : xPlain.ReachKept (M.decl r29).reach
      (fun c => (M.decl r29).outside c || deviceCtx r29 c) := hg
  have h0 := h28 0 sendEvN rfl
  have hreach : (M.decl r29).reach 0 = some ([1], [0]) := by
    show (Decl.ofText (printTextOf r29D r29S)).reach 0 = some ([1], [0])
    rw [decl_reach_printTextOf r29_declPrintable r29_textOk r29_ne]
    rfl
  have hmem := h0 ([1], [0]) hreach
  exact absurd hmem (by simp only [List.mem_singleton]; omega)

end Gabbro.Core.Goal.M1.RefAB3
