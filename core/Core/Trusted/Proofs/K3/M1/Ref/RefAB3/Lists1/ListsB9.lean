module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB8

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  Generic infrastructure for the B-side refuters (NV:230): a classified
  single-context bridge that needs only `outside 0 = false` (the other
  contexts have no events), the three-event executions `[ev, tick, touch]`
  over classified events, and the `SharesConfined` refutation (index `23`)
  on the share text `r25` through them.
-/

/-- The bridge with only context `0` required to be no outside party: every
    other context has no events in a context-`0` execution, so its outside
    branch is vacuous. -/
theorem execsB_of_classified_ctx0_out0 {M : CodeModel} {p : String} {hw : Hw}
    {evs : List Ev} {idx : List (Nat × Ev)}
    (hmca : hw.mca = false) (hdoms : ∀ c, M.initDom p c = 0)
    (hdurable : durableOfText p = none)
    (hout0 : (M.decl p).outside 0 = false)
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
      label = (M.decl p).clearance c ∧ owner = M.initDom p c) :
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
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨
        (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs hj => (hNoPreempt j c₀ 0 hs hj).elim
  have hgrant0 : ∀ j c' d hh a shp',
      (Execution.ofList evs (fun _ => 0) none).event j =
        some (.grant c' d hh a shp') →
      (M.decl p).outside c' = true → shp' = (M.decl p).clearance c' := by
    intro j c' d hh a shp' hj hou'
    have h0 : c' = 0 := hctx0 j (.grant c' d hh a shp') hj
    subst h0
    rw [hout0] at hou'
    exact (Bool.false_ne_true hou').elim
  have hshare0 : ∀ j c' d hh shp',
      (Execution.ofList evs (fun _ => 0) none).event j =
        some (.share c' d hh shp') →
      (M.decl p).outside c' = true → shp' = (M.decl p).clearance c' := by
    intro j c' d hh shp' hj hou'
    have h0 : c' = 0 := hctx0 j (.share c' d hh shp') hj
    subst h0
    rw [hout0] at hou'
    exact (Bool.false_ne_true hou').elim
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
    fun i c base size gen owner label kind purpose du ly shp hi hou =>
      ⟨(hAlloc i c base size gen owner label purpose du shp kind ly hi hou).1,
        (hAlloc i c base size gen owner label purpose du shp kind ly hi hou).2,
        hgrant0, hshare0⟩⟩
  · funext c
    show (0 : Nat) = M.initDom p c
    exact (hdoms c).symm
  · intro c
    by_cases hc : c = 0
    · subst hc
      exact ⟨idx, hEvents,
        fun _ => ⟨hThread, fun hne => absurd rfl hne, hpre, hpre2⟩,
        fun ht => absurd ht (by rw [hout0]; exact Bool.false_ne_true)⟩
    · have hpreC : ∀ j c₀ hs shp, (Execution.ofList evs (fun _ => 0) none).event j =
          some (.preempt c₀ c hs shp) → ∀ p ∈ ([] : List (Nat × Ev)), j < p.1 →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
            (Execution.ofList evs (fun _ => 0) none).event k = some .crash :=
        fun j c₀ hs hj => (hNoPreempt j c₀ c hs hj).elim
      have hpreC2 : ∀ j c₀ hs shp, (Execution.ofList evs (fun _ => 0) none).event j =
          some (.preempt c₀ c hs shp) → ∀ p ∈ ([] : List (Nat × Ev)), p.1 < j →
          (∀ q ∈ ([] : List (Nat × Ev)), p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨
            (∃ cell w, p.2 = .touch c cell w) ∨
            (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
            ∃ pc r v h, p.2 = .glitch c pc r v h :=
        fun j c₀ hs hj => (hNoPreempt j c₀ c hs hj).elim
      exact ⟨[], eventsOf_empty_of_ctx0 hc hctx0 hNoCrash,
        fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, hpreC, hpreC2⟩,
        fun _ p hp => absurd hp List.not_mem_nil⟩
  · show none = durableOfText p
    rw [hdurable]

/-- A classified event: one the classified runtime bridge carries, namely
    none of allocation, access, crash, hardware fault and noise, cache
    write-back, forced exit, lock wait, join, lock acquisition, reception,
    domain switch or spawn. -/
def classifiedEv : Ev → Bool
  | .alloc .. => false
  | .access .. => false
  | .crash => false
  | .recv .. => false
  | .join .. => false
  | .switchDomain .. => false
  | .spawn .. => false
  | .lockAcquire .. => false
  | .fault .. => false
  | .lockWait .. => false
  | .noise .. => false
  | .writeBack .. => false
  | .preempt .. => false
  | .free .. => true
  | .send .. => true
  | .grant .. => true
  | .quarantine .. => true
  | .endCtx .. => true
  | .clockRead .. => true
  | .crypto .. => true
  | .wrap .. => true
  | .lockRelease .. => true
  | .ask .. => true
  | .ctEq .. => true
  | .protect .. => true
  | .fence .. => true
  | .revoke .. => true
  | .erase .. => true
  | .mark .. => true
  | .require .. => true
  | .persist .. => true
  | .clause .. => true
  | .share .. => true
  | .tick .. => true
  | .touch .. => true
  | .spec .. => true
  | .glitch .. => true
  | .allocFail .. => true
  | .devWrite .. => false
  | .drainDev .. => false
  | .flushDev .. => false

/-- Every event of a three-event list is one of its three events. -/
theorem three_cases {ev : Ev} {i : Nat} {e : Ev}
    (h : [ev, tickEvN, touchEvN][i]? = some e) :
    e = ev ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ [ev, tickEvN, touchEvN] := List.mem_of_getElem? h
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- No allocation stands in a classified three-event list. -/
theorem three_no_alloc {ev : Ev} (hclass : classifiedEv ev = true)
    {i c b s g o l p du : Nat} {k : CellKind} {ly : Nat → Option (Nat × Nat)}
    (hi : [ev, tickEvN, touchEvN][i]? = some (.alloc c b s g o l k p du ly shp)) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No access stands in a classified three-event list. -/
theorem three_no_access {ev : Ev} (hclass : classifiedEv ev = true)
    {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : [ev, tickEvN, touchEvN][i]? = some (.access hh e a d)) : False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No fault stands in a classified three-event list. -/
theorem three_no_fault {ev : Ev} (hclass : classifiedEv ev = true)
    {i l v : Nat} (hi : [ev, tickEvN, touchEvN][i]? = some (.fault l v)) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No crash stands in a classified three-event list. -/
theorem three_no_crash {ev : Ev} (hclass : classifiedEv ev = true)
    {i : Nat} (hi : [ev, tickEvN, touchEvN][i]? = some .crash) : False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No noise stands in a classified three-event list. -/
theorem three_no_noise {ev : Ev} (hclass : classifiedEv ev = true)
    {i cell w : Nat} (hi : [ev, tickEvN, touchEvN][i]? = some (.noise cell w)) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No write-back stands in a classified three-event list. -/
theorem three_no_writeBack {ev : Ev} (hclass : classifiedEv ev = true)
    {i l : Nat} (hi : [ev, tickEvN, touchEvN][i]? = some (.writeBack l)) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

theorem three_no_drainDev {ev : Ev} (hclass : classifiedEv ev = true)
    {i l : Nat} (hi : [ev, tickEvN, touchEvN][i]? = some (.drainDev l)) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

theorem three_no_devWrite {ev : Ev} (hclass : classifiedEv ev = true)
    {i : Nat} {hh : Handle} {e : Event}
    (hi : [ev, tickEvN, touchEvN][i]? = some (.devWrite hh e)) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in a classified three-event list. -/
theorem three_no_preempt {ev : Ev} (hclass : classifiedEv ev = true)
    {i c c' : Nat} {hs : List Handle}
    (hi : [ev, tickEvN, touchEvN][i]? = some (.preempt c c' hs shp)) : False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in a classified three-event list. -/
theorem three_no_lockWait {ev : Ev} (hclass : classifiedEv ev = true)
    {i c l : Nat} (hi : [ev, tickEvN, touchEvN][i]? = some (.lockWait c l)) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No join stands in a classified three-event list. -/
theorem three_no_join {ev : Ev} (hclass : classifiedEv ev = true)
    {i c c' : Nat} (hi : [ev, tickEvN, touchEvN][i]? = some (.join c c')) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No lock acquisition stands in a classified three-event list. -/
theorem three_no_lockAcquire {ev : Ev} (hclass : classifiedEv ev = true)
    {i c l r : Nat} (hi : [ev, tickEvN, touchEvN][i]? = some (.lockAcquire c l r)) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No reception stands in a classified three-event list. -/
theorem three_no_recv {ev : Ev} (hclass : classifiedEv ev = true)
    {i c : Nat} {m : Message}
    (hi : [ev, tickEvN, touchEvN][i]? = some (.recv c m)) : False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No domain switch stands in a classified three-event list. -/
theorem three_no_switch {ev : Ev} (hclass : classifiedEv ev = true)
    {i c d : Nat} (hi : [ev, tickEvN, touchEvN][i]? = some (.switchDomain c d shp)) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- No spawn stands in a classified three-event list. -/
theorem three_no_spawn {ev : Ev} (hclass : classifiedEv ev = true)
    {i c₀ c d : Nat} (hi : [ev, tickEvN, touchEvN][i]? = some (.spawn c₀ c d)) :
    False := by
  have hc := three_cases hi
  rcases hc with hcase | hcase | hcase
  · rw [← hcase] at hclass
    simp only [classifiedEv, Bool.false_eq_true] at hclass
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase

/-- A classified three-event execution is well-formed, so context `0` is in
    domain `0` at every index. -/
theorem domainAt_three_zero {ev : Ev} (hclass : classifiedEv ev = true) (i : Nat) :
    (Execution.ofList [ev, tickEvN, touchEvN] (fun _ => 0) none).DomainAt 0 i 0 :=
  domainAt_zero_ofList (fun _ _ _ hi => three_no_switch hclass hi)
    (fun _ _ _ _ hi => three_no_spawn hclass hi) i

/-- No context holds any handle at index `0` of a well-formed execution:
    happens-before into `0` is impossible. -/
theorem not_holds_zero {x : Execution} (hx : x.WellFormed) {c : Ctx} {h : Handle} :
    ¬ x.Holds c h 0 := by
  intro hh
  obtain ⟨s, hb, -, -⟩ := hh
  have hlt := hx.hbForward s 0 hb
  exact Nat.not_lt_zero s hlt

/-- No handle is held at index `0` of a classified three-event execution. -/
theorem not_holds_three_zero {ev : Ev} {c : Ctx} {h : Handle} :
    ¬ (Execution.ofList [ev, tickEvN, touchEvN] (fun _ => 0) none).Holds c h 0 :=
  not_holds_zero ofList_wellFormed_any

/-- Nothing is created in a classified three-event execution. -/
theorem not_created_three {ev : Ev} (hclass : classifiedEv ev = true)
    {a base size gen owner label : Nat} {kind : CellKind} {purpose : Nat} :
    ¬ (Execution.ofList [ev, tickEvN, touchEvN] (fun _ => 0) none).Created a base size
      gen owner label kind purpose := by
  intro hc
  obtain ⟨c, dur, ly, shp, he⟩ := hc
  exact three_no_alloc hclass he

/-- A classified three-event execution whose context-`0` thread follows the
    code is an execution of B. -/
theorem execsB_of_three {M : CodeModel} {p : String} {hw : Hw} {ev : Ev}
    (hmca : hw.mca = false) (hdoms : ∀ c, M.initDom p c = 0)
    (hdurable : durableOfText p = none)
    (hout0 : (M.decl p).outside 0 = false)
    (hclass : classifiedEv ev = true) (hevctx : ev.ctx = 0) (hevHw : ev.ofHw = false)
    (hthread : Thread (Execution.ofList [ev, tickEvN, touchEvN] (fun _ => 0) none)
      (M.code p) hw 0 (TCtl.init (M.code p) 0) (idxFrom 0 [ev, tickEvN, touchEvN])) :
    M.execsB p hw (Execution.ofList [ev, tickEvN, touchEvN] (fun _ => 0) none) := by
  have hctxOf : ∀ e ∈ [ev, tickEvN, touchEvN], e.ctx = 0 ∧ e.ofHw = false := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hevctx, hevHw⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hctx0 : ∀ (i : Nat) (e : Ev), [ev, tickEvN, touchEvN][i]? = some e →
      e.ctx = 0 :=
    fun i e hi => (hctxOf e (List.mem_of_getElem? hi)).1
  exact execsB_of_classified_ctx0_out0 hmca hdoms hdurable hout0 hctx0
    (eventsOf_idxFrom_zero (fun e he => (hctxOf e he).1) (fun e he => (hctxOf e he).2))
    hthread
    (runtime_of_classified (fun hi => three_no_alloc hclass hi)
      (fun hi => three_no_access hclass hi) (fun hi => three_no_crash hclass hi)
      (fun hi => three_no_lockWait hclass hi) (fun hi => three_no_join hclass hi)
      (fun hi => three_no_lockAcquire hclass hi))
    (fun i l v hi => three_no_fault hclass hi)
    (fun i hi => three_no_crash hclass hi)
    (fun i cell w hi => three_no_noise hclass hi)
    (fun i l hi => three_no_writeBack hclass hi)
    (fun i l hi => three_no_drainDev hclass hi)
    (fun i hh e hi => three_no_devWrite hclass hi)
    (fun i c c' hs hi => three_no_preempt hclass hi)
    (fun i c m hi => (three_no_recv hclass hi).elim)
    (fun i hh e a d hi _ => (three_no_access hclass hi).elim)
    (fun i c base size gen owner label purpose du shp kind ly hi _ =>
      (three_no_alloc hclass hi).elim)

/-- The share event of the share refuter: the empty handle shared by context
    `0` to itself. -/
def shareEv25 : Ev := .share 0 0 noHandle (1 <<< 64)

/-- The execution of the share of `r25`. -/
def xShare25 : Execution := Execution.ofList [shareEv25, tickEvN, touchEvN] (fun _ => 0) none

/-- NV:230 index `23` (`SharesConfined`): the share of `r25` passes the empty
    handle, which context `0` does not hold. -/
theorem k3m1_nv230_j23 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r25 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 23 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hcode : M.code r25 = elaborateText r25 :=
    code_eq_elaborate hE (devices_printNil r25_textOk r25_ne)
  have hpc : (TCtl.init (M.code r25) 0).pc = 0 := by
    show (M.code r25).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r25_textOk r25_ne 0 (by rfl)
  have hinstr : (M.code r25).instr (TCtl.init (M.code r25) 0).pc =
      some (.share 0 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r25_textOk r25_ne (i := 0)
      (s := .share (.num 0) (.num 0)) (by simp only [r25S, List.getElem?_cons_zero])
    simpa only [r25, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hemits : Emits xShare25 h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code r25) 0).view ins')) 0 0
      ((TCtl.init (M.code r25) 0).atJoin (M.code r25).joinAt) (.share 0 0) shareEv25
      (((TCtl.init (M.code r25) 0).atJoin (M.code r25).joinAt).next) := by
    have h0 := Emits.share (x := xShare25) (hw := h)
      (dur := fun ins' => h.dur ins' 0 ((TCtl.init (M.code r25) 0).view ins')) (c := 0) (i := 0)
      (t := ((TCtl.init (M.code r25) 0).atJoin (M.code r25).joinAt)) 0 0
    convert h0 using 2
    simp only [shareEv25, TCtl.atJoin, TCtl.init, TCtl.ctlLab, Execution.createdLabelAt,
      Execution.cellsAt, joinLabel, Nat.or_zero, List.filter_nil, List.foldl_nil]
  have hclass : classifiedEv shareEv25 = true := rfl
  have hu : xShare25.uarchAt 1 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hthread : Thread xShare25 (M.code r25) h 0 (TCtl.init (M.code r25) 0)
      (idxFrom 0 [shareEv25, tickEvN, touchEvN]) :=
    thread_emit_tick_touch0 rfl hinstr hemits (domainAt_three_zero hclass 0)
      hu (hdur _ _ _) rfl (htouch _ _ _) (tcell 0) (Thread.done _)
  have hout0 : (M.decl r25).outside 0 = false := by
    show (Decl.ofText (printTextOf [] r25S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) r25_textOk r25_ne]
    rfl
  have hdoms : ∀ c, M.initDom r25 c = 0 := by
    intro c
    show domainsOfText r25 c = 0
    rw [show r25 = printTextOf [] r25S from rfl,
      domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r25_textOk r25_ne]
    rfl
  have hdurable : durableOfText r25 = none := by
    rw [show r25 = printTextOf [] r25S from rfl,
      durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) r25_textOk r25_ne]
    rfl
  have hrowsH : M.rowsHold r25 h :=
    rowsHold_printNil hE r25_textOk r25_ne hplat hblind hholds
  have hexecs : M.execsB r25 h xShare25 :=
    execsB_of_three hmcaE hdoms hdurable hout0 hclass rfl rfl hthread
  refine ⟨r25, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r25_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xShare25, hexecs, ?_⟩
  intro hg
  have h23 : SharesConfined xShare25 := hg
  exact not_holds_three_zero (h23 0 0 0 noHandle (1 <<< 64) rfl).1

end Gabbro.Core.Goal.M1.RefAB3
