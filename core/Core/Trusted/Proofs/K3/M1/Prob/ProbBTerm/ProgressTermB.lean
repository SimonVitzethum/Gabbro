module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBTerm.AssemblyTermB
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.ProbTerm
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The progress extension of `p_term` over B and its probabilistic guarantees
  (assignment K3-W8, continuation): a crash-free execution of `p_term` that has not
  ended extends, by the appendage of `TransferTermB` and `AssemblyTermB`, to an
  execution in which context `0` advances (its ask or its end) or receives the touch
  completing an instruction after its ask — it is progress enabled. With at most
  sixty-five ticks, no forced exit and progress enabled, `p_term` does not take
  sixty-six steps without ending on any reached chain, so its termination and full
  probabilistic guarantees over B hold.
-/

/-- The empty execution is an execution of `p_term`. -/
theorem pTerm_execsB_empty {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_term h) :
    M.execsB p_term h (Execution.ofList [] (M.initDom p_term) none) := by
  have hevnone : ∀ i, (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
      none := fun i => rfl
  have hdur : durableOfText p_term = none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdur, _, _⟩ :=
      pTerm_declB
    exact hdur
  have hout : ∀ c, (M.decl p_term).outside c = false := pTerm_declB.1
  have hFault : ∀ i l v, (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
      some (.fault l v) → h.faults = true := by
    intro i l v hi
    rw [hevnone i] at hi
    cases hi
  have hCrash : ∀ i, (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
      some .crash → h.crashes = true := by
    intro i hi
    rw [hevnone i] at hi
    cases hi
  have hNoise : ∀ i cell w, (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
      some (.noise cell w) → h.outsideTouches cell = true := by
    intro i cell w hi
    rw [hevnone i] at hi
    cases hi
  have hWb : ∀ i l, (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
      some (.writeBack l) → h.crashes = true := by
    intro i l hi
    rw [hevnone i] at hi
    cases hi
  have hDrain : ∀ i l, (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
      some (.drainDev l) → h.dmaCoherent = false := by
    intro i l hi
    rw [hevnone i] at hi
    cases hi
  have hDev : ∀ i (hh : Handle) (e : Event),
      (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
        some (.devWrite hh e) → h.dmaCoherent = false := by
    intro i hh e hi
    rw [hevnone i] at hi
    cases hi
  have hRecv : ∀ i c m, (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
      some (.recv c m) → m.label = labelOfText p_term m.qid ∧ m.payload < 2 ^ 64 := by
    intro i c m hi
    rw [hevnone i] at hi
    cases hi
  have hAcc : ∀ i (hh : Handle) (e : Event) (a : Option Nat) (d : Nat),
      (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
        some (.access hh e a d) → (M.decl p_term).outside e.ctx = true →
        e.value < 2 ^ 64 := by
    intro i hh e a d hi _
    rw [hevnone i] at hi
    cases hi
  have hFaultVal : ∀ i l v, (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
      some (.fault l v) → v < 2 ^ 64 := by
    intro i l v hi
    rw [hevnone i] at hi
    cases hi
  have hAlloc : ∀ i c base size gen owner label kind purpose du ly shp,
      (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
        some (.alloc c base size gen owner label kind purpose du ly shp) →
      (M.decl p_term).outside c = true → label = (M.decl p_term).clearance c ∧
        owner = M.initDom p_term c ∧
        (∀ (i : ℕ) (c d : Ctx) (h : Handle) (a : Option ℕ) (shp : ℕ),
          (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
            some (Ev.grant c d h a shp) →
            (M.decl p_term).outside c = true → shp = (M.decl p_term).clearance c) ∧
        ∀ (i : ℕ) (c d : Ctx) (h : Handle) (shp : ℕ),
          (Execution.ofList ([] : List Ev) (M.initDom p_term) none).event i =
            some (Ev.share c d h shp) →
            (M.decl p_term).outside c = true → shp = (M.decl p_term).clearance c := by
    intro i c base size gen owner label kind purpose du ly shp hi _
    rw [hevnone i] at hi
    cases hi
  refine ⟨⟨ofList_wellFormed_any, rfl, termForms_runtime (fun e he => by cases he),
    hFault, hCrash, fun _ => termForms_mca (fun e he => by cases he), hNoise, hWb, hDrain, hDev, ?_,
    rfl⟩, hdur.symm, hRecv, hAcc, hFaultVal, hAlloc⟩
  intro c
  refine ⟨[], ⟨?_, fun p hp => (List.not_mem_nil hp).elim, List.Pairwise.nil⟩,
    fun _ => ⟨Thread.done _, fun _ p hp _ => (List.not_mem_nil hp).elim, ?_, ?_⟩,
    fun _ p hp => (List.not_mem_nil hp).elim⟩
  · intro i e hi _
    rw [hevnone i] at hi
    cases hi
  · intro j c₀ hs hj
    rw [hevnone j] at hj
    cases hj
  · intro j c₀ hs hj
    rw [hevnone j] at hj
    cases hj

/-- A crash-free, not-ended execution of `p_term` is progress enabled over B. -/
theorem pTerm_progressEnabledB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_term h) {x : Execution} (hx : M.execsB p_term h x)
    (hcrashfree : ∀ i, x.event i ≠ some .crash)
    (hnotended : ∀ i, x.event i ≠ some (.endCtx 0)) :
    ProgressEnabledB (M.execsB p_term h) (M.decl p_term).outside x 0 := by
  obtain ⟨evs0, hEvOf0, -, hth0⟩ := pTerm_thread0 hE hrows hx
  obtain ⟨tu, tail, hrel, hth, hforms, hprog, haskImpl, hnoc⟩ :=
    thread_transfer_append_term hE hrows hx hcrashfree hnotended hth0
      (termInv_init (pTerm_entry hE 0)).1 (fun p hp => (hEvOf0.2.1 p hp).1)
      (Or.inr ⟨pTerm_entry hE 0, rfl⟩)
  have htu : tu = TCtl.init (M.code p_term) 0 := ctrlRel_init hrel
  rw [htu] at hth
  obtain ⟨hzE, hExt, hNoBad, -⟩ := execsB_append_term hE hrows hx hforms hnoc hEvOf0 hth
  have hlen : (evList x).length = x.size := length_evList hx.1.1
  have hevAt : ∀ {k : Nat} {e : Ev}, tail[k]? = some e →
      (Execution.ofList (evList x ++ tail) (M.initDom p_term) none).event (x.size + k) =
        some e := by
    intro k e hk
    show (evList x ++ tail)[x.size + k]? = some e
    rw [← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hk
  have hAdvAsk : ∀ {z : Execution} {j : Nat}, z.event j = some (.ask 0 0) →
      z.AdvancesIn (M.decl p_term).outside 0 j := by
    intro z j hj
    refine ⟨.ask 0 0, hj, rfl, rfl, fun d hh hcase => ?_⟩
    rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> simp only [reduceCtorEq] at hg
  have hAdvEnd : ∀ {z : Execution} {j : Nat}, z.event j = some (.endCtx 0) →
      z.AdvancesIn (M.decl p_term).outside 0 j := by
    intro z j hj
    refine ⟨.endCtx 0, hj, rfl, rfl, fun d hh hcase => ?_⟩
    rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> simp only [reduceCtorEq] at hg
  refine ⟨Execution.ofList (evList x ++ tail) (M.initDom p_term) none, hzE, hExt, hNoBad, ?_⟩
  rcases hprog with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, cell, w, hk⟩
  · exact Or.inl ⟨x.size + k, Nat.le_add_right _ _, hAdvAsk (hevAt hk)⟩
  · exact Or.inl ⟨x.size + k, Nat.le_add_right _ _, hAdvEnd (hevAt hk)⟩
  · obtain ⟨j, hj⟩ := haskImpl ⟨k, cell, w, hk⟩
    have hjlt : j < x.size :=
      (hx.1.1.domain j).mp (by rw [hj]; exact Option.isSome_some)
    exact Or.inr ⟨x.size + k, cell, w, j, Nat.le_add_right _ _, hevAt hk, hjlt, hAdvAsk hj⟩

/-- The termination conjunct of `ProbGuaranteesB` at `p_term`: sixty-six steps without
    ending are never taken on a reached chain. -/
theorem k3m1_pTerm_terminatesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_term h) {A : AdversaryB}
    (hvalid : A.ValidF true (M.execsB p_term h) (M.decl p_term) (M.initDom p_term)) :
    ∀ c, (M.decl p_term).terminates c = true → ∀ ε : ℚ, 0 < ε → ∃ n, ∀ k,
      probB (M.decl p_term) (M.initDom p_term) A
        (fun hh => StepsWithoutEndB (M.execsB p_term h) (M.decl p_term).outside
          (M.initDom p_term) c n (beforeHwB hh)) k ≤ ε := by
  intro c hc ε hε
  have hc0 : c = 0 := by
    have hterm : (M.decl p_term).terminates c = (Decl.ofText p_term).terminates c := rfl
    rw [hterm, pTerm_declB.2.2.2.2.2.2.2.2.1 c] at hc
    simp only [beq_iff_eq] at hc
    exact hc.symm
  subst hc0
  refine ⟨66, fun k => ?_⟩
  have hP : ∀ hh, ReachedBF true (M.decl p_term) (M.initDom p_term) A hh →
      ¬ StepsWithoutEndB (M.execsB p_term h) (M.decl p_term).outside (M.initDom p_term) 0 66
        (beforeHwB hh) := by
    intro hh hr hW
    by_cases hne : beforeHwB hh = []
    · have hx0 : M.execsB p_term h (lastExec (M.initDom p_term) (beforeHwB hh)) := by
        rw [hne]
        exact pTerm_execsB_empty hE hrows
      have hevnone : ∀ i, (lastExec (M.initDom p_term) (beforeHwB hh)).event i = none := by
        rw [hne]
        intro i
        rfl
      have hacts : (lastExec (M.initDom p_term) (beforeHwB hh)).actsOf 0 = 0 := by
        rw [hne]
        simp only [lastExec, Execution.actsOf, List.getLast?_nil, Option.getD_none,
          ofList_size, List.length_nil, List.range_zero, List.filter_nil]
      have hcrashfree0 : ∀ i, (lastExec (M.initDom p_term) (beforeHwB hh)).event i ≠
          some .crash := by
        intro i hi
        rw [hevnone i] at hi
        cases hi
      have hnotended0 : ∀ i, (lastExec (M.initDom p_term) (beforeHwB hh)).event i ≠
          some (.endCtx 0) := by
        intro i hi
        rw [hevnone i] at hi
        cases hi
      rcases hW.1 with h66 | ⟨i, c₀, hs, hi⟩ | hnoProg
      · rw [hacts] at h66
        omega
      · rw [hevnone i] at hi
        cases hi
      · exact hnoProg (pTerm_progressEnabledB hE hrows hx0 hcrashfree0 hnotended0)
    · have h1 : lastExec (M.initDom p_term) (beforeHwB hh) ∈ beforeHwB hh :=
        lastExec_mem hne
      have hmem : lastExec (M.initDom p_term) (beforeHwB hh) ∈ hh :=
        List.takeWhile_subset _ h1
      have hexec : M.execsB p_term h (lastExec (M.initDom p_term) (beforeHwB hh)) :=
        reached_mem_execs hvalid hr hmem
      have hcrashfree : ∀ i, (lastExec (M.initDom p_term) (beforeHwB hh)).event i ≠
          some .crash :=
        mem_beforeHwB_crashfree h1
      have hacts65 : (lastExec (M.initDom p_term) (beforeHwB hh)).actsOf 0 ≤ 65 :=
        (pTerm_b_class hE hrows hexec).2 hcrashfree
      rcases hW.1 with h66 | ⟨i, c₀, hs, hi⟩ | hnoProg
      · omega
      · exact term_not_preempt ((pTerm_b_class hE hrows hexec).1 i _ hi) rfl
      · exact hnoProg (pTerm_progressEnabledB hE hrows hexec hcrashfree hW.2)
  exact le_trans (probB_eq_zero_of_reached hP k).le hε.le

/-- The probabilistic guarantees over B of `p_term`. -/
theorem k3m1_pTerm_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_term h) (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_term h) (M.decl p_term) h.outsideTouches h.wall h.isolated h.freshRandom ℓ
      (M.initDom p_term) := by
  refine ⟨k3m1_pTerm_probWeightsB, ?_⟩
  intro A hvalid _
  have h17 : h.freshRandom = true := hrows.1 17 (by
    rw [pTerm_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  rw [h17]
  rw [h17] at hvalid
  simp only [Gabbro.Core.Goal.M1.ProbFresh.probBF_true, Gabbro.Core.Goal.M1.ProbFresh.expBF_true]
  refine ⟨?_, k3m1_pTerm_terminatesB hE hrows hvalid, ?_, ?_, ?_⟩
  · intro c n p r hmem
    rw [k3m1_pTerm_probVacuousB.1] at hmem
    cases hmem
  · intro c b hb k
    exact k3m1_pTerm_expectedB hE hrows hvalid hb k
  · intro q p r A' hpriv
    have h1 := (k3m1_pTerm_probVacuousB (M := M)).2.1 q
    rw [h1] at hpriv
    cases hpriv
  · intro q p r b hguess
    have h1 := (k3m1_pTerm_probVacuousB (M := M)).2.2 q
    rw [h1] at hguess
    cases hguess


/-- The determinism leg over B at `p_term`: the premise is contradictory, since
    the text does not declare determinism. -/
theorem k3m1_pTerm_deterministicB {M : CodeModel} (_hE : M.elaborate = elaborateText)
    {h : Hw} (_hrows : M.rowsHold p_term h)
    (hdet : (M.decl p_term).deterministic = true) (_hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsB p_term h) (M.decl p_term).outside := by
  have hdet' : (M.decl p_term).deterministic = (Decl.ofText p_term).deterministic := rfl
  rw [hdet', pTerm_declB.2.2.2.2.1] at hdet
  cases hdet

/-- The determinism leg over B at `p_ends`: the premise is contradictory, since
    the text does not declare determinism. -/
theorem k3m1_pEnds_deterministicB {M : CodeModel} (_hE : M.elaborate = elaborateText)
    {h : Hw} (_hrows : M.rowsHold p_ends h)
    (hdet : (M.decl p_ends).deterministic = true) (_hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsB p_ends h) (M.decl p_ends).outside := by
  have hdet' : (M.decl p_ends).deterministic = (Decl.ofText p_ends).deterministic := rfl
  rw [hdet', pEnds_declB.2.2.2.2.1] at hdet
  cases hdet

end Gabbro.Core.Goal.M1.ProbB
