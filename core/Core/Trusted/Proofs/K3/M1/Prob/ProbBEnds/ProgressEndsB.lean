module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.AssemblyEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The progress extension of `p_ends` over B (assignment K3-W8, continuation r4):
  a crash-free execution of `p_ends` that has not ended extends, by the appendage
  of `TransferEndsB` and `AssemblyEndsB`, to an execution in which context `0`
  advances (its ask, its send or its end) or receives the touch completing an
  instruction after its ask — it is progress enabled.
-/

/-- The empty execution is an execution of `p_ends`. -/
theorem pEnds_execsB_empty {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) :
    M.execsB p_ends h (Execution.ofList [] (M.initDom p_ends) none) := by
  have hevnone : ∀ i, (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
      none := fun i => rfl
  have hdur : durableOfText p_ends = none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdur, _, _⟩ :=
      pEnds_declB
    exact hdur
  have hout : ∀ c, (M.decl p_ends).outside c = false := pEnds_declB.1
  have hFault : ∀ i l v, (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
      some (.fault l v) → h.faults = true := by
    intro i l v hi
    rw [hevnone i] at hi
    cases hi
  have hCrash : ∀ i, (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
      some .crash → h.crashes = true := by
    intro i hi
    rw [hevnone i] at hi
    cases hi
  have hNoise : ∀ i cell w, (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
      some (.noise cell w) → h.outsideTouches cell = true := by
    intro i cell w hi
    rw [hevnone i] at hi
    cases hi
  have hWb : ∀ i l, (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
      some (.writeBack l) → h.crashes = true := by
    intro i l hi
    rw [hevnone i] at hi
    cases hi
  have hDrain : ∀ i l, (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
      some (.drainDev l) → h.dmaCoherent = false := by
    intro i l hi
    rw [hevnone i] at hi
    cases hi
  have hDev : ∀ i (hh : Handle) (e : Event),
      (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
        some (.devWrite hh e) → h.dmaCoherent = false := by
    intro i hh e hi
    rw [hevnone i] at hi
    cases hi
  have hRecv : ∀ i c m, (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
      some (.recv c m) → m.label = labelOfText p_ends m.qid ∧ m.payload < 2 ^ 64 := by
    intro i c m hi
    rw [hevnone i] at hi
    cases hi
  have hAcc : ∀ i (hh : Handle) (e : Event) (a : Option Nat) (d : Nat),
      (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
        some (.access hh e a d) → (M.decl p_ends).outside e.ctx = true →
        e.value < 2 ^ 64 := by
    intro i hh e a d hi _
    rw [hevnone i] at hi
    cases hi
  have hFaultVal : ∀ i l v, (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
      some (.fault l v) → v < 2 ^ 64 := by
    intro i l v hi
    rw [hevnone i] at hi
    cases hi
  have hAlloc : ∀ i c base size gen owner label kind purpose du ly shp,
      (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
        some (.alloc c base size gen owner label kind purpose du ly shp) →
      (M.decl p_ends).outside c = true → label = (M.decl p_ends).clearance c ∧
        owner = M.initDom p_ends c ∧
        (∀ (i : ℕ) (c d : Ctx) (h : Handle) (a : Option ℕ) (shp : ℕ),
          (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
            some (Ev.grant c d h a shp) →
            (M.decl p_ends).outside c = true → shp = (M.decl p_ends).clearance c) ∧
        ∀ (i : ℕ) (c d : Ctx) (h : Handle) (shp : ℕ),
          (Execution.ofList ([] : List Ev) (M.initDom p_ends) none).event i =
            some (Ev.share c d h shp) →
            (M.decl p_ends).outside c = true → shp = (M.decl p_ends).clearance c := by
    intro i c base size gen owner label kind purpose du ly shp hi _
    rw [hevnone i] at hi
    cases hi
  refine ⟨⟨ofList_wellFormed_any, rfl, endsForms_runtime (fun e he => by cases he),
    hFault, hCrash, fun _ => endsForms_mca (fun e he => by cases he), hNoise, hWb, hDrain,
    hDev, ?_,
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

/-- A crash-free, not-ended execution of `p_ends` is progress enabled over B. -/
theorem pEnds_progressEnabledB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) {x : Execution} (hx : M.execsB p_ends h x)
    (hcrashfree : ∀ i, x.event i ≠ some .crash)
    (hnotended : ∀ i, x.event i ≠ some (.endCtx 0)) :
    ProgressEnabledB (M.execsB p_ends h) (M.decl p_ends).outside x 0 := by
  obtain ⟨evs0, hEvOf0, -, hth0⟩ := pEnds_thread0 hE hrows hx
  have hInstrCases : ∀ pc i, (M.code p_ends).instr pc = some i →
      (pc = pEndsD.length ∧ i = .ask 0) ∨ (pc = pEndsD.length + 1 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 2 ∧ i = .msgPayload 2 1) ∨ (pc = pEndsD.length + 3 ∧ i = .branch 2 (pEndsD.length + 5)) ∨
      (pc = pEndsD.length + 4 ∧ i = .stop) ∨ (pc = pEndsD.length + 5 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 6 ∧ i = .send 0 0 0 0 false none)
      ∨ (pc = pEndsD.length + 7 ∧ i = .jump (pEndsD.length + 5)) :=
    fun pc i hi => pEnds_instr_cases hE hi
  obtain ⟨tu, tail, hrel, hth, hforms, hprog, haskImpl, hnoc⟩ :=
    thread_transfer_append_ends hE hrows hx hcrashfree hnotended hth0
      (endsInvX_init (pEnds_entry hE 0) x).1 (fun p hp => (hEvOf0.2.1 p hp).1)
      (Or.inr ⟨pEnds_entry hE 0, rfl⟩)
  have htu : tu = TCtl.init (M.code p_ends) 0 := ctrlRel_init hrel
  rw [htu] at hth
  obtain ⟨hzE, hExt, hNoBad, -⟩ := execsB_append_ends hE hrows hx hforms hnoc hEvOf0 hth
  have hlen : (evList x).length = x.size := length_evList hx.1.1
  have hevAt : ∀ {k : Nat} {e : Ev}, tail[k]? = some e →
      (Execution.ofList (evList x ++ tail) (M.initDom p_ends) none).event (x.size + k) =
        some e := by
    intro k e hk
    show (evList x ++ tail)[x.size + k]? = some e
    rw [← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hk
  have hAdvAsk : ∀ {z : Execution} {j : Nat}, z.event j = some (.ask 0 0) →
      z.AdvancesIn (M.decl p_ends).outside 0 j := by
    intro z j hj
    refine ⟨.ask 0 0, hj, rfl, rfl, fun d hh hcase => ?_⟩
    rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> simp only [reduceCtorEq] at hg
  have hAdvEnd : ∀ {z : Execution} {j : Nat}, z.event j = some (.endCtx 0) →
      z.AdvancesIn (M.decl p_ends).outside 0 j := by
    intro z j hj
    refine ⟨.endCtx 0, hj, rfl, rfl, fun d hh hcase => ?_⟩
    rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> simp only [reduceCtorEq] at hg
  have hAdvSend : ∀ {z : Execution} {j : Nat} {m : Message},
      z.event j = some (.send 0 m 0 false none) →
      z.AdvancesIn (M.decl p_ends).outside 0 j := by
    intro z j m hj
    refine ⟨.send 0 m 0 false none, hj, rfl, rfl, fun d hh hcase => ?_⟩
    rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> simp only [reduceCtorEq] at hg
  refine ⟨Execution.ofList (evList x ++ tail) (M.initDom p_ends) none, hzE, hExt, hNoBad, ?_⟩
  rcases hprog with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, cell, w, hk⟩ | ⟨k, m, hk⟩
  · exact Or.inl ⟨x.size + k, Nat.le_add_right _ _, hAdvAsk (hevAt hk)⟩
  · exact Or.inl ⟨x.size + k, Nat.le_add_right _ _, hAdvEnd (hevAt hk)⟩
  · obtain ⟨j, hj⟩ := haskImpl ⟨k, cell, w, hk⟩
    have hjlt : j < x.size :=
      (hx.1.1.domain j).mp (by rw [hj]; exact Option.isSome_some)
    exact Or.inr ⟨x.size + k, cell, w, j, Nat.le_add_right _ _, hevAt hk, hjlt, hAdvAsk hj⟩
  · exact Or.inl ⟨x.size + k, Nat.le_add_right _ _, hAdvSend (hevAt hk)⟩

end Gabbro.Core.Goal.M1.ProbB
