module

public import Core.Trusted.Proofs.K3.M1.Session.BridgeB
public import Core.Trusted.Proofs.K3.M1.Session.Pair

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The waiting group over machine B for the session pair (assignment K3-W5,
  NV:171, B conjunct): both programs ask once, in the executions the A-to-B
  bridge (`k3m1_sessFam_execsAB`) reads off their ask runs; at the end of each
  ask execution context `0` stands at the loop head `take`, having received
  nothing, fed by the wire out of the other program, so the two contexts wait
  on each other over B as over A. No event is a crash and no send is delivered
  (the executions contain no send), so the empty delivery is a system execution.
-/

/-- The execution of B read off the ask run of a session text. -/
def sessAskExec (M : CodeModel) (txt : String) (d cell w : Nat) : Execution :=
  Execution.ofList [.ask 0 0, .tick 0 d false, .touch 0 cell w] (M.initDom txt)
    (durableOfText txt)

/-- The events of context `0` in the ask execution of B, with their indices. -/
def sessAskEvs (d cell w : Nat) : List (Nat × Ev) :=
  [(0, .ask 0 0), (1, .tick 0 d false), (2, .touch 0 cell w)]

/-- The control of context `0` after its ask in B: the entry control advanced. -/
def sessAfterAsk (code : Code) : TCtl :=
  ((TCtl.init code 0).atJoin code.joinAt).next

/-- The domain of context `0` in the ask execution is its starting domain `0`. -/
theorem sessAskExec_domainAt {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {d cell w : Nat} (i : Nat) :
    (sessAskExec M txt d cell w).DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, ?_⟩
  · intro s d' _ hev
    have hsw : ([.ask 0 0, .tick 0 d false, .touch 0 cell w] : List Ev)[s]? =
        some (.switchDomain 0 d') := hev
    by_cases hs0 : s = 0
    · subst hs0
      simp only [List.getElem?_cons_zero] at hsw
      cases hsw
    · by_cases hs1 : s = 1
      · subst hs1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hsw
        cases hsw
      · by_cases hs2 : s = 2
        · subst hs2
          simp only [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
            at hsw
          cases hsw
        · have hnone : ([.ask 0 0, .tick 0 d false, .touch 0 cell w] : List Ev)[s]? = none :=
            List.getElem?_eq_none_iff.mpr (by
              simp only [List.length_cons, List.length_nil]; omega)
          rw [hnone] at hsw
          cases hsw
  · refine Or.inr ⟨?_, ?_⟩
    · intro s c0 d' hev
      have hsw : ([.ask 0 0, .tick 0 d false, .touch 0 cell w] : List Ev)[s]? =
          some (.spawn c0 0 d') := hev
      by_cases hs0 : s = 0
      · subst hs0
        simp only [List.getElem?_cons_zero] at hsw
        cases hsw
      · by_cases hs1 : s = 1
        · subst hs1
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hsw
          cases hsw
        · by_cases hs2 : s = 2
          · subst hs2
            simp only [List.getElem?_cons_succ, List.getElem?_cons_succ,
              List.getElem?_cons_zero] at hsw
            cases hsw
          · have hnone : ([.ask 0 0, .tick 0 d false, .touch 0 cell w] : List Ev)[s]? =
                none :=
              List.getElem?_eq_none_iff.mpr (by
                simp only [List.length_cons, List.length_nil]; omega)
            rw [hnone] at hsw
            cases hsw
    · show M.initDom txt 0 = 0
      exact F.domainsF 0

/-- The events of context `0` in the ask execution, in happens-before order. -/
theorem sessAskExec_eventsOf {M : CodeModel} {txt : String} {d cell w : Nat} :
    (sessAskExec M txt d cell w).EventsOf 0 (sessAskEvs d cell w) := by
  have hev0 : (sessAskExec M txt d cell w).event 0 = some (.ask 0 0) := rfl
  have hev1 : (sessAskExec M txt d cell w).event 1 = some (.tick 0 d false) := rfl
  have hev2 : (sessAskExec M txt d cell w).event 2 = some (.touch 0 cell w) := rfl
  have hpo : ∀ i j : Nat, i < j → j ≤ 2 → (sessAskExec M txt d cell w).po i j := by
    intro i j hij hj
    refine ⟨hij, ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · exact ⟨_, _, hev0, hev1, rfl, rfl, rfl⟩
    · exact ⟨_, _, hev0, hev2, rfl, rfl, rfl⟩
    · omega
    · exact ⟨_, _, hev1, hev2, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi _
    by_cases hi0 : i = 0
    · subst hi0
      rw [hev0] at hi
      cases hi
      exact List.mem_cons_self _ _
    · by_cases hi1 : i = 1
      · subst hi1
        rw [hev1] at hi
        cases hi
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
      · by_cases hi2 : i = 2
        · subst hi2
          rw [hev2] at hi
          cases hi
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        · have hnone : (sessAskExec M txt d cell w).event i = none := by
            show ([.ask 0 0, .tick 0 d false, .touch 0 cell w] : List Ev)[i]? = none
            exact List.getElem?_eq_none_iff.mpr (by
              simp only [List.length_cons, List.length_nil]; omega)
          rw [hnone] at hi
          cases hi
  · intro p hp
    simp only [sessAskEvs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨hev0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hev1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hev2, Or.inl ⟨rfl, rfl⟩⟩
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro q hq
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Hb.po (hpo 0 1 (by omega) (by omega))
      · exact Hb.po (hpo 0 2 (by omega) (by omega))
    · intro q hq
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact Hb.po (hpo 1 2 (by omega) (by omega))

/-- The thread of context `0` in the ask execution of B: the ask, its tick and its
    touch, from the entry control. -/
theorem sessAskExec_thread {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} {d cell w : Nat}
    (hd : d = h.dur (.ask 0) 0 ((TCtl.init (M.code txt) 0).view (.ask 0)))
    (hcell : cell = h.timingCell 0)
    (hw' : w = h.touch 0 (.ask 0)
      ((TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0))) :
    Thread (sessAskExec M txt d cell w) (M.code txt) h 0 (TCtl.init (M.code txt) 0)
      (sessAskEvs d cell w) := by
  have ht0 : (TCtl.init (M.code txt) 0).pc = 1 := F.entryEq 0
  have hreg0 : ((TCtl.init (M.code txt) 0).atJoin (M.code txt).joinAt).reg 0 = 0 := rfl
  have huarch1 : (sessAskExec M txt d cell w).uarchAt 1 (h.timingCell 0) = 0 := by
    simp only [sessAskExec, Execution.uarchAt, Execution.ofList]
    rfl
  have huarch2 : (sessAskExec M txt d cell w).uarchAt 2 (h.timingCell 0) = 0 := by
    simp only [sessAskExec, Execution.uarchAt, Execution.ofList]
    rfl
  have hdone : Thread (sessAskExec M txt d cell w) (M.code txt) h 0
      { sessAfterAsk (M.code txt) with owed := none } [] :=
    Thread.done _
  have htouch : Thread (sessAskExec M txt d cell w) (M.code txt) h 0
      { sessAfterAsk (M.code txt) with owed := some
          ⟨.ask 0, (TCtl.init (M.code txt) 0).view (.ask 0),
            (TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0),
            h.timingCell 0, 0, true⟩ }
      [(2, .touch 0 cell w)] := by
    rw [show (2, Ev.touch 0 cell w) = (2, Ev.touch 0 (h.timingCell 0)
        (h.touch ((sessAskExec M txt d cell w).uarchAt 2 (h.timingCell 0)) (.ask 0)
          ((TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0))) from by
      rw [huarch2, hcell, hw']]
    exact Thread.touch rfl rfl hdone
  have htick : Thread (sessAskExec M txt d cell w) (M.code txt) h 0
      { sessAfterAsk (M.code txt) with owed := some
          ⟨.ask 0, (TCtl.init (M.code txt) 0).view (.ask 0),
            (TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0),
            h.timingCell 0, 0, false⟩ }
      [(1, .tick 0 d false), (2, .touch 0 cell w)] := by
    rw [show (1, Ev.tick 0 d false) = (1, Ev.tick 0
        (h.dur (.ask 0) 0 ((TCtl.init (M.code txt) 0).view (.ask 0))) false) from by
      rw [hd]]
    exact Thread.tick rfl rfl huarch1 htouch
  have hemit : Emits (sessAskExec M txt d cell w) h
      (fun ins' => h.dur ins' 0 ((TCtl.init (M.code txt) 0).view ins')) 0 0
      ((TCtl.init (M.code txt) 0).atJoin (M.code txt).joinAt) (.ask 0) (.ask 0 0)
      (sessAfterAsk (M.code txt)) := by
    have h1 : Emits (sessAskExec M txt d cell w) h
        (fun ins' => h.dur ins' 0 ((TCtl.init (M.code txt) 0).view ins')) 0 0
        ((TCtl.init (M.code txt) 0).atJoin (M.code txt).joinAt) (.ask 0)
        (.ask 0 (((TCtl.init (M.code txt) 0).atJoin (M.code txt).joinAt).reg 0))
        (((TCtl.init (M.code txt) 0).atJoin (M.code txt).joinAt).next) :=
      Emits.ask 0
    rw [hreg0] at h1
    exact h1
  have hinstr : (M.code txt).instr (TCtl.init (M.code txt) 0).pc = some (.ask 0) := by
    rw [ht0]
    exact F.instrAsk
  exact Thread.emit 0 0 rfl hinstr hemit (sessAskExec_domainAt F 0) htick

/-- Context `0` waits at the end of the ask execution of B on the other program. -/
theorem sessWaitsOnB_ask {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} {d cell w : Nat}
    (hd : d = h.dur (.ask 0) 0 ((TCtl.init (M.code txt) 0).view (.ask 0)))
    (hcell : cell = h.timingCell 0)
    (hw' : w = h.touch 0 (.ask 0)
      ((TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0)))
    {k k' : Nat} (hk : (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0)) :
    WaitsOnB sessWiring (M.code txt) h k k' (sessAskExec M txt d cell w) 0 := by
  have hpc : (sessAfterAsk (M.code txt)).pc = 2 := by
    show ((TCtl.init (M.code txt) 0).atJoin (M.code txt).joinAt).pc + 1 = 2
    have h1 : ((TCtl.init (M.code txt) 0).atJoin (M.code txt).joinAt).pc =
        (TCtl.init (M.code txt) 0).pc := rfl
    rw [h1, F.entryEq 0]
  have hreg : (sessAfterAsk (M.code txt)).reg 0 = 0 := rfl
  have hmsg : ∀ r, (sessAfterAsk (M.code txt)).msg r = none := fun r => rfl
  refine ⟨sessAskEvs d cell w, { sessAfterAsk (M.code txt) with owed := none }, 1, 0,
    Or.inl rfl, ?_, sessAskExec_eventsOf, ?_, rfl, ?_, ?_, ?_⟩
  · intro i hi
    have hnone : (sessAskExec M txt d cell w).event i ≠ some (.endCtx 0) ∧
        ∀ c₀ hs, (sessAskExec M txt d cell w).event i ≠ some (.preempt c₀ 0 hs) := by
      by_cases hi0 : i = 0
      · subst hi0
        exact ⟨fun hh => by cases hh, fun c₀ hs hh => by cases hh⟩
      · by_cases hi1 : i = 1
        · subst hi1
          exact ⟨fun hh => by cases hh, fun c₀ hs hh => by cases hh⟩
        · by_cases hi2 : i = 2
          · subst hi2
            exact ⟨fun hh => by cases hh, fun c₀ hs hh => by cases hh⟩
          · have hnev : (sessAskExec M txt d cell w).event i = none := by
              show ([.ask 0 0, .tick 0 d false, .touch 0 cell w] : List Ev)[i]? = none
              exact List.getElem?_eq_none_iff.mpr (by
                simp only [List.length_cons, List.length_nil]; omega)
            exact ⟨fun hh => by rw [hnev] at hh; cases hh,
              fun c₀ hs hh => by rw [hnev] at hh; cases hh⟩
    rcases hi with hh | ⟨c₀, hs, hh⟩
    · exact (hnone.1 hh).elim
    · exact (hnone.2 c₀ hs hh).elim
  · exact Visits.here (sessAskExec_thread F hd hcell hw')
  · rw [hpc]
    exact F.instrTake
  · rw [hreg]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨0, 1, 0, 0⟩, by
        show (⟨0, 1, 0, 0⟩ : Wire) ∈ Wiring.out sessWiring 1
        have ho : Wiring.out sessWiring 1 = [⟨0, 0, 0, 0⟩] := rfl
        rw [ho]
        exact List.mem_singleton_self _, rfl, rfl, rfl⟩
    · exact ⟨⟨0, 0, 0, 0⟩, by
        show (⟨0, 0, 0, 0⟩ : Wire) ∈ Wiring.out sessWiring 0
        have ho : Wiring.out sessWiring 0 = [⟨0, 1, 0, 0⟩] := rfl
        rw [ho]
        exact List.mem_singleton_self _, rfl, rfl, rfl⟩
  · intro j msg hj _
    by_cases hj0 : j = 0
    · subst hj0
      cases hj
    · by_cases hj1 : j = 1
      · subst hj1
        cases hj
      · by_cases hj2 : j = 2
        · subst hj2
          cases hj
        · have hnev : (sessAskExec M txt d cell w).event j = none := by
            show ([.ask 0 0, .tick 0 d false, .touch 0 cell w] : List Ev)[j]? = none
            exact List.getElem?_eq_none_iff.mpr (by
              simp only [List.length_cons, List.length_nil]; omega)
          rw [hnev] at hj
          cases hj

/-- The ask execution of B for a session text: the bridge execution of its ask run,
    with the ask step's timing data. -/
theorem sessAskExec_execsB {M : CodeModel} {txt : String} (F : SessFacts M txt)
    (hff : ∀ h, M.rowsHold txt h → h.faults = false ∧ h.cpuFaults = false)
    {h : Hw} (hrows : M.rowsHold txt h) {d cell w : Nat} {v : CSys}
    (hstep : CStep (M.code txt) (M.decl txt) h (M.init txt)
      (some (.act 0 (some (.ask 0 0)) true d cell w false)) v) :
    M.execsB txt h (sessAskExec M txt d cell w) := by
  have hexecA : M.execsA txt h (sessAskExec M txt d cell w) := by
    refine ⟨[some (.act 0 (some (.ask 0 0)) true d cell w false)], v,
      ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
    show sessAskExec M txt d cell w = Execution.ofList
      (AB.readRun (M.start txt) [] (emitted CEv.emit
        [some (.act 0 (some (.ask 0 0)) true d cell w false])) (M.initDom txt)
        (durableOfText txt))
    simp only [sessAskExec, emitted, CEv.emit, AB.readRun, AB.readStep]
    rfl
  exact k3m1_sessFam_execsAB F hff h hrows _ hexecA

/-- The ask step of a session text from its start, with its timing data named over
    machine B's entry control. -/
theorem sessAskStepData {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∃ d cell w v, CStep (M.code txt) (M.decl txt) h (M.init txt)
        (some (.act 0 (some (.ask 0 0)) true d cell w false)) v ∧ SessInv v ∧
      d = h.dur (.ask 0) 0 ((TCtl.init (M.code txt) 0).view (.ask 0)) ∧
      cell = h.timingCell 0 ∧
      w = h.touch 0 (.ask 0)
        ((TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0)) := by
  have hu := sessInv_init F
  have hinstr : (M.code txt).instr ((M.init txt).ctl 0).pc = some (.ask 0) := by
    have hpc : ((M.init txt).ctl 0).pc = 1 := F.entryEq 0
    rw [hpc]
    exact F.instrAsk
  have hreg0 : (((M.init txt).ctl 0).atJoin (M.code txt)).reg 0 = 0 :=
    (sessAtJoinFacts hu).1
  have hexec := @Exec.ask h (M.start txt) 0 (((M.init txt).ctl 0).atJoin (M.code txt))
    (h.dur (.ask 0) ((M.init txt).uarch (h.timingCell ((M.start txt).dom 0)))
      (ctlView ((M.init txt).ctl 0) (.ask 0))) (M.init txt).wallTimeline 0
  rw [hreg0] at hexec
  obtain ⟨v, hstep, -, -⟩ := act_step_of_exec_sess F hf hc hu hinstr hexec
  refine ⟨h.dur (.ask 0) ((M.init txt).uarch (h.timingCell ((M.start txt).dom 0)))
      (ctlView ((M.init txt).ctl 0) (.ask 0)),
    h.timingCell ((M.start txt).dom 0),
    h.touch ((M.init txt).uarch (h.timingCell ((M.start txt).dom 0))) (.ask 0)
      (touchOf ((M.init txt).ctl 0) (((M.init txt).ctl 0).atJoin (M.code txt)).next (.ask 0)),
    v, hstep, ?_, ?_, ?_, ?_⟩
  · exact (cstep_sess_class F hf hc hu hstep).1
  · rfl
  · show h.timingCell ((M.start txt).dom 0) = h.timingCell 0
    have h1 : (M.start txt).dom 0 = 0 := F.domainsF 0
    rw [h1]
  · rfl

/-- Satisfiable over B (NV:171, second conjunct): a waiting group on the session
    pair — both ask, then both wait at `take` on each other, no crash. -/
theorem sessWaitsGroupWitnessB {M : CodeModel} (hE : M.elaborate = elaborateText)
    (ha : M.accepts p_sessA = true) (hb : M.accepts p_sessB = true) :
    M.WaitsGroupWitnessB := by
  obtain ⟨h, hrA, hrB, -, -, -, -, -, -, -, -, -, -, -⟩ := sess_rowsHold_exists hE
  have FA := sessFacts_p_sessA hE
  have FB := sessFacts_p_sessB hE
  obtain ⟨dA, cA, wA, vA, hstepA, hinvA, hdA, hcellA, hwA⟩ :=
    sessAskStepData FA (pSessA_rowsHold_faultfree hE hrA).1
      (pSessA_rowsHold_faultfree hE hrA).2
  obtain ⟨dB, cB, wB, vB, hstepB, hinvB, hdB, hcellB, hwB⟩ :=
    sessAskStepData FB (pSessB_rowsHold_faultfree hE hrB).1
      (pSessB_rowsHold_faultfree hE hrB).2
  have hexecA : M.execsB p_sessA h (sessAskExec M p_sessA dA cA wA) :=
    sessAskExec_execsB FA (fun h hr => pSessA_rowsHold_faultfree hE hr) hrA hstepA
  have hexecB : M.execsB p_sessB h (sessAskExec M p_sessB dB cB wB) :=
    sessAskExec_execsB FB (fun h hr => pSessB_rowsHold_faultfree hE hr) hrB hstepB
  have hwaitA : WaitsOnB sessWiring (M.code p_sessA) h 0 1 (sessAskExec M p_sessA dA cA wA) 0 :=
    sessWaitsOnB_ask FA hdA hcellA hwA (Or.inl ⟨rfl, rfl⟩)
  have hwaitB : WaitsOnB sessWiring (M.code p_sessB) h 1 0 (sessAskExec M p_sessB dB cB wB) 0 :=
    sessWaitsOnB_ask FB hdB hcellB hwB (Or.inr ⟨rfl, rfl⟩)
  refine ⟨sessPair, fun _ => h, sessWiring,
    fun k => if k = 0 then sessAskExec M p_sessA dA cA wA else sessAskExec M p_sessB dB cB wB,
    fun _ _ => none, [(0, 0), (1, 0)], sessWiring_ne, sessWiring_ranked, ?_, ?_,
    sessPair_dual, ?_, ?_, ?_, List.cons_ne_nil _ _, ?_⟩
  · intro p hp
    simp only [sessPair, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  · intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hrA
    · exact hrB
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact hexecA
      · show M.execsB p_sessB h (sessAskExec M p_sessB dB cB wB)
        exact hexecB
    · intro k i j hd
      cases hd
    · intro k k' i i' j j' hd
      cases hd
    · intro k k' i i' j hd
      cases hd
    · intro j idx c m _ hev _
      by_cases hj0 : j = 0
      · subst hj0
        show (sessAskExec M p_sessA dA cA wA).event idx = some (.recv c m) at hev
        by_cases hi0 : idx = 0
        · subst hi0; cases hev
        · by_cases hi1 : idx = 1
          · subst hi1; cases hev
          · by_cases hi2 : idx = 2
            · subst hi2; cases hev
            · have hnev : (sessAskExec M p_sessA dA cA wA).event idx = none := by
                show ([.ask 0 0, .tick 0 dA false, .touch 0 cA wA] : List Ev)[idx]? = none
                exact List.getElem?_eq_none_iff.mpr (by
                  simp only [List.length_cons, List.length_nil]; omega)
              rw [hnev] at hev; cases hev
      · have hj1 : j = 1 := by omega
        subst hj1
        show (sessAskExec M p_sessB dB cB wB).event idx = some (.recv c m) at hev
        by_cases hi0 : idx = 0
        · subst hi0; cases hev
        · by_cases hi1 : idx = 1
          · subst hi1; cases hev
          · by_cases hi2 : idx = 2
            · subst hi2; cases hev
            · have hnev : (sessAskExec M p_sessB dB cB wB).event idx = none := by
                show ([.ask 0 0, .tick 0 dB false, .touch 0 cB wB] : List Ev)[idx]? = none
                exact List.getElem?_eq_none_iff.mpr (by
                  simp only [List.length_cons, List.length_nil]; omega)
              rw [hnev] at hev; cases hev
    · exact ⟨fun k i => i, fun k i j _ hij _ => hij, fun k i j x hd => by cases hd⟩
  · intro k i hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · by_cases hi0 : i = 0
      · subst hi0; exact fun hh => by cases hh
      · by_cases hi1 : i = 1
        · subst hi1; exact fun hh => by cases hh
        · by_cases hi2 : i = 2
          · subst hi2; exact fun hh => by cases hh
          · have hnev : (sessAskExec M p_sessA dA cA wA).event i = none := by
              show ([.ask 0 0, .tick 0 dA false, .touch 0 cA wA] : List Ev)[i]? = none
              exact List.getElem?_eq_none_iff.mpr (by
                simp only [List.length_cons, List.length_nil]; omega)
            rw [hnev]
            exact fun hh => by cases hh
    · show (sessAskExec M p_sessB dB cB wB).event i ≠ some .crash
      by_cases hi0 : i = 0
      · subst hi0; exact fun hh => by cases hh
      · by_cases hi1 : i = 1
        · subst hi1; exact fun hh => by cases hh
        · by_cases hi2 : i = 2
          · subst hi2; exact fun hh => by cases hh
          · have hnev : (sessAskExec M p_sessB dB cB wB).event i = none := by
              show ([.ask 0 0, .tick 0 dB false, .touch 0 cB wB] : List Ev)[i]? = none
              exact List.getElem?_eq_none_iff.mpr (by
                simp only [List.length_cons, List.length_nil]; omega)
            rw [hnev]
            exact fun hh => by cases hh
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨by omega, (1, 0), List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      show WaitsOnB sessWiring ((fun k => M.code (sessPair.getD k "")) 0) h 0 1
        ((fun k => if k = 0 then sessAskExec M p_sessA dA cA wA
          else sessAskExec M p_sessB dB cB wB) 0) 0
      exact hwaitA
    · refine ⟨by omega, (0, 0), List.mem_cons_self, ?_⟩
      show WaitsOnB sessWiring ((fun k => M.code (sessPair.getD k "")) 1) h 1 0
        ((fun k => if k = 0 then sessAskExec M p_sessA dA cA wA
          else sessAskExec M p_sessB dB cB wB) 1) 0
      exact hwaitB

/-- NV:171 over B for the session pair, under elaboration pinning and acceptance of both
    texts (the A and S conjuncts of line `171` are `sessWaitsGroupWitnessA` and
    `sessWaitsGroupWitnessS`). -/
theorem k3m1_sess_waitsGroupB {M : CodeModel} (hE : M.elaborate = elaborateText)
    (ha : M.accepts p_sessA = true) (hb : M.accepts p_sessB = true) :
    M.WaitsGroupWitnessB :=
  sessWaitsGroupWitnessB hE ha hb

end Gabbro.Core.Goal.M1.Session
