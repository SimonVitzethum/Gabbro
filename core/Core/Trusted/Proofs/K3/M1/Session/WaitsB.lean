module

public import Core.Trusted.Proofs.K3.M1.Session.BridgeB
public import Core.Trusted.Proofs.K3.M1.Session.Pair
public import Core.Trusted.Proofs.K3.M1.Session.StepsExistA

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
noncomputable def sessAfterAsk (code : Code) : TCtl :=
  ((TCtl.init code 0).atJoin code.joinAt).next

/-- Every event of the ask execution of B is its ask, tick or touch. -/
theorem sessAskExec_event_cases {M : CodeModel} {txt : String} {d cell w : Nat} {i : Nat}
    {e : Ev} (hi : (sessAskExec M txt d cell w).event i = some e) :
    (i = 0 ∧ e = .ask 0 0) ∨ (i = 1 ∧ e = .tick 0 d false) ∨
      (i = 2 ∧ e = .touch 0 cell w) := by
  have hsw : ([.ask 0 0, .tick 0 d false, .touch 0 cell w] : List Ev)[i]? = some e := hi
  by_cases hi0 : i = 0
  · subst hi0
    simp only [List.getElem?_cons_zero] at hsw
    cases hsw
    exact Or.inl ⟨rfl, rfl⟩
  · by_cases hi1 : i = 1
    · subst hi1
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hsw
      cases hsw
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · by_cases hi2 : i = 2
      · subst hi2
        simp only [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
          at hsw
        cases hsw
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · have hnone : ([.ask 0 0, .tick 0 d false, .touch 0 cell w] : List Ev)[i]? = none :=
          List.getElem?_eq_none_iff.mpr (by
            simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hsw
        cases hsw

/-- The domain of context `0` in the ask execution is its starting domain `0`. -/
theorem sessAskExec_domainAt {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {d cell w : Nat} (i : Nat) :
    (sessAskExec M txt d cell w).DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, ?_⟩
  · intro s d' _ hev
    rcases sessAskExec_event_cases hev with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> cases h1
  · refine Or.inr ⟨?_, ?_⟩
    · intro s c0 d' hev
      rcases sessAskExec_event_cases hev with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> cases h1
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
    rcases sessAskExec_event_cases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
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

/-- The visit of context `0` in the ask execution of B: the ask, its tick and its
    touch, from the entry control to the control after the ask. -/
theorem sessAskExec_visits {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} {d cell w : Nat}
    (hd : d = h.dur (.ask 0) 0 ((TCtl.init (M.code txt) 0).view (.ask 0)))
    (hcell : cell = h.timingCell 0)
    (hw' : w = h.touch 0 (.ask 0)
      ((TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0))) :
    Visits (sessAskExec M txt d cell w) (M.code txt) h 0 (TCtl.init (M.code txt) 0)
      (sessAskEvs d cell w) { sessAfterAsk (M.code txt) with owed := none } [] := by
  have ht0 : (TCtl.init (M.code txt) 0).pc = 1 := F.entryEq 0
  have hreg0 : ((TCtl.init (M.code txt) 0).atJoin (M.code txt).joinAt).reg 0 = 0 := rfl
  have huarch1 : (sessAskExec M txt d cell w).uarchAt 1 (h.timingCell 0) = 0 := by
    simp only [Execution.uarchAt, sessAskExec, Execution.ofList]
    rfl
  have huarch2 : (sessAskExec M txt d cell w).uarchAt 2 (h.timingCell 0) = 0 := by
    simp only [Execution.uarchAt, sessAskExec, Execution.ofList]
    rfl
  have hev1 : (1, Ev.tick 0 d false) = (1, Ev.tick 0
      (h.dur (.ask 0) 0 ((TCtl.init (M.code txt) 0).view (.ask 0))) false) := by
    rw [hd]
  have hev2 : (2, Ev.touch 0 cell w) = (2, Ev.touch 0 (h.timingCell 0)
      (h.touch ((sessAskExec M txt d cell w).uarchAt 2 (h.timingCell 0)) (.ask 0)
        ((TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0)))) := by
    rw [huarch2, hcell, hw']
  show Visits (sessAskExec M txt d cell w) (M.code txt) h 0 (TCtl.init (M.code txt) 0)
    [(0, .ask 0 0), (1, .tick 0 d false), (2, .touch 0 cell w)]
    { sessAfterAsk (M.code txt) with owed := none } []
  rw [hev1, hev2]
  have hdone : Visits (sessAskExec M txt d cell w) (M.code txt) h 0
      { sessAfterAsk (M.code txt) with owed := none } []
      { sessAfterAsk (M.code txt) with owed := none } [] :=
    Visits.here (Thread.done _)
  have htouch : Visits (sessAskExec M txt d cell w) (M.code txt) h 0
      { sessAfterAsk (M.code txt) with owed := some ⟨.ask 0,
        (TCtl.init (M.code txt) 0).view (.ask 0),
        (TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0),
        h.timingCell 0, 0, true⟩ }
      [(2, .touch 0 (h.timingCell 0)
        (h.touch ((sessAskExec M txt d cell w).uarchAt 2 (h.timingCell 0)) (.ask 0)
          ((TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0))))]
      { sessAfterAsk (M.code txt) with owed := none } [] :=
    by exact @Visits.touch _ _ _ _ _ _ ⟨.ask 0,
        (TCtl.init (M.code txt) 0).view (.ask 0),
        (TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0),
        h.timingCell 0, 0, true⟩ 2 [] _ rfl rfl hdone
  have htick : Visits (sessAskExec M txt d cell w) (M.code txt) h 0
      { sessAfterAsk (M.code txt) with owed := some ⟨.ask 0,
        (TCtl.init (M.code txt) 0).view (.ask 0),
        (TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0),
        h.timingCell 0, 0, false⟩ }
      [(1, .tick 0 (h.dur (.ask 0) 0 ((TCtl.init (M.code txt) 0).view (.ask 0))) false),
        (2, .touch 0 (h.timingCell 0)
          (h.touch ((sessAskExec M txt d cell w).uarchAt 2 (h.timingCell 0)) (.ask 0)
            ((TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0))))]
      { sessAfterAsk (M.code txt) with owed := none } [] :=
    by exact @Visits.tick _ _ _ _ _ _ ⟨.ask 0,
        (TCtl.init (M.code txt) 0).view (.ask 0),
        (TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0),
        h.timingCell 0, 0, false⟩ 1 _ _ rfl rfl huarch1 htouch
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
  exact Visits.emit 0 0 rfl hinstr hemit (sessAskExec_domainAt F 0) htick

/-- Context `0` waits at the end of the ask execution of B on the other program. -/
theorem sessWaitsOnB_ask {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} {d cell w : Nat}
    (hd : d = h.dur (.ask 0) 0 ((TCtl.init (M.code txt) 0).view (.ask 0)))
    (hcell : cell = h.timingCell 0)
    (hw' : w = h.touch 0 (.ask 0)
      ((TCtl.init (M.code txt) 0).touchOf (sessAfterAsk (M.code txt)) (.ask 0)))
    {k k' : Nat} (hk : (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0)) :
    WaitsOnB sessWiring (M.code txt) h k k' (sessAskExec M txt d cell w) 0 := by
  have ht0 : (TCtl.init (M.code txt) 0).pc = 1 := F.entryEq 0
  have hpc : (sessAfterAsk (M.code txt)).pc = 2 := by
    show ((TCtl.init (M.code txt) 0).atJoin (M.code txt).joinAt).pc + 1 = 2
    have h1 : ((TCtl.init (M.code txt) 0).atJoin (M.code txt).joinAt).pc =
        (TCtl.init (M.code txt) 0).pc := rfl
    rw [h1, ht0]
  have hreg : (sessAfterAsk (M.code txt)).reg 0 = 0 := rfl
  refine ⟨sessAskEvs d cell w, { sessAfterAsk (M.code txt) with owed := none }, 1, 0,
    Or.inl rfl, ?_, sessAskExec_eventsOf, ?_, rfl, ?_, ?_, ?_⟩
  · intro i hi
    rcases hi with hh | ⟨c₀, _, hh⟩ <;>
      rcases sessAskExec_event_cases hh with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> cases h1
  · exact sessAskExec_visits F hd hcell hw'
  · rw [hpc]
    exact F.instrTake
  · rw [hreg]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨0, 0, 0, 0⟩, by
        show (⟨0, 0, 0, 0⟩ : Wire) ∈ Wiring.out sessWiring 1
        have ho : Wiring.out sessWiring 1 = [⟨0, 0, 0, 0⟩] := rfl
        rw [ho]
        exact List.mem_singleton_self _, rfl, rfl, rfl⟩
    · exact ⟨⟨0, 1, 0, 0⟩, by
        show (⟨0, 1, 0, 0⟩ : Wire) ∈ Wiring.out sessWiring 0
        have ho : Wiring.out sessWiring 0 = [⟨0, 1, 0, 0⟩] := rfl
        rw [ho]
        exact List.mem_singleton_self _, rfl, rfl, rfl⟩
  · intro j msg hj _
    rcases sessAskExec_event_cases hj with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> cases h1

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
      (AB.readRun (M.start txt) [] [Step.ask 0 0, Step.tick 0 d false, Step.touch 0 cell w])
      (M.initDom txt) (durableOfText txt)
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
    sessPair_dual, ?_, ?_, List.cons_ne_nil _ _, ?_⟩
  · intro p hp
    simp only [sessPair, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  · intro k hk
    have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hrA
    · exact hrB
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hk2 : k < 2 := hk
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
    · intro j idx c m hj0 hev _
      have hj2 : j < 2 := hj0
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · change (sessAskExec M p_sessA dA cA wA).event idx = some (.recv c m) at hev
        rcases sessAskExec_event_cases hev with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> cases h1
      · change (sessAskExec M p_sessB dB cB wB).event idx = some (.recv c m) at hev
        rcases sessAskExec_event_cases hev with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> cases h1
    · exact ⟨fun k i => i, fun k i j _ hij _ => hij, fun k i j x hd => by cases hd⟩
  · intro k i hk
    have hk2 : k < 2 := hk
    refine And.intro ?_ ?_
    · intro hh
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · change (sessAskExec M p_sessA dA cA wA).event i = some Ev.crash at hh
        rcases sessAskExec_event_cases hh with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> cases h1
      · change (sessAskExec M p_sessB dB cB wB).event i = some Ev.crash at hh
        rcases sessAskExec_event_cases hh with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> cases h1
    · intro hs
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have hsw : sendWire sessWiring
            (fun k => if k = 0 then sessAskExec M p_sessA dA cA wA
              else sessAskExec M p_sessB dB cB wB) 0 i = none := by
          cases hi : (sessAskExec M p_sessA dA cA wA).event i with
          | none => rfl
          | some e =>
            rcases sessAskExec_event_cases hi with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;>
              rw [h1] at hi <;> rfl
        rw [hsw] at hs
        cases hs
      · have hsw : sendWire sessWiring
            (fun k => if k = 0 then sessAskExec M p_sessA dA cA wA
              else sessAskExec M p_sessB dB cB wB) 1 i = none := by
          cases hi : (sessAskExec M p_sessB dB cB wB).event i with
          | none => rfl
          | some e =>
            rcases sessAskExec_event_cases hi with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;>
              rw [h1] at hi <;> rfl
        rw [hsw] at hs
        cases hs
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨by show (0 : Nat) < 2; omega, (1, 0),
        List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      show WaitsOnB sessWiring ((fun k => M.code (sessPair.getD k "")) 0) h 0 1
        ((fun k => if k = 0 then sessAskExec M p_sessA dA cA wA
          else sessAskExec M p_sessB dB cB wB) 0) 0
      exact hwaitA
    · refine ⟨by show (1 : Nat) < 2; omega, (0, 0), List.mem_cons_self, ?_⟩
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
