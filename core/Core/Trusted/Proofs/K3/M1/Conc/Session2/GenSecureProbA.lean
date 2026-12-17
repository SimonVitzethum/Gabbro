module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.GenGuaranteesA
public import Core.Trusted.Proofs.K3.M1.Conc.Session.SecureProbA
public import Core.Trusted.Proofs.K3.M1.Conc.Session.BridgeB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy over A, the vacuous probabilistic legs, and the A-to-B bridge for
  the generalised session body (assignment K3-W5 r4): every run released at
  most label `0`, so the identity trace matches every trace secret-free; the
  body declares no determinism, faults, random question, ending, expectation,
  privacy, guessing bound or share, so the probabilistic legs are vacuous;
  every A run read event by event is a B execution, the four extra clauses of
  `execsB` discharged from the classification (a receipt is a receive step of
  context `0` at label `0` with a word payload -- the label its text declares
  -- and no access, fault or allocation step occurs).
-/

/-- The read run of a trace of the generalised session body is secret-free at
    every level: its receipts carry label `0`, which flows everywhere, and it
    holds no access. -/
theorem readOf_secretsZero_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) {tr : List (Option CEv × CSys)}
    (htr : Trace (M.step txt h) (M.init txt) tr) :
    (M.readOf txt tr).SecretsZero (M.decl txt).outside (M.decl txt).clearance ℓ := by
  obtain ⟨v, hreach⟩ := Session.trace_reachesBy_sess htr
  obtain ⟨-, -, hallowed⟩ := a_class_sessGen F hf hc (sessGenInv_init F) hreach
  have hform : ∀ ev ∈ AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)),
      Session.SessReadForm ev :=
    fun ev hev => Session.readRun_sess_form hallowed hev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    have hmem : Ev.recv c m ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    have hl : m.label = 0 := (hform _ hmem).1 c m rfl
    refine (hnot ?_).elim
    rw [hl]
    simp only [Flows, Nat.zero_and]
  · intro i hh e a d hev _ _ _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c b sz g o l k pu du ly shp hev hout _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c d hh a hev hout _ _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c d hh hev hout _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim

/-- Secrecy over machine A for the generalised session body, by the identity
    pairing. -/
theorem k3m1_sessGenFam_secureA {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) : M.SecureA txt h ℓ := by
  intro tr htr
  refine ⟨tr, htr, readOf_secretsZero_sessGen F hf hc ℓ htr, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, readOf_secretsZero_sessGen F hf hc ℓ hz, rfl, rfl, rfl,
      rfl, rfl⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Secrecy over machine A at `p_sessC`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_sessC_secureA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → h.faults = false → h.cpuFaults = false → ∀ ℓ,
    M.SecureA p_sessC h ℓ :=
  fun h _ hf hc ℓ => k3m1_sessGenFam_secureA (sessGenFacts_p_sessC hE) hf hc ℓ

/-- The probabilistic guarantees over A for the generalised session body are
    vacuous: it declares no bound. -/
theorem k3m1_sessGenFam_probGuarantees {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} (ℓ : Nat) :
    ProbGuarantees (M.code txt) (M.decl txt) h (M.init txt) ℓ := by
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [F.randomF q] at hws
    subst hws
    exact (hne rfl).elim
  · intro A _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c n p r hmem
      rw [F.endsF] at hmem
      cases hmem
    · intro c ht
      rw [F.terminatesF c] at ht
      cases ht
    · intro c b hexp'
      rw [F.expectedF c] at hexp'
      cases hexp'
    · intro q p r A' hpriv'
      rw [F.privacyF q] at hpriv'
      cases hpriv'
    · intro q p r b hguess'
      rw [F.guessF q] at hguess'
      cases hguess'

/-- Determinism over A for the generalised session body is vacuous: it
    declares none. -/
theorem k3m1_sessGenFam_deterministic {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} :
    (M.decl txt).deterministic = true →
      DeterministicRuns (M.execsA txt h) (M.decl txt).outside := by
  intro hdet
  rw [F.deterministicF] at hdet
  cases hdet

/-- Shares over A for the generalised session body are vacuous: it declares
    none. -/
theorem k3m1_sessGenFam_shares {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} :
    SharesKept (M.code txt) (M.decl txt) h (M.init txt) (deviceCtx txt) := by
  refine ⟨?_, ?_⟩
  · intro es u c n _ _ _ _ _ hsh _
    have hnone := F.shareF (u.ref.dom c)
    rw [hnone] at hsh
    cases hsh
  · intro k state label _ _ _ _ _ i c n _ _ _ _ hsh _
    have hnone := F.shareF ((state i).ref.dom c)
    rw [hnone] at hsh
    cases hsh

/-- Masked faults over A for the generalised session body are vacuous: it
    declares none. -/
theorem k3m1_sessGenFam_faultsMasked {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl txt).faults = some (k, pt) →
      FaultsMasked (M.execsA txt h) (M.decl txt).outside k pt := by
  intro hf
  rw [F.faultsF] at hf
  cases hf

/-- The probabilistic guarantees over A at `p_sessC`, for a model elaborating
    by `elaborateText`. -/
theorem k3m1_sessC_probGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → h.cpuFaults = false → ∀ ℓ,
    ProbGuarantees (M.code p_sessC) (M.decl p_sessC) h (M.init p_sessC) ℓ :=
  fun h _ _ ℓ => k3m1_sessGenFam_probGuarantees (sessGenFacts_p_sessC hE) ℓ

/-- The A-to-B bridge conjunct for the generalised session body: every A run
    is a B execution. -/
theorem k3m1_sessGenFam_execsAB {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt)
    (hff : ∀ h, M.rowsHold txt h → h.faults = false ∧ h.cpuFaults = false) :
    ∀ h, M.rowsHold txt h → ∀ x, M.execsA txt h x → M.execsB txt h x := by
  intro h hrows x hx
  obtain ⟨es, u, hr, hxeq⟩ := hx
  subst hxeq
  obtain ⟨hfaults, hcpu⟩ := hff h hrows
  have hag : RunGuarantees (M.decl txt) (M.start txt) (emitted CEv.emit es) h :=
    (k3m1_sessGenFam_aGuarantees F h hrows hfaults hcpu hr).1
  have hexec : ExecutionOf (M.code txt) h (M.decl txt).outside (M.decl txt).device
      (M.initDom txt) (Execution.ofList
        (AB.readRun (M.start txt) [] (emitted CEv.emit es)) (M.initDom txt)
        (durableOfText txt)) :=
    AB.aRunsAreBExecutions (M.code txt) (M.decl txt) h (M.initDom txt)
      (durableOfText txt) es u hr hag
  obtain ⟨-, -, hallowed⟩ := a_class_sessGen F hfaults hcpu (sessGenInv_init F) hr
  refine ⟨hexec, rfl, ?_, ?_, ?_, ?_⟩
  · intro i c m hi
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.recv c m) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨m', hrstep, hm⟩ := AB.readStep_recv_inv hstep.symm
    have hall : Session.AllowedStepSess (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    subst hm
    rcases hall with heq | ⟨vv, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m'', heq, hl, hpl⟩ | heq | ⟨l, heq⟩ | ⟨pc, n, cell, w, sc, ds, heq⟩ |
      ⟨cell, w, heq⟩
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
      refine ⟨?_, hpl⟩
      show m'.label = labelOfText txt m'.qid
      rw [hl, Session.labelOfText_eq_qlabel, F.qlabelF]
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
  · intro i hh e a d hi _
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.access hh e a d) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨c', via, ev, authBy, hrstep, -⟩ := AB.readStep_access_inv hstep.symm
    have hall : Session.AllowedStepSess (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (Session.allowed_ne_access hall hrstep).elim
  · intro i l v hi
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.fault l v) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    have hrstep := Session.readStep_fault_inv hstep.symm
    have hall : Session.AllowedStepSess (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (Session.allowed_ne_fault hall hrstep).elim
  · intro i c base size gen owner label kind purpose dur ly shp hi _
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.alloc c base size gen owner label kind purpose dur ly shp) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨label', kind', layout, exec, _, hrstep, -⟩ := AB.readStep_alloc_inv hstep.symm
    have hall : Session.AllowedStepSess (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (Session.allowed_ne_alloc hall hrstep).elim

/-- The A-to-B bridge conjunct at `p_sessC`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_sessC_execsAB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → ∀ x, M.execsA p_sessC h x → M.execsB p_sessC h x :=
  k3m1_sessGenFam_execsAB (sessGenFacts_p_sessC hE)
    (fun h hr => pSessC_rowsHold_faultfree hE hr)

/-- Continuation over A for the generalised session body: from every reached
    state context `0` reaches a synchronising ask or send within at most three
    further steps (the take, payload read and jump ahead of a send; at the
    head address the ask or the first send itself, by the parameter), with no
    crash, fault or register fault in between. -/
theorem k3m1_sessGenFam_continues {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt)
    (hff : ∀ h, M.rowsHold txt h → h.faults = false ∧ h.cpuFaults = false)
    {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) : M.Continues txt h := by
  obtain ⟨hf, -⟩ := hff h hrows
  intro es u c hr hstarted _ _ _
  have hinv : SessGenInv outFirst u := (a_class_sessGen F hf hcpu (sessGenInv_init F) hr).1
  have hc0 : c = 0 := sessGen_ctx_eq_zero hinv hstarted
  subst hc0
  obtain (hpc | hpc | hpc | hpc | hpc) := hinv.2.1
  · by_cases ho : outFirst = true
    · subst ho
      obtain ⟨vv, d, cell, w, v, hstep, -, -, -⟩ := send1_step_sessGen F hf hcpu hinv hpc
      refine Or.inr ⟨[], u, .send 0 ⟨0, 0, vv⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
    · have hf2 : outFirst = false := by
        simp only [Bool.not_eq_true] at ho
        exact ho
      subst hf2
      obtain ⟨d, cell, w, v, hstep, -, -⟩ := ask_step_sessGen F hinv hpc
      refine Or.inr ⟨[], u, .ask 0 0, true, d, cell, w, false, v, ReachesBy.refl u,
        List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
  · obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
      take_step_sessGen F hf hcpu hinv hpc
    obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
      msgPayload_step_sessGen F hf hcpu hinv1 hpc1
    obtain ⟨vv, d3, cell3, w3, v3, hstep3, -, -, -⟩ :=
      send_step_sessGen F hf hcpu hinv2 hpc2
    refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 true),
        some (.act 0 none false d2 cell2 w2 false)], v2,
      .send 0 ⟨0, 0, vv⟩ 0 false none, true, d3, cell3, w3, false, v3,
      ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl v2)), ?_, ?_,
      ?_, hstep3, rfl, True.intro⟩
    · intro hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim
    · intro l vv hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim
    · intro c' pc r' vv cap hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim
  · obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
      msgPayload_step_sessGen F hf hcpu hinv hpc
    obtain ⟨vv, d3, cell3, w3, v3, hstep3, -, -, -⟩ :=
      send_step_sessGen F hf hcpu hinv1 hpc1
    refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false)], v1,
      .send 0 ⟨0, 0, vv⟩ 0 false none, true, d3, cell3, w3, false, v3,
      ReachesBy.cons _ hstep1 (ReachesBy.refl v1), ?_, ?_, ?_, hstep3, rfl,
      True.intro⟩
    · intro hh
      simp only [List.mem_singleton] at hh
      cases hh
    · intro l vv hh
      simp only [List.mem_singleton] at hh
      cases hh
    · intro c' pc r' vv cap hh
      simp only [List.mem_singleton] at hh
      cases hh
  · obtain ⟨vv, d, cell, w, v, hstep, -, -, -⟩ := send_step_sessGen F hf hcpu hinv hpc
    refine Or.inr ⟨[], u, .send 0 ⟨0, 0, vv⟩ 0 false none, true, d, cell, w, false, v,
      ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
      fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
  · obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
      jump_step_sessGen F hf hcpu hinv hpc
    obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
      take_step_sessGen F hf hcpu hinv1 hpc1
    obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
      msgPayload_step_sessGen F hf hcpu hinv2 hpc2
    obtain ⟨vv, d4, cell4, w4, v4, hstep4, -, -, -⟩ :=
      send_step_sessGen F hf hcpu hinv3 hpc3
    refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 none false d2 cell2 w2 true),
        some (.act 0 none false d3 cell3 w3 false)], v3,
      .send 0 ⟨0, 0, vv⟩ 0 false none, true, d4, cell4, w4, false, v4,
      ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2
        (ReachesBy.cons _ hstep3 (ReachesBy.refl v3))), ?_, ?_, ?_, hstep4, rfl,
      True.intro⟩
    · intro hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim
    · intro l vv hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim
    · intro c' pc r' vv cap hh
      simp only [List.mem_cons, List.mem_singleton] at hh
      rcases hh with hh | hh | hh | hh <;>
        first | (simp only [Option.some.injEq, reduceCtorEq] at hh) |
          exact (List.not_mem_nil hh).elim

/-- Continuation over A at `p_sessC`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_sessC_continues {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → h.cpuFaults = false → M.Continues p_sessC h :=
  fun h hrows hcpu => k3m1_sessGenFam_continues (sessGenFacts_p_sessC hE)
    (fun h hr => pSessC_rowsHold_faultfree hE hr) hrows hcpu

end Gabbro.Core.Goal.M1.Session2
