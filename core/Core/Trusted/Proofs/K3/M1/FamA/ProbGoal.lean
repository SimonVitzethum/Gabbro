module
public import Core.Trusted.Proofs.K3.M1.FamA.ChoiceA
public import Core.Trusted.Proofs.K3.M1.FamA.PairHistA
public import Core.Trusted.Proofs.Axiomatic.ReachRefutable
@[expose] public section
namespace Gabbro.Core.Goal.M1.FamA
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-!
  Probabilistic noninterference over machine A for the F1 family (assignment K3-W1a):
  paired adversaries pick alike up to secret payloads at every history, nothing draws,
  so their expectations over the low observations agree at every depth.
-/
/-- Probabilistic noninterference over A for an F1 program. -/
theorem f1_probNoninterferent {M : CodeModel} {p : String} {K Ls : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    (hrandom : ∀ q, (M.decl p).random q = [])
    {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbNoninterferent (M.code p) (M.decl p) h (M.init p) ℓ (M.lowObs p h ℓ) := by
  classical
  intro A A' hvalid hvalid' _ _ hsame k T
  have key : ∀ (n : Nat) (hist hist' : List Choice),
      Reached (M.decl p) (M.init p) A hist → Reached (M.decl p) (M.init p) A' hist' →
      F1PairHistProb (M.code p) (M.decl p) h K ℓ (M.init p) (M.init p) hist hist' →
      expOfG (fun _ ch => (randomDraw (M.decl p) ch.1).map fun r => r.2.2)
          (fun hist ch d => withDraw (M.decl p) (lastState (M.init p) hist) ch d) A
          (fun hh => if T (M.lowObs p h ℓ hh) then 1 else 0) n hist =
        expOfG (fun _ ch => (randomDraw (M.decl p) ch.1).map fun r => r.2.2)
          (fun hist ch d => withDraw (M.decl p) (lastState (M.init p) hist) ch d) A'
          (fun hh => if T (M.lowObs p h ℓ hh) then 1 else 0) n hist' := by
    intro n
    induction n with
    | zero =>
        intro hist hist' _ _ hp'
        simp only [expOfG, f1_pairHistProb_lowObs hF hdom hdur hc hp']
    | succ n ih =>
        intro hist hist' hr hr' hp'
        have hpair_end : F1Pair (F1ZeroMsg ℓ) (M.decl p) K
            (lastState (M.init p) hist) (lastState (M.init p) hist') := by
          rw [f1_lastState_endState, f1_lastState_endState]
          exact F1PairHistProb.end_pair hp'
        have hObs : M.lowObs p h ℓ hist = M.lowObs p h ℓ hist' :=
          f1_pairHistProb_lowObs hF hdom hdur hc hp'
        have hpm := hsame hist hist' hr hr' hObs
        have hd : Drawable ((randomDraw (M.decl p) (A hist).1).map fun r => r.2.2) 0 := by
          rw [f1_randomDraw_none hrandom]
          intro ws hws
          cases hws
        have hd' : Drawable ((randomDraw (M.decl p) (A' hist').1).map fun r => r.2.2) 0 := by
          rw [f1_randomDraw_none hrandom]
          intro ws hws
          cases hws
        have hs1 := hvalid hist 0 hr hd
        have hs2 := hvalid' hist' 0 hr' hd'
        rw [f1_withDraw hrandom] at hs1 hs2
        obtain ⟨hprobEv, hpair2⟩ := f1_choice_corrProb hF hc hf hpair_end hs1 hs2 hpm
        have hp'2 : F1PairHistProb (M.code p) (M.decl p) h K ℓ (M.init p) (M.init p)
            (hist ++ [A hist]) (hist' ++ [A' hist']) := by
          have hcons : F1PairHistProb (M.code p) (M.decl p) h K ℓ
              (F1EndState (M.init p) hist) (F1EndState (M.init p) hist')
              [A hist] [A' hist'] := by
            rw [f1_lastState_endState] at hs1 hs2
            rw [f1_lastState_endState, f1_lastState_endState] at hpair_end
            exact F1PairHistProb.cons hpair_end hs1 hs2 hprobEv hpair2
              (F1PairHistProb.nil hpair2)
          exact hp'.append hcons
        have hrnd : (randomDraw (M.decl p) (A hist).1).map (fun r => r.2.2) = none := by
          rw [f1_randomDraw_none hrandom]
          rfl
        have hrnd' : (randomDraw (M.decl p) (A' hist').1).map (fun r => r.2.2) = none := by
          rw [f1_randomDraw_none hrandom]
          rfl
        have hstep_reach : Reached (M.decl p) (M.init p) A (hist ++ [A hist]) := by
          have h1 : (hist ++ [match (randomDraw (M.decl p) (A hist).1).map (fun r => r.2.2) with
              | some _ => withDraw (M.decl p) (lastState (M.init p) hist) (A hist) 0
              | none => A hist]) = hist ++ [A hist] := by
            rw [hrnd]
          rw [← h1]
          exact ReachedG.step 0 (by
            show Drawable ((randomDraw (M.decl p) (A hist).1).map fun r => r.2.2) 0
            rw [hrnd]
            intro ws hws
            cases hws) hr
        have hstep_reach' : Reached (M.decl p) (M.init p) A' (hist' ++ [A' hist']) := by
          have h1 : (hist' ++ [match (randomDraw (M.decl p) (A' hist').1).map (fun r => r.2.2) with
              | some _ => withDraw (M.decl p) (lastState (M.init p) hist') (A' hist') 0
              | none => A' hist']) = hist' ++ [A' hist'] := by
            rw [hrnd']
          rw [← h1]
          exact ReachedG.step 0 (by
            show Drawable ((randomDraw (M.decl p) (A' hist').1).map fun r => r.2.2) 0
            rw [hrnd']
            intro ws hws
            cases hws) hr'
        simp only [expOfG, hrnd, hrnd', f1_withDraw hrandom]
        have hih := ih _ _ hstep_reach hstep_reach' hp'2
        simp only [f1_withDraw hrandom] at hih
        exact hih
  exact key k [] [] ReachedG.nil ReachedG.nil
    (F1PairHistProb.nil (f1Pair_self (f1Inv_init hF.entry hdom hdur)))
/-- The ProbNoninterferent leg for `p_det`. -/
theorem k3m1_p_det_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_det h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_det) (M.decl p_det) h (M.init p_det) ℓ (M.lowObs p_det h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1)
    pDet_domains pDet_text.2.2.2.2 pDet_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ
/-- The ProbNoninterferent leg for `p_fault`. -/
theorem k3m1_p_fault_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_fault h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_fault) (M.decl p_fault) h (M.init p_fault) ℓ
      (M.lowObs p_fault h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pFault_devices pFault_instr pFault_entry
    pFault_declFacts.1) pFault_domains pFault_text.2.2.2.2
    pFault_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ
/-- The ProbNoninterferent leg for `p_share`. -/
theorem k3m1_p_share_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_share h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_share) (M.decl p_share) h (M.init p_share) ℓ
      (M.lowObs p_share h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pShare_devices pShare_instr pShare_entry
    pShare_declFacts.1) pShare_domains pShare_text.2.2.2.2
    pShare_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ
/-- The ProbNoninterferent leg for `p_secret`. -/
theorem k3m1_p_secret_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_secret h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_secret) (M.decl p_secret) h (M.init p_secret) ℓ
      (M.lowObs p_secret h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry
    pSecret_declFacts.1) pSecret_domains pSecret_text.2.2.2.2
    pSecret_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ
/-- The ProbNoninterferent leg for `p_blind`. -/
theorem k3m1_p_blind_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_blind h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_blind) (M.decl p_blind) h (M.init p_blind) ℓ
      (M.lowObs p_blind h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry
    pBlind_declFacts.1) pBlind_domains pBlind_text.2.2.2.2
    pBlind_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ
/-!
  Masked faults over machine A for the F1 family (assignment K3-W1a): deleting the memory
  fault steps of a run of `p_fault` leaves a fault-free run whose read events are the
  faulty run's with the fault events deleted, hence with the same environment choices
  and the same context threads.
-/
/-- A trace and its fault-free mate: paired states at every step, fault steps of the
    faulty trace deleted, every other step kept with the same event. -/
inductive F1FaultPairTrace (code : Code) (decl : Decl) (h : Hw) (K Ls : Nat) :
    CSys → CSys → List (Option CEv × CSys) → List (Option CEv × CSys) → Prop where
  | nil {u v : CSys} (hp : F1FaultPair decl K u v) :
      F1FaultPairTrace code decl h K Ls u v [] []
  | fault {u v : CSys} {e : Option CEv} {w : CSys} {tr tr' : List (Option CEv × CSys)}
      (hp : F1FaultPair decl K u v) (hs : CStep code decl h u e w)
      (hf : ∃ l vv, e = some (.env (.fault l vv))) (hp' : F1FaultPair decl K w v)
      (ht : F1FaultPairTrace code decl h K Ls w v tr tr') :
      F1FaultPairTrace code decl h K Ls u v ((e, w) :: tr) tr'
  | step {u v : CSys} {e e' : Option CEv} {w w' : CSys} {tr tr' : List (Option CEv × CSys)}
      (hp : F1FaultPair decl K u v) (hs : CStep code decl h u e w)
      (hs' : CStep code decl h v e' w') (he : e' = e) (hp' : F1FaultPair decl K w w')
      (hNF : ∀ st ∈ CEv.emit e, F1AllowedNF decl Ls st)
      (ht : F1FaultPairTrace code decl h K Ls w w' tr tr') :
      F1FaultPairTrace code decl h K Ls u v ((e, w) :: tr) ((e', w') :: tr')
/-- The right trace of a fault-paired trace is a trace. -/
theorem F1FaultPairTrace.trace_right {code : Code} {decl : Decl} {h : Hw} {K Ls : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1FaultPairTrace code decl h K Ls u v tr tr') : Trace (CStep code decl h) v tr' := by
  induction hp with
  | nil => exact Trace.nil _
  | fault _ _ _ _ _ ih => exact ih
  | step _ _ hs' _ _ _ _ ih => exact Trace.cons hs' ih
/-- Every trace transforms to a fault-free mate trace. -/
theorem f1_fault_trace {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false) :
    ∀ {u v : CSys}, F1FaultPair decl K u v → ∀ {tr : List (Option CEv × CSys)},
      Trace (CStep code decl h) u tr →
      ∃ tr', F1FaultPairTrace code decl h K Ls u v tr tr' := by
  intro u v hpair tr htr
  induction htr generalizing v with
  | nil s => exact ⟨[], F1FaultPairTrace.nil hpair⟩
  | cons hs htr ih =>
    rcases f1_fault_step hF hc hpair hs with ⟨l, vv, he, hpw⟩ | ⟨e', w', hs', he, hpw, hNF⟩
    · obtain ⟨tr', ht⟩ := ih hpw
      exact ⟨tr', F1FaultPairTrace.fault hpair hs ⟨l, vv, he⟩ hpw ht⟩
    · obtain ⟨tr', ht⟩ := ih hpw
      exact ⟨(e', w') :: tr', F1FaultPairTrace.step hpair hs hs' he hpw hNF ht⟩
/-- A fault-free allowed step is not a memory fault. -/
theorem f1NotFaultStep_of_allowedNF {decl : Decl} {Ls : Nat} {r : Step}
    (hr : F1AllowedNF decl Ls r) : f1NotFaultStep r = true := by
  rcases hr with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl
/-- The emitted steps of a fault-free mate trace are the fault-free emitted steps of the
    faulty trace. -/
theorem F1FaultPairTrace.emitted_filter {code : Code} {decl : Decl} {h : Hw} {K Ls : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1FaultPairTrace code decl h K Ls u v tr tr') :
    emitted CEv.emit (tr'.map Prod.fst) =
      (emitted CEv.emit (tr.map Prod.fst)).filter f1NotFaultStep := by
  induction hp with
  | nil => rfl
  | fault _ _ hf _ _ ih =>
    obtain ⟨l, vv, rfl⟩ := hf
    simp only [emitted] at ih
    simp only [List.map_cons, emitted, List.flatMap_cons, CEv.emit, List.filter_append,
      f1NotFaultStep, List.filter_cons, List.filter_nil, ↓reduceIte, Bool.false_eq_true,
      List.nil_append, ih]
  | step _ _ _ he _ hNF _ ih =>
    have hfil : (CEv.emit _).filter f1NotFaultStep = CEv.emit _ :=
      f1_filter_eq_self (fun st hst => f1NotFaultStep_of_allowedNF (hNF st hst))
    simp only [emitted] at ih
    simp only [List.map_cons, emitted, List.flatMap_cons, he, List.filter_append, hfil, ih]
/-- The emitted steps of a fault-free mate trace are fault-free allowed. -/
theorem F1FaultPairTrace.emittedNF {code : Code} {decl : Decl} {h : Hw} {K Ls : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1FaultPairTrace code decl h K Ls u v tr tr') :
    ∀ st ∈ emitted CEv.emit (tr'.map Prod.fst), F1AllowedNF decl Ls st := by
  induction hp with
  | nil =>
    intro st hst
    cases hst
  | fault _ _ _ _ _ ih =>
    intro st hst
    exact ih st hst
  | step _ _ _ he _ hNF _ ih =>
    intro st hst
    simp only [List.map_cons, emitted, List.flatMap_cons, List.mem_append] at hst
    rcases hst with hst | hst
    · rw [he] at hst
      exact hNF st hst
    · exact ih st hst

/-- The read events of a fault-free mate trace are those of the faulty trace with the
    fault events deleted. -/
theorem f1_readRun_faultfree {code : Code} {decl : Decl} {K Ls : Nat} {h : Hw}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1FaultPairTrace code decl h K Ls u v tr tr')
    (hallow : ∀ st ∈ emitted CEv.emit (tr.map Prod.fst), F1Allowed decl Ls st) (σ0 : State) :
    AB.readRun σ0 [] (emitted CEv.emit (tr'.map Prod.fst)) =
      (AB.readRun σ0 [] (emitted CEv.emit (tr.map Prod.fst))).filter f1NotFaultEv := by
  have hNF : ∀ st ∈ emitted CEv.emit (tr'.map Prod.fst), F1Allowed decl Ls st :=
    fun st hst => Or.inl (hp.emittedNF st hst)
  rw [f1_readRun_map hNF σ0 [], f1_readRun_map hallow σ0 []]
  simp only [List.nil_append]
  rw [hp.emitted_filter, f1_map_filter_fault hallow]

/-- A reached-by run is a trace. -/
theorem f1_reachesBy_trace {Sys EvT : Type} {step : Sys → Option EvT → Sys → Prop}
    {s : Sys} {es : List (Option EvT)} {u : Sys} (hr : ReachesBy step s es u) :
    ∃ tr, Trace step s tr ∧ tr.map Prod.fst = es := by
  induction hr with
  | refl s => exact ⟨[], Trace.nil s, rfl⟩
  | cons e hs _ ih =>
    obtain ⟨tr, htr, hmap⟩ := ih
    exact ⟨(_, _) :: tr, Trace.cons hs htr, by simp only [List.map_cons, hmap]⟩

/-- A trace reaches by its events. -/
theorem f1_trace_reachesBy {Sys EvT : Type} {step : Sys → Option EvT → Sys → Prop}
    {s : Sys} {tr : List (Option EvT × Sys)} (htr : Trace step s tr) :
    ∃ u, ReachesBy step s (tr.map Prod.fst) u := by
  induction htr with
  | nil s => exact ⟨s, ReachesBy.refl s⟩
  | cons hstep _ ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨v, ReachesBy.cons _ hstep hv⟩

/-- Masked faults over A for `p_fault`: every run with at most the declared one fault
    location has a fault-free mate with the same environment choices and the same
    threads, obtained by deleting its fault steps. -/
theorem k3m1_p_fault_faultsMasked {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_fault h) (k : Nat) (pt : Option Nat)
    (hfdecl : (M.decl p_fault).faults = some (k, pt)) :
    FaultsMasked (M.execsA p_fault h) (M.decl p_fault).outside k pt := by
  have hdecl : (M.decl p_fault).faults = some (1, none) := pFault_decl
  rw [hdecl] at hfdecl
  simp only [Option.some.injEq, Prod.mk.injEq] at hfdecl
  obtain ⟨rfl, rfl⟩ := hfdecl
  have hc : h.cpuFaults = false :=
    hrows.1 7 (by rw [pFault_rowsOf hE]; exact List.mem_singleton.mpr rfl)
  have hF : F1Facts (M.code p_fault) (M.decl p_fault) 1 0 :=
    f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1
  have hu0 : F1Inv (M.decl p_fault) 1 (M.init p_fault) :=
    f1Inv_init hF.entry pFault_domains pFault_text.2.2.2.2
  have hpair0 : F1FaultPair (M.decl p_fault) 1 (M.init p_fault) (M.init p_fault) :=
    ⟨hu0, hu0, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · intro pt' hpt
    cases hpt
  · intro x hx _
    obtain ⟨es, u, hreach, rfl⟩ := hx
    obtain ⟨tr, htr, hmap⟩ := f1_reachesBy_trace hreach
    obtain ⟨tr', hp'⟩ := f1_fault_trace hF hc hpair0 htr
    obtain ⟨u', hreach'⟩ := f1_trace_reachesBy hp'.trace_right
    have hallow : ∀ st ∈ emitted CEv.emit es, F1Allowed (M.decl p_fault) 0 st :=
      (f1_class hF.cases hF.entry hF.outside hc hu0 hreach).2.2
    rw [← hmap] at hallow
    have hevs'eq : AB.readRun (M.start p_fault) [] (emitted CEv.emit (tr'.map Prod.fst)) =
        (AB.readRun (M.start p_fault) [] (emitted CEv.emit es)).filter f1NotFaultEv := by
      rw [← hmap]
      exact f1_readRun_faultfree hp' hallow (M.start p_fault)
    refine ⟨Execution.ofList (AB.readRun (M.start p_fault) []
        (emitted CEv.emit (tr'.map Prod.fst))) (M.initDom p_fault) (durableOfText p_fault),
      ⟨tr'.map Prod.fst, u', hreach', rfl⟩, ?_, ?_, ?_⟩
    · intro i l vv hev
      have hmem : Ev.fault l vv ∈ AB.readRun (M.start p_fault) []
          (emitted CEv.emit (tr'.map Prod.fst)) :=
        List.mem_of_getElem? hev
      rw [hevs'eq] at hmem
      obtain ⟨-, hnot⟩ := List.mem_filter.mp hmem
      simp only [f1NotFaultEv, Bool.false_eq_true] at hnot
    · rw [lastDetection_none]
      show (Execution.ofList (AB.readRun (M.start p_fault) []
          (emitted CEv.emit (tr'.map Prod.fst))) (M.initDom p_fault)
          (durableOfText p_fault)).envUpTo (M.decl p_fault).outside none =
        (Execution.ofList (AB.readRun (M.start p_fault) []
          (emitted CEv.emit es)) (M.initDom p_fault)
          (durableOfText p_fault)).envUpTo (M.decl p_fault).outside none
      rw [f1_envUpTo_ofList, f1_envUpTo_ofList, hevs'eq]
      apply f1_filterMap_filter
      intro e he
      obtain ⟨l, vv, rfl⟩ := f1NotFaultEv_false he
      exact f1EnvEv_fault _ l vv
    · intro c esx esy hbd hti
      obtain ⟨is, hpw, hmem, hmapx⟩ := hbd
      have htw_all : ∀ l : List Nat,
          l.takeWhile (fun i => !(Execution.ofList (AB.readRun (M.start p_fault) []
            (emitted CEv.emit es)) (M.initDom p_fault)
            (durableOfText p_fault)).detects none i) = l := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.takeWhile_cons_of_pos (by rw [detects_none _ a]; rfl), ih]
      rw [htw_all is] at hmapx
      have hesx : esx = threadSurvEvs (AB.readRun (M.start p_fault) []
          (emitted CEv.emit es)) c :=
        threadIs_ofList_iff.mp ⟨is, hpw, hmem, hmapx⟩
      have hesy : esy = threadSurvEvs (AB.readRun (M.start p_fault) []
          (emitted CEv.emit (tr'.map Prod.fst))) c :=
        threadIs_ofList_iff.mp hti
      have heq : esx = esy := by
        rw [hesx, hesy, hevs'eq, f1_threadSurv_filter_fault]
      subst heq
      exact ⟨List.prefix_refl _, fun _ => rfl⟩

/-- Determinism over A for `p_det`: two runs whose inputs agree up to renaming have
    prefix-related courses in every start (their courses are read off their input
    views by the forced send/tick pattern), and equal courses when both runs are
    complete without a crash (then neither run acted, as none ends). -/
theorem k3m1_p_det_deterministic {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_det h) (hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsA p_det h) (M.decl p_det).outside := by
  have h3mem : 3 ∈ M.rowsOf p_det := by
    rw [pDet_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  have h7mem : 7 ∈ M.rowsOf p_det := by
    rw [pDet_rowsOf hE]
    exact List.mem_cons_self
  have hf : h.faults = false := (f1_rowsHold_faultfree hrows.1 h3mem h7mem).1
  have hF : F1Facts (M.code p_det) (M.decl p_det) 1 0 :=
    f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1
  have hu0 : F1Inv (M.decl p_det) 1 (M.init p_det) :=
    f1Inv_init hF.entry pDet_domains pDet_text.2.2.2.2
  have hout : ∀ c, (M.decl p_det).outside c = false := pDet_declFacts.1
  have hpcinit : ((M.init p_det).ctl 0).pc = 1 := by
    show (Ctl.init (M.code p_det) 0).pc = 1
    simp only [Ctl.init, hF.entry]
  have hnoend_of_forms : ∀ {evs : List Ev}, (∀ e ∈ evs, F1EvForm2' (M.decl p_det) 0 e) →
      ∀ e ∈ evs, ∀ c, e ≠ .endCtx c := by
    intro evs hforms e he c hcontra
    subst hcontra
    rcases hforms _ he with h | ⟨d, h⟩ | ⟨cell, w, h⟩ | ⟨m, h, -, -⟩ | h | ⟨l, h⟩ |
      ⟨pc, nn, cell, w, sc, ds, h⟩ | ⟨cell, w, h⟩ <;> cases h
  classical
  have hview_of_incourse : ∀ {n : Nat} {x : Execution} {evsy : List Ev} {isy : List Nat}
      (hpwy : isy.Pairwise (· < ·))
      (hmemy : ∀ i, i ∈ isy ↔ x.InCourse (M.decl p_det).outside 0 n i)
      (hxev : ∀ i e, x.event i = some e → e ∈ evsy)
      (hnoendy : ∀ e ∈ evsy, ∀ c, e ≠ .endCtx c),
      x.InputViewIn (M.decl p_det).outside 0 n
        (isy.map (fun i => if x.InputAt (M.decl p_det).outside i then
          (x.event i).map Ev.untimed else none)) := by
    intro n x evsy isy hpwy hmemy hxev hnoendy
    refine ⟨isy, hpwy, ?_, rfl⟩
    intro i
    constructor
    · intro hi
      have h1 := (hmemy i).mp hi
      exact ⟨h1.1, Or.inl h1⟩
    · intro hi
      obtain ⟨h1, h2 | h2⟩ := hi
      · exact (hmemy i).mpr h2
      · exact (hmemy i).mpr ⟨h1, fun j _ _ hje => by
          have hmem2 : Ev.endCtx 0 ∈ evsy := hxev j _ hje
          exact hnoendy _ hmem2 0 rfl⟩
  have hempty_of_complete : ∀ {n : Nat} {x : Execution} {evsy : List Ev} {isy : List Nat} {esy : List Ev},
      x.Complete (M.decl p_det).outside →
      (∀ i, i ∈ isy ↔ x.InCourse (M.decl p_det).outside 0 n i) →
      (∀ e ∈ evsy, F1EvForm2' (M.decl p_det) 0 e) →
      (∀ i e, x.event i = some e → e ∈ evsy) →
      esy = isy.map (fun i => ((x.event i).map Ev.untimed).getD .crash) → esy = [] := by
    intro n x evsy isy esy hcompl hmem hforms hxev hesy
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, i ∈ isy := by
      cases isy with
      | nil =>
        rw [List.map_nil] at hesy
        exact absurd hesy hne
      | cons i is' => exact ⟨i, List.mem_cons_self⟩
    obtain ⟨⟨e, hev, hctx, hof, -, -⟩, -⟩ := (hmem i).mp hi
    have hctx0 : e.ctx = 0 := by
      rcases hctx with h1 | h1
      · exact h1
      · rw [hout] at h1
        cases h1.1
    have hcomplete := hcompl 0 (hout 0) ⟨i, e, hev, hctx0, hof⟩
    rcases hcomplete with ⟨i2, hi2⟩
    rcases hi2 with h2 | ⟨c0, hs, h2⟩
    · have hmem2 : Ev.endCtx 0 ∈ evsy := hxev i2 _ h2
      exact (hnoend_of_forms hforms) _ hmem2 0 rfl
    · have hmem2 : Ev.preempt c0 0 hs ∈ evsy := hxev i2 _ h2
      rcases hforms _ hmem2 with h | ⟨d, h⟩ | ⟨cell, w, h⟩ | ⟨m, h, -, -⟩ | h |
        ⟨l, h⟩ | ⟨pc, nn, cell, w, sc, ds, h⟩ | ⟨cell, w, h⟩ <;> cases h
  have hempty_of_ctx : ∀ {n : Nat} {x : Execution} {evsy : List Ev} {c : Nat} {esy : List Ev}
      {is : List Nat}, c ≠ 0 →
      (∀ i, i ∈ is ↔ x.InCourse (M.decl p_det).outside c n i) →
      (∀ e ∈ evsy, F1EvForm2' (M.decl p_det) 0 e) →
      (∀ i e, x.event i = some e → e ∈ evsy) →
      is.map (fun i => (x.event i).map Ev.untimed) = esy.map some → esy = [] := by
    intro n x evsy c esy is hc0 hmem hforms hxev hmap
    cases is with
    | nil =>
      rw [List.map_nil] at hmap
      exact List.map_eq_nil_iff.mp hmap.symm
    | cons i is' =>
      obtain ⟨⟨e, hev, hctx, -, -, -⟩, -⟩ := (hmem i).mp List.mem_cons_self
      have hctx0 : e.ctx = c := by
        rcases hctx with h1 | h1
        · exact h1
        · rw [hout] at h1
          cases h1.1
      have hmemE : e ∈ evsy := hxev i e hev
      rcases hforms e hmemE with h | ⟨d, h⟩ | ⟨cell, w, h⟩ | ⟨m, h, -, -⟩ | h |
        ⟨l, h⟩ | ⟨pc, nn, cell, w, sc, ds, h⟩ | ⟨cell, w, h⟩ <;>
        rw [h] at hctx0 <;> simp only [Ev.ctx] at hctx0 <;> exact absurd hctx0.symm hc0
  have hes_of_map : ∀ {evsy : List Ev} {isy : List Nat} {esy : List Ev},
      isy.map (fun i => (evsy[i]?).map Ev.untimed) = esy.map some →
      esy = isy.map (fun i => ((evsy[i]?).map Ev.untimed).getD .crash) := by
    intro evsy isy esy hmap
    have h2 : isy.map (fun i => ((evsy[i]?).map Ev.untimed).getD .crash) =
        (isy.map (fun i => (evsy[i]?).map Ev.untimed)).map (fun o => o.getD .crash) := by
      rw [List.map_map]
      rfl
    rw [h2, hmap]
    simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id']
  intro x y hx hy n hInput
  obtain ⟨θ, hinj, hagree⟩ := hInput
  obtain ⟨esx, ux, hreachx, rfl⟩ := hx
  obtain ⟨esy, uy, hreachy, rfl⟩ := hy
  obtain ⟨trx, htrx, hmapx⟩ := f1_reachesBy_trace hreachx
  obtain ⟨try_, htry, hmapy⟩ := f1_reachesBy_trace hreachy
  obtain ⟨-, hformsx, hpatx⟩ := f1_evs_forms_pat hF hc hf (M.start p_det) hu0 htrx
  obtain ⟨-, hformy, hpaty⟩ := f1_evs_forms_pat hF hc hf (M.start p_det) hu0 htry
  rw [hmapx] at hformsx hpatx
  rw [hmapy] at hformy hpaty
  rw [hpcinit] at hpatx hpaty
  simp only [↓reduceIte] at hpatx hpaty
  have hnoendx := hnoend_of_forms hformsx
  have hnoendy := hnoend_of_forms hformy
  refine ⟨θ, ⟨hinj, hagree⟩, ?_⟩
  intro c es es' hcx hcy
  obtain ⟨isx, hpwx, hmemx, hmapx2⟩ := hcx
  obtain ⟨isy, hpwy, hmemy, hmapy2⟩ := hcy
  have hxevx : ∀ i e, (Execution.ofList (AB.readRun (M.start p_det) []
      (emitted CEv.emit esx)) (M.initDom p_det) (durableOfText p_det)).event i =
      some e → e ∈ AB.readRun (M.start p_det) [] (emitted CEv.emit esx) :=
    fun i e hev => List.mem_of_getElem? hev
  have hxevy : ∀ i e, (Execution.ofList (AB.readRun (M.start p_det) []
      (emitted CEv.emit esy)) (M.initDom p_det) (durableOfText p_det)).event i =
      some e → e ∈ AB.readRun (M.start p_det) [] (emitted CEv.emit esy) :=
    fun i e hev => List.mem_of_getElem? hev
  by_cases hc0 : c = 0
  · subst hc0
    have hesx : es = f1SegCourse 0 n
        (AB.readRun (M.start p_det) [] (emitted CEv.emit esx)) :=
      (f1_courseIn_iff hout hnoendx).mp ⟨isx, hpwx, hmemx, hmapx2⟩
    have hesy : es' = f1SegCourse 0 n
        (AB.readRun (M.start p_det) [] (emitted CEv.emit esy)) :=
      (f1_courseIn_iff hout hnoendy).mp ⟨isy, hpwy, hmemy, hmapy2⟩
    have hviewx := hview_of_incourse (x := Execution.ofList
      (AB.readRun (M.start p_det) [] (emitted CEv.emit esx)) (M.initDom p_det)
      (durableOfText p_det)) hpwx hmemx hxevx hnoendx
    have hviewy := hview_of_incourse (x := Execution.ofList
      (AB.readRun (M.start p_det) [] (emitted CEv.emit esy)) (M.initDom p_det)
      (durableOfText p_det)) hpwy hmemy hxevy hnoendy
    have hviewx_eq := f1_course_view hout hnoendx hformsx ⟨isx, hpwx, hmemx, hmapx2⟩ hviewx
    have hviewy_eq := f1_course_view hout hnoendy hformy ⟨isy, hpwy, hmemy, hmapy2⟩ hviewy
    have hpref := hagree 0 _ _ hviewx hviewy
    rw [hviewx_eq, hviewy_eq] at hpref
    have hsegx := f1_segCourse_patpref (phase := 0) (seg := n) _ hformsx hpatx
    have hsegy := f1_segCourse_patpref (phase := 0) (seg := n) _ hformy hpaty
    rw [← hesx] at hsegx
    rw [← hesy] at hsegy
    have hes_eq := f1_course_eq hsegx.1 hsegx.2 rfl
    have hes'_eq := f1_course_eq hsegy.1 hsegy.2 rfl
    have hrenVs : ∀ o ∈ es.map f1Inp, Option.map (Ev.renamed θ) o = o := by
      intro o ho
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
      rcases hsegx.2 e he with rfl | rfl | ⟨c, m, rfl⟩ <;> rfl
    have hrenVs' : ∀ o ∈ es'.map f1Inp, Option.map (Ev.renamed θ) o = o := by
      intro o ho
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
      rcases hsegy.2 e he with rfl | rfl | ⟨c, m, rfl⟩ <;> rfl
    have hrenmap : es.map (Ev.renamed θ) = es :=
      (List.map_congr_left (fun e he => by
        rcases hsegx.2 e he with rfl | rfl | ⟨c, m, rfl⟩ <;> rfl)).trans (List.map_id' es)
    have hrenmap' : es'.map (Ev.renamed θ) = es' :=
      (List.map_congr_left (fun e he => by
        rcases hsegy.2 e he with rfl | rfl | ⟨c, m, rfl⟩ <;> rfl)).trans (List.map_id' es')
    have hrenVsMap : (es.map f1Inp).map (Option.map (Ev.renamed θ)) = es.map f1Inp :=
      (List.map_congr_left hrenVs).trans (List.map_id' _)
    have hrenVsMap' : (es'.map f1Inp).map (Option.map (Ev.renamed θ)) = es'.map f1Inp :=
      (List.map_congr_left hrenVs').trans (List.map_id' _)
    rw [hrenVsMap, hrenVsMap'] at hpref
    refine ⟨?_, ?_⟩
    · rw [hrenmap, hrenmap', hes_eq, hes'_eq]
      rcases hpref with h | h
      · exact f1CourseOfView_prefix _ h
      · exact List.IsPrefix.symm (f1CourseOfView_prefix _ h)
    · intro hcomplx hcomply _ _
      have hes0 : es = [] :=
        hempty_of_complete hcomplx hmemx hformsx hxevx (hes_of_map hmapx2)
      have hes'0 : es' = [] :=
        hempty_of_complete hcomply hmemy hformy hxevy (hes_of_map hmapy2)
      rw [hrenmap, hrenmap', hes0, hes'0]
  · have hes0 : es = [] := hempty_of_ctx hc0 hmemx hformsx hxevx hmapx2
    have hes'0 : es' = [] := hempty_of_ctx hc0 hmemy hformy hxevy hmapy2
    rw [hes0, hes'0]
    exact ⟨Or.inl (List.prefix_refl _), fun _ _ _ _ => rfl⟩

end Gabbro.Core.Goal.M1.FamA

