module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.ProbB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Probabilistically paired histories over machine A for the F1 family (assignment K3-W1a):
  paired adversary histories in which a step may also be a wait, with the observation
  correspondence along them.  Histories, unlike traces, may contain waits.
-/

/-- Two histories are probabilistically paired when their states are paired throughout
    and every step or wait corresponds. -/
inductive F1PairHistProb (code : Code) (decl : Decl) (h : Hw) (K ℓ : Nat) :
    CSys → CSys → List Choice → List Choice → Prop where
  | nil {u v : CSys} (hp : F1Pair (F1ZeroMsg ℓ) decl K u v) :
      F1PairHistProb code decl h K ℓ u v [] []
  | cons {u v : CSys} {e e' : Option CEv} {w w' : CSys} {tr tr' : List Choice}
      (hp : F1Pair (F1ZeroMsg ℓ) decl K u v)
      (hs : CStepOrWait code decl h u e w) (hs' : CStepOrWait code decl h v e' w')
      (he : F1ProbEvCorrOpt ℓ e e') (hp' : F1Pair (F1ZeroMsg ℓ) decl K w w')
      (ht : F1PairHistProb code decl h K ℓ w w' tr tr') :
      F1PairHistProb code decl h K ℓ u v ((e, w) :: tr) ((e', w') :: tr')

/-- Appending probabilistically paired histories. -/
theorem F1PairHistProb.append {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List Choice}
    (h1 : F1PairHistProb code decl h K ℓ u v tr tr') {suf suf' : List Choice}
    (h2 : F1PairHistProb code decl h K ℓ (F1EndState u tr) (F1EndState v tr') suf suf') :
    F1PairHistProb code decl h K ℓ u v (tr ++ suf) (tr' ++ suf') := by
  induction h1 with
  | nil => exact h2
  | cons hp hs hs' he hp' _ ih => exact F1PairHistProb.cons hp hs hs' he hp' (ih h2)

/-- Probabilistic pairing of end states of paired histories. -/
theorem F1PairHistProb.end_pair {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List Choice}
    (hp : F1PairHistProb code decl h K ℓ u v tr tr') :
    F1Pair (F1ZeroMsg ℓ) decl K (F1EndState u tr) (F1EndState v tr') := by
  induction hp with
  | nil hp0 => exact hp0
  | cons _ _ _ _ _ _ ih => exact ih

/-- Probabilistically paired histories have the same length. -/
theorem F1PairHistProb.length_eq {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List Choice}
    (hp : F1PairHistProb code decl h K ℓ u v tr tr') : tr.length = tr'.length := by
  induction hp with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

/-- Taking prefixes of probabilistically paired histories. -/
theorem F1PairHistProb.take {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List Choice}
    (hp : F1PairHistProb code decl h K ℓ u v tr tr') (j : Nat) :
    F1PairHistProb code decl h K ℓ u v (tr.take j) (tr'.take j) := by
  induction hp generalizing j with
  | nil hp0 =>
    cases j with
    | zero => exact F1PairHistProb.nil hp0
    | succ j => exact F1PairHistProb.nil hp0
  | cons hp0 hs hs' he hp' _ ih =>
    cases j with
    | zero => exact F1PairHistProb.nil hp0
    | succ j => exact F1PairHistProb.cons hp0 hs hs' he hp' (ih j)

/-- Reading probabilistically paired histories gives corresponding events. -/
theorem f1_readRun_corrProbHist {code : Code} {decl : Decl} {K Ls Ch ℓ : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List Choice}
    (hp : F1PairHistProb code decl h K ℓ u v tr tr') :
    ∀ (σ σ' : State) (evs evs' : List Ev), F1ProbEvCorrList ℓ evs evs' →
      F1ProbEvCorrList ℓ (AB.readRun σ evs (emitted CEv.emit (tr.map Prod.fst)))
        (AB.readRun σ' evs' (emitted CEv.emit (tr'.map Prod.fst))) := by
  induction hp with
  | nil hp0 =>
    intro σ σ' evs evs' hcorr
    exact hcorr
  | cons hp0 hs hs' he hp' _ ih =>
    intro σ σ' evs evs' hcorr
    rcases hs with hstep | ⟨hea, hwa⟩ <;> rcases hs' with hstep' | ⟨hea', hwa'⟩
    · have hform := (cstep_f1_class hF.cases hF.entry hF.outside hc hp0.1 hstep).2.1
      have hallowE := fun r hr => f1_allowed_emit hform r hr
      have hcorrE := f1_emit_corrProb_elem (code := code) hform he
      simp only [emitted, List.map_cons, List.flatMap_cons]
      rw [f1_readRun_append hallowE, f1_readRun_append (by
        intro r hr
        obtain ⟨s, hs1, hcorr1⟩ := f1_probStepCorrList_mem hcorrE hr
        exact f1_allowed_probStepCorr (hallowE s hs1) hcorr1)]
      apply ih
      apply F1ProbEvCorrList.append hcorr
      exact f1_readRun_corrProb_list hallowE hcorrE σ σ' [] [] F1ProbEvCorrList.nil
    · subst hea'
      subst hwa'
      rcases he with ⟨c, m, mv, -, he2, -, -, -, -⟩ | ⟨he1, -⟩
      · cases he2
      · cases he1
        cases hstep
    · subst hea
      subst hwa
      rcases he with ⟨c, m, mv, he1, -, -, -, -, -⟩ | ⟨he1, -⟩
      · cases he1
      · cases he1
        cases hstep'
    · subst hea
      subst hwa
      subst hea'
      subst hwa'
      simp only [emitted, List.map_cons, List.flatMap_cons, CEv.emit, List.nil_append]
      exact ih σ σ' evs evs' hcorr

/-- Every emitted step of a probabilistically paired history is allowed. -/
theorem F1PairHistProb.emitted_allowed {code : Code} {decl : Decl} {K Ls Ch ℓ : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List Choice}
    (hp : F1PairHistProb code decl h K ℓ u v tr tr') :
    (∀ st ∈ emitted CEv.emit (tr.map Prod.fst), F1Allowed decl Ls Ch st) ∧
      ∀ st ∈ emitted CEv.emit (tr'.map Prod.fst), F1Allowed decl Ls Ch st := by
  induction hp with
  | nil =>
    constructor <;> intro st hst <;> cases hst
  | cons hp0 hs hs' he hp' _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rcases hs with hstep | ⟨hea, hwa⟩ <;> rcases hs' with hstep' | ⟨hea', hwa'⟩
    · have hform := (cstep_f1_class hF.cases hF.entry hF.outside hc hp0.1 hstep).2.1
      have hcorrE := f1_emit_corrProb_elem (code := code) hform he
      constructor
      · intro st hst
        simp only [emitted, List.map_cons, List.flatMap_cons, List.mem_append] at hst
        rcases hst with hst | hst
        · exact f1_allowed_emit hform st hst
        · exact ih1 st hst
      · intro st hst
        simp only [emitted, List.map_cons, List.flatMap_cons, List.mem_append] at hst
        rcases hst with hst | hst
        · obtain ⟨s, hs1, hcorr1⟩ := f1_probStepCorrList_mem hcorrE hst
          exact f1_allowed_probStepCorr (f1_allowed_emit hform s hs1) hcorr1
        · exact ih2 st hst
    · subst hea'
      subst hwa'
      rcases he with ⟨c, m, mv, -, he2, -, -, -, -⟩ | ⟨he1, -⟩
      · cases he2
      · cases he1
        cases hstep
    · subst hea
      subst hwa
      rcases he with ⟨c, m, mv, he1, -, -, -, -, -⟩ | ⟨he1, -⟩
      · cases he1
      · cases he1
        cases hstep'
    · subst hea
      subst hwa
      subst hea'
      subst hwa'
      constructor
      · intro st hst
        simp only [emitted, List.map_cons, List.flatMap_cons, CEv.emit, List.nil_append] at hst
        exact ih1 st hst
      · intro st hst
        simp only [emitted, List.map_cons, List.flatMap_cons, CEv.emit, List.nil_append] at hst
        exact ih2 st hst

/-- The shared timing cells along probabilistically paired histories agree. -/
theorem f1_sharedSeen_corrProbHist {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List Choice}
    (hp : F1PairHistProb code decl h K ℓ u v tr tr') : sharedSeen h tr' = sharedSeen h tr := by
  have hmap : tr'.map (fun p => (sharedView h p.2, h.wall p.2.wallTimeline)) =
      tr.map (fun p => (sharedView h p.2, h.wall p.2.wallTimeline)) := by
    induction hp with
    | nil => rfl
    | cons _ _ _ _ hp' _ ih =>
      simp only [CSys.wallTimeline] at ih
      simp only [List.map_cons, ih, CSys.wallTimeline, hp'.2.2.2.2.1]
      congr 1
      apply Prod.ext
      · funext cell
        simp only [sharedView, hp'.2.2.2.1]
      · rfl
  simp only [sharedSeen, hmap]

/-- The enabled changes along probabilistically paired histories agree. -/
theorem f1_enabledChanges_corrProbHist {code : Code} {decl : Decl} {K Ls Ch ℓ : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List Choice}
    (hp : F1PairHistProb code decl h K ℓ u v tr tr') :
    enabledChanges code decl h u ℓ tr = enabledChanges code decl h v ℓ tr' := by
  have hseen : enabledSeen code decl h u ℓ tr = enabledSeen code decl h v ℓ tr' := by
    simp only [enabledSeen, F1PairHistProb.length_eq hp]
    apply f1Prob_map_congr
    intro j _
    have hpair : F1Pair (F1ZeroMsg ℓ) decl K (lastState u (tr.take j)) (lastState v (tr'.take j)) := by
      rw [f1_lastState_endState, f1_lastState_endState]
      exact F1PairHistProb.end_pair (hp.take j)
    refine Prod.ext ?_ ?_
    · funext c
      apply propext
      constructor
      · intro h1
        exact (f1_enabled_iff_zero hF hc hpair.2.1).mpr ((f1_enabled_iff_zero hF hc hpair.1).mp h1)
      · intro h1
        exact (f1_enabled_iff_zero hF hc hpair.1).mpr ((f1_enabled_iff_zero hF hc hpair.2.1).mp h1)
    · simp only [obsTimeA, CSys.wallTimeline, hpair.2.2.2.2.1]
  simp only [enabledChanges, hseen]

/-- Along a trace of the F1 family the emitted steps are allowed, the read events have
    the literal forms, and the send/tick pattern holds with the phase of the address
    context `0` stands at. -/
theorem f1_evs_forms_pat {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (σ0 : State) :
    ∀ {u : CSys} {tr : List (Option CEv × CSys)}, F1Inv decl K u →
      Trace (CStep code decl h) u tr →
      (∀ st ∈ emitted CEv.emit (tr.map Prod.fst), F1Allowed decl Ls Ch st) ∧
      (∀ e ∈ AB.readRun σ0 [] (emitted CEv.emit (tr.map Prod.fst)), F1EvForm2' decl Ls Ch e) ∧
      f1EvsPat (if (u.ctl 0).pc = K then 0 else 2)
        (AB.readRun σ0 [] (emitted CEv.emit (tr.map Prod.fst))) := by
  intro u tr hu htr
  revert hu
  induction htr with
  | nil s =>
    intro hu
    refine ⟨?_, ?_, ?_⟩
    · intro st hst
      simp only [emitted, List.map_nil, List.flatMap_nil, List.not_mem_nil] at hst
    · intro e he
      simp only [emitted, List.map_nil, List.flatMap_nil, AB.readRun, List.not_mem_nil] at he
    · exact True.intro
  | cons hs htr ih =>
    rename_i s0 w0 e0 tr0
    intro hu
    obtain ⟨hinvw, hevform, hemit⟩ :=
      cstep_f1_class hF.cases hF.entry hF.outside hc hu hs
    obtain ⟨ihallow, ihforms, ihpat⟩ := ih hinvw
    have hemith : ∀ st ∈ emitted CEv.emit (List.map Prod.fst ((e0, w0) :: tr0)),
        F1Allowed decl Ls Ch st := by
      intro st hst
      simp only [List.map_cons, emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hst | hst
      · exact hemit st hst
      · exact ihallow st hst
    have hevseq : AB.readRun σ0 [] (emitted CEv.emit (List.map Prod.fst ((e0, w0) :: tr0))) =
        (CEv.emit e0).map f1ReadEv ++ AB.readRun σ0 [] (emitted CEv.emit (tr0.map Prod.fst)) := by
      have hcons : emitted CEv.emit (List.map Prod.fst ((e0, w0) :: tr0)) =
          CEv.emit e0 ++ emitted CEv.emit (tr0.map Prod.fst) := rfl
      have hemith2 : ∀ st ∈ CEv.emit e0 ++ emitted CEv.emit (tr0.map Prod.fst),
          F1Allowed decl Ls Ch st := by
        intro st hst
        rw [← hcons] at hst
        exact hemith st hst
      rw [hcons, f1_readRun_map hemith2 σ0 [], f1_readRun_map ihallow σ0 []]
      simp only [List.map_append, List.nil_append]
    have hformstail : ∀ e ∈ AB.readRun σ0 [] (emitted CEv.emit (tr0.map Prod.fst)),
        F1EvForm2' decl Ls Ch e := ihforms
    have hpcw_send : ∀ d cell w, e0 =
        some (.act 0 (some (.send 0 ⟨0, Ls, 0⟩ Ch false none)) true d cell w false) →
        (w0.ctl 0).pc = K + 1 := by
      intro d cell w hev
      cases hs with
      | act _ _ hstarted _ hinstr hexec =>
        have hc0 := f1_ctx_eq_zero hu hstarted
        subst hc0
        obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := hF.cases _ _ hinstr
        · cases hexec
          obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hu.2.2.2 0 0
          have haj := ctl_atJoin_fields hctl0 code
          simp only [upd, ↓reduceIte]
          show ((s0.ctl 0).atJoin code).pc + 1 = K + 1
          rw [haj.1, hpc]
        · cases hexec
          simp only [Option.some.injEq, CEv.act.injEq] at hev
          obtain ⟨-, hcontra, -, -, -, -, -⟩ := hev
          cases hcontra
      | env _ => simp only [Option.some.injEq, reduceCtorEq] at hev
      | spec _ _ _ _ _ _ _ => simp only [Option.some.injEq, reduceCtorEq] at hev
      | noise _ => simp only [Option.some.injEq, reduceCtorEq] at hev
      | glitch _ _ _ _ _ => simp only [Option.some.injEq, reduceCtorEq] at hev
    have hpcw_jump : ∀ d cell w, e0 =
        some (.act 0 none false d cell w false) → (w0.ctl 0).pc = K := by
      intro d cell w hev
      cases hs with
      | act _ _ hstarted _ hinstr hexec =>
        have hc0 := f1_ctx_eq_zero hu hstarted
        subst hc0
        obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := hF.cases _ _ hinstr
        · cases hexec
          simp only [Option.some.injEq, CEv.act.injEq] at hev
          obtain ⟨-, hcontra, -, -, -, -, -⟩ := hev
          cases hcontra
        · cases hexec
          simp only [upd, ↓reduceIte]
      | env _ => simp only [Option.some.injEq, reduceCtorEq] at hev
      | spec _ _ _ _ _ _ _ => simp only [Option.some.injEq, reduceCtorEq] at hev
      | noise _ => simp only [Option.some.injEq, reduceCtorEq] at hev
      | glitch _ _ _ _ _ => simp only [Option.some.injEq, reduceCtorEq] at hev
    rcases hevform with (⟨d, cell, w, rfl, hpcu⟩ | ⟨d, cell, w, rfl, hpcu⟩ |
      ⟨m, rfl, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, vv, rfl, -, hftrue⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩)
    · -- send act
      have hpcw : (w0.ctl 0).pc = K + 1 := hpcw_send d cell w rfl
      rw [hpcw] at ihpat
      simp only [show ¬ (K + 1 = K) by omega, ↓reduceIte, ite_false] at ihpat
      have hhead : (CEv.emit (some (.act 0 (some (.send 0 ⟨0, Ls, 0⟩ Ch false none)) true d cell w
          false))).map f1ReadEv =
          [.send 0 ⟨0, Ls, 0⟩ Ch false none, .tick 0 d false, .touch 0 cell w] := rfl
      refine ⟨hemith, ?_, ?_⟩
      · intro e he
        rw [hevseq, hhead] at he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (rfl | rfl | rfl) | he
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨d, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
        · exact hformstail e he
      · rw [hevseq, hhead, if_pos hpcu]
        simp only [List.cons_append, List.nil_append, f1EvsPat]
        exact ⟨True.intro, Or.inl ⟨True.intro, ihpat⟩⟩
    · -- jump act
      have hpcw : (w0.ctl 0).pc = K := hpcw_jump d cell w rfl
      rw [hpcw] at ihpat
      simp only [↓reduceIte] at ihpat
      have hhead : (CEv.emit (some (.act 0 none false d cell w false))).map f1ReadEv =
          [.tick 0 d false, .touch 0 cell w] := rfl
      refine ⟨hemith, ?_, ?_⟩
      · intro e he
        rw [hevseq, hhead] at he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (rfl | rfl) | he
        · exact Or.inr (Or.inl ⟨d, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
        · exact hformstail e he
      · rw [hevseq, hhead, if_neg (show ¬ ((s0.ctl 0).pc = K) by rw [hpcu]; omega)]
        simp only [List.cons_append, List.nil_append, f1EvsPat]
        exact Or.inr ⟨True.intro, ihpat⟩
    · -- receive
      have hpcw : (w0.ctl 0).pc = (s0.ctl 0).pc := by
        cases hs with
        | env _ => rfl
      rw [hpcw] at ihpat
      have hhead : (CEv.emit (some (.env (.recv 0 m)))).map f1ReadEv =
          [.recv 0 (AB.toMessage m)] := rfl
      refine ⟨hemith, ?_, ?_⟩
      · intro e he
        rw [hevseq, hhead] at he
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at he
        rcases he with rfl | he
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
        · exact hformstail e he
      · rw [hevseq, hhead]
        simp only [List.cons_append, List.nil_append, f1EvsPat]
        exact ihpat
    · -- crash
      have hpcw : (w0.ctl 0).pc = K := by
        cases hs with
        | env _ =>
          show (Ctl.init code 0).pc = K
          simp only [Ctl.init, hF.entry]
      rw [hpcw] at ihpat
      simp only [↓reduceIte] at ihpat
      have hhead : (CEv.emit (some (.env .crash))).map f1ReadEv = [.crash] := rfl
      refine ⟨hemith, ?_, ?_⟩
      · intro e he
        rw [hevseq, hhead] at he
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at he
        rcases he with rfl | he
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact hformstail e he
      · rw [hevseq, hhead]
        simp only [List.cons_append, List.nil_append, f1EvsPat]
        exact ihpat
    · -- write-back
      have hpcw : (w0.ctl 0).pc = (s0.ctl 0).pc := by
        cases hs with
        | env _ => rfl
      rw [hpcw] at ihpat
      have hhead : (CEv.emit (some (.env (.writeBack l)))).map f1ReadEv = [.writeBack l] := rfl
      refine ⟨hemith, ?_, ?_⟩
      · intro e he
        rw [hevseq, hhead] at he
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at he
        rcases he with rfl | he
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
        · exact hformstail e he
      · rw [hevseq, hhead]
        simp only [List.cons_append, List.nil_append, f1EvsPat]
        exact ihpat
    · -- memory fault: only on faulting hardware
      have hcontra : (false : Bool) = true := hf.symm.trans hftrue
      cases hcontra
    · -- transient run
      have hpcw : (w0.ctl 0).pc = (s0.ctl 0).pc := by
        cases hs with
        | spec _ _ _ _ _ _ _ => rfl
      rw [hpcw] at ihpat
      have hhead : (CEv.emit (some (.spec 0 pc n cell w sc ds))).map f1ReadEv =
          [.spec 0 pc n cell w sc ds] := rfl
      refine ⟨hemith, ?_, ?_⟩
      · intro e he
        rw [hevseq, hhead] at he
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at he
        rcases he with rfl | he
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨pc, n, cell, w, sc, ds, rfl⟩))))))
        · exact hformstail e he
      · rw [hevseq, hhead]
        simp only [List.cons_append, List.nil_append, f1EvsPat]
        exact ihpat
    · -- noise
      have hpcw : (w0.ctl 0).pc = (s0.ctl 0).pc := by
        cases hs with
        | noise _ => rfl
      rw [hpcw] at ihpat
      have hhead : (CEv.emit (some (.noise cell w))).map f1ReadEv = [.noise cell w] := rfl
      refine ⟨hemith, ?_, ?_⟩
      · intro e he
        rw [hevseq, hhead] at he
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at he
        rcases he with rfl | he
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩))))))
        · exact hformstail e he
      · rw [hevseq, hhead]
        simp only [List.cons_append, List.nil_append, f1EvsPat]
        exact ihpat

theorem f1_empty_of_complete : ∀ {decl : Decl} {n : Nat} {x : Execution} {evsy : List Ev} {isy : List Nat} {esy : List Ev}
    (hout : ∀ c, decl.outside c = false),
    x.Complete decl.outside →
    (∀ i, i ∈ isy ↔ x.InCourse decl.outside 0 n i) →
    (∀ e ∈ evsy, F1EvForm2' decl 0 0 e) →
    (∀ e ∈ evsy, ∀ c shp, e ≠ .endCtx c shp) →
    (∀ i e, x.event i = some e → e ∈ evsy) →
    esy = isy.map (fun i => ((x.event i).map Ev.untimed).getD .crash) → esy = [] := by
  intro decl n x evsy isy esy hout hcompl hmem hforms hnoend hxev hesy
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
  rcases hi2 with ⟨shp, h2⟩ | ⟨c0, hs, shp, h2⟩
  · have hmem2 : Ev.endCtx 0 shp ∈ evsy := hxev i2 _ h2
    exact hnoend _ hmem2 0 shp rfl
  · have hmem2 : Ev.preempt c0 0 hs shp ∈ evsy := hxev i2 _ h2
    rcases hforms _ hmem2 with h | ⟨d, h⟩ | ⟨cell, w, h⟩ | ⟨m, h, -, -⟩ | h |
      ⟨l, h⟩ | ⟨pc, nn, cell, w, sc, ds, h⟩ | ⟨cell, w, h⟩ <;> cases h
theorem f1_empty_of_ctx : ∀ {decl : Decl} {n : Nat} {x : Execution} {evsy : List Ev} {c : Nat} {esy : List Ev}
    {is : List Nat} (hout : ∀ c, decl.outside c = false), c ≠ 0 →
    (∀ i, i ∈ is ↔ x.InCourse decl.outside c n i) →
    (∀ e ∈ evsy, F1EvForm2' decl 0 0 e) →
    (∀ i e, x.event i = some e → e ∈ evsy) →
    is.map (fun i => (x.event i).map Ev.untimed) = esy.map some → esy = [] := by
  intro decl n x evsy c esy is hout hc0 hmem hforms hxev hmap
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
end Gabbro.Core.Goal.M1.FamA
