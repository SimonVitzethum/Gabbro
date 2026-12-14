module

public import Core.Trusted.Proofs.K3.M1.FamA.ProbMid
public import Core.Trusted.Proofs.K3.M1.FamA.EffectsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The observation correspondence along probabilistically paired traces (assignment
  K3-W1a): noise, shared timing cells, enabled changes and low observations agree, and
  uniform paired traces (zeroing or identity payload maps) are probabilistically paired.
-/

/-- The noise of probabilistically paired traces agrees. -/
theorem f1_noiseOf_corrProb {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') : noiseOf tr' = noiseOf tr := by
  induction hp with
  | nil => rfl
  | cons _ _ _ he _ _ ih =>
    simp only [noiseOf, List.filterMap_cons]
    simp only [noiseOf] at ih
    rw [ih]
    rcases he with ⟨c, m, mv, rfl, rfl, -, -, -, -⟩ | ⟨rfl, -⟩
    · rfl
    · rfl

/-- The shared timing cells along probabilistically paired traces agree. -/
theorem f1_sharedSeen_corrProb {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') : sharedSeen h tr' = sharedSeen h tr := by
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

theorem f1Prob_map_congr {α β : Type} {f g : α → β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The enabled changes along probabilistically paired traces agree. -/
theorem f1_enabledChanges_corrProb {code : Code} {decl : Decl} {K Ls ℓ : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') :
    enabledChanges code decl h u ℓ tr = enabledChanges code decl h v ℓ tr' := by
  have hseen : enabledSeen code decl h u ℓ tr = enabledSeen code decl h v ℓ tr' := by
    simp only [enabledSeen, F1PairTraceProb.length_eq hp]
    apply f1Prob_map_congr
    intro j _
    have hpair : F1Pair (F1ZeroMsg ℓ) decl K (lastState u (tr.take j)) (lastState v (tr'.take j)) := by
      rw [f1_lastState_endState, f1_lastState_endState]
      exact F1PairTraceProb.end_pair (hp.take j)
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

/-- The low observations of probabilistically paired traces agree. -/
theorem f1_pairTraceProb_lowObs {M : CodeModel} {p : String} {K Ls ℓ : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    {h : Hw} (hc : h.cpuFaults = false)
    {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb (M.code p) (M.decl p) h K ℓ (M.init p) (M.init p) tr tr') :
    M.lowObs p h ℓ tr = M.lowObs p h ℓ tr' := by
  have hcorrEvList : F1ProbEvCorrList ℓ
      (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))
      (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) :=
    f1_readRun_corrProb hF hc hp (M.start p) (M.start p) [] [] F1ProbEvCorrList.nil
  have hpo : ∀ i, ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).bind Ev.tickOf =
      ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).bind Ev.tickOf ∧
      ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).any Ev.hasTick =
      ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).any Ev.hasTick ∧
      ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).elim 0 Ev.ctx =
      ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).elim 0 Ev.ctx := by
    intro i
    by_cases hi : i < (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))).length
    · have ha : (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]? =
          some (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i] :=
        List.getElem?_eq_getElem hi
      obtain ⟨a', ha', hcorr⟩ := F1ProbEvCorrList.getElem_corr hcorrEvList i ha
      refine ⟨?_, ?_, ?_⟩
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).bind Ev.tickOf =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).bind Ev.tickOf
        rw [ha, ha']
        exact f1ProbEvCorr_tickOf hcorr
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).any Ev.hasTick =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).any Ev.hasTick
        rw [ha, ha']
        exact f1ProbEvCorr_hasTick hcorr
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).elim 0 Ev.ctx =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).elim 0 Ev.ctx
        rw [ha, ha']
        exact f1ProbEvCorr_ctx hcorr
    · have hlen : (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))).length =
          (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))).length :=
        F1ProbEvCorrList.length_eq hcorrEvList
      have hnone : (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by omega)
      have hnone' : (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by omega)
      refine ⟨?_, ?_, ?_⟩
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).bind Ev.tickOf =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).bind Ev.tickOf
        rw [hnone, hnone']
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).any Ev.hasTick =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).any Ev.hasTick
        rw [hnone, hnone']
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).elim 0 Ev.ctx =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).elim 0 Ev.ctx
        rw [hnone, hnone']
  have hallow := hp.emitted_allowed hF hc
  have hformx : ∀ i a, (M.readOf p tr).event i = some a → F1EvForm2 a := by
    intro i a hi
    have hmem : a ∈ AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hi
    exact f1_readRun_form hallow.1 _ _ (fun ev hev => by cases hev) hmem
  have hxev : ∀ i, i < (M.readOf p tr).size →
      ∃ a, (M.readOf p tr).event i = some a := by
    intro i hi
    exact ⟨_, List.getElem?_eq_getElem hi⟩
  have hyev : ∀ i, i < (M.readOf p tr').size →
      ∃ a, (M.readOf p tr').event i = some a := by
    intro i hi
    exact ⟨_, List.getElem?_eq_getElem hi⟩
  have hcorrEv : ∀ (i : Nat) {a a' : Ev}, (M.readOf p tr).event i = some a →
      (M.readOf p tr').event i = some a' → F1ProbEvCorr ℓ a a' := by
    intro i a a' ha ha'
    have ha2 : (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]? = some a := ha
    obtain ⟨b, hb, hcorr⟩ := F1ProbEvCorrList.getElem_corr hcorrEvList i ha2
    have ha3 : (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]? = some a' := ha'
    rw [hb] at ha3
    simp only [Option.some.injEq] at ha3
    subst ha3
    exact hcorr
  have hobs := f1_obs_corrProb (F1ProbEvCorrList.length_eq hcorrEvList)
    (fun i => (hpo i).1) (fun i => (hpo i).2.1) (fun i => (hpo i).2.2) hxev hyev hformx
    hcorrEv h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
    (M.decl p).level h.isolated
  have hshared : sharedSeen h tr' = sharedSeen h tr := f1_sharedSeen_corrProb hp
  have henabled : enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr =
      enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr' :=
    f1_enabledChanges_corrProb hF hc hp
  simp only [CodeModel.lowObs]
  exact Prod.ext hobs.1 (Prod.ext hshared.symm (Prod.ext henabled hobs.2))

/-- A uniform paired trace with the zeroing map is probabilistically paired. -/
theorem F1PairTraceProb.of_uniform_zeroMsg {code : Code} {decl : Decl} {K Ls ℓ : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace (F1ZeroMsg ℓ) (F1ZeroMsg ℓ) code decl h K u v tr tr') :
    F1PairTraceProb code decl h K ℓ u v tr tr' := by
  induction hp with
  | nil hp0 => exact F1PairTraceProb.nil hp0
  | cons hp0 hs hs' he hp' _ ih =>
    refine F1PairTraceProb.cons hp0 hs hs' ?_ hp' ih
    have hform := (cstep_f1_class hF.cases hF.entry hF.outside hc hp0.1 hs).2.1
    rcases hform with ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, hp2⟩ | rfl |
      ⟨l, rfl⟩ | ⟨l, v, rfl, -, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        rfl
      · intro c m hcontra
        cases hcontra
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        rfl
      · intro c m hcontra
        cases hcontra
    · refine Or.inl ⟨0, m, F1ZeroMsg ℓ m, rfl, ?_, f1ZeroMsg_qid, f1ZeroMsg_label, ?_,
        f1ZeroMsg_payload_lt hp2⟩
      · rw [he]
        rfl
      · intro hfl
        simp only [F1ZeroMsg, if_pos hfl]
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        rfl
      · intro c m hcontra
        cases hcontra
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        rfl
      · intro c m hcontra
        cases hcontra
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        rfl
      · intro c m hcontra
        cases hcontra
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        rfl
      · intro c m hcontra
        cases hcontra
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        rfl
      · intro c m hcontra
        cases hcontra

/-- The identity payload map fixes every event. -/
theorem f1ZeroEv_id (e : CEv) : F1ZeroEv (fun m => m) e = e := by
  cases e with
  | act c r vv d cell w rd => rfl
  | env r =>
    cases r with
    | recv c m => rfl
    | _ => rfl
  | spec c pc n cell w sc ds => rfl
  | noise cell w => rfl
  | glitch c pc r vv cap => rfl

/-- A uniform paired trace with the identity payload map is probabilistically paired. -/
theorem F1PairTraceProb.of_uniform_id {code : Code} {decl : Decl} {K Ls ℓ : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace (F1ZeroMsg ℓ) (fun m => m) code decl h K u v tr tr') :
    F1PairTraceProb code decl h K ℓ u v tr tr' := by
  induction hp with
  | nil hp0 => exact F1PairTraceProb.nil hp0
  | cons hp0 hs hs' he hp' _ ih =>
    refine F1PairTraceProb.cons hp0 hs hs' ?_ hp' ih
    have hform := (cstep_f1_class hF.cases hF.entry hF.outside hc hp0.1 hs).2.1
    have hev : _ = _ := he
    rcases hform with ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, hp2⟩ | rfl |
      ⟨l, rfl⟩ | ⟨l, v, rfl, -, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        simp only [F1ZeroEvOpt, Option.map_some, f1ZeroEv_id]
      · intro c m hcontra
        cases hcontra
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        simp only [F1ZeroEvOpt, Option.map_some, f1ZeroEv_id]
      · intro c m hcontra
        cases hcontra
    · refine Or.inl ⟨0, m, m, rfl, ?_, rfl, rfl, fun _ => rfl, hp2⟩
      rw [he]
      simp only [F1ZeroEvOpt, Option.map_some, f1ZeroEv_id]
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        simp only [F1ZeroEvOpt, Option.map_some, f1ZeroEv_id]
      · intro c m hcontra
        cases hcontra
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        simp only [F1ZeroEvOpt, Option.map_some, f1ZeroEv_id]
      · intro c m hcontra
        cases hcontra
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        simp only [F1ZeroEvOpt, Option.map_some, f1ZeroEv_id]
      · intro c m hcontra
        cases hcontra
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        simp only [F1ZeroEvOpt, Option.map_some, f1ZeroEv_id]
      · intro c m hcontra
        cases hcontra
    · refine Or.inr ⟨?_, ?_⟩
      · rw [he]
        simp only [F1ZeroEvOpt, Option.map_some, f1ZeroEv_id]
      · intro c m hcontra
        cases hcontra





/-- Probabilistic pairing is symmetric. -/
theorem F1PairTraceProb.symm {code : Code} {decl : Decl} {K Ls ℓ : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') :
    F1PairTraceProb code decl h K ℓ v u tr' tr := by
  induction hp with
  | nil hp0 => exact F1PairTraceProb.nil (f1Pair_symm hp0)
  | cons hp0 hs hs' he hp' _ ih =>
    refine F1PairTraceProb.cons (f1Pair_symm hp0) hs' hs ?_ (f1Pair_symm hp') ih
    have hform := (cstep_f1_class hF.cases hF.entry hF.outside hc hp0.1 hs).2.1
    rcases he with ⟨c, m, mv, rfl, rfl, hqid, hlabel, hflows, hpay⟩ | ⟨rfl, hnot⟩
    · refine Or.inl ⟨c, mv, m, rfl, rfl, hqid.symm, hlabel.symm, ?_, ?_⟩
      · intro hf
        rw [hlabel] at hf
        exact (hflows hf).symm
      · rcases hform with ⟨d, cell, w, h1, -⟩ | ⟨d, cell, w, h1, -⟩ | ⟨m0, h1, -, hp2⟩ | h1 |
          ⟨l, h1⟩ | ⟨l, v, h1, -, -⟩ | ⟨pc, n, cell, w, sc, ds, h1, -⟩ | ⟨cell, w, h1⟩
        · cases h1
        · cases h1
        · simp only [Option.some.injEq, Step.recv.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact hp2
        · cases h1
        · cases h1
        · cases h1
        · cases h1
        · cases h1
    · refine Or.inr ⟨rfl, ?_⟩
      intro c m hcontra
      exact hnot c m hcontra

/-!
  Membership in the segment indices over machine A (assignment K3-W1a, determinism):
  index `i` (at or after the offset) is a course index of the segment exactly when its
  event is a candidate and the crashes before it are the crashes of the prefix plus
  the segment number.
-/

/-- Membership in the offset segment indices. -/
theorem f1_mem_idxFrom (c : Ctx) :
    ∀ (seg bias : Nat) (pre l : List Ev) {i : Nat}, bias = pre.length → bias ≤ i →
      (i ∈ f1IdxFrom c seg bias l ↔
        ∃ e, (pre ++ l)[i]? = some e ∧ f1CandEv c e = true ∧
          f1CrashesBefore (pre ++ l) i = f1CrashesBefore pre bias + seg) := by
  intro seg bias pre l
  induction l generalizing seg bias pre with
  | nil =>
    intro i hbias hi
    constructor
    · intro h
      cases h
    · rintro ⟨e, he, -, -⟩
      rw [List.append_nil] at he
      have hle : pre.length ≤ i := by omega
      exact absurd he (List.getElem?_eq_none_iff.mpr hle)
  | cons e l ih =>
    intro i hbias hi
    have hcrash' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
        f1CrashesBefore pre bias + (if f1IsCrash e then 1 else 0) := by
      have h1 := f1CrashesBefore_append pre [e] 1
      rw [← hbias] at h1
      have h2 := f1CrashesBefore_cons e [] 0
      simp only [Nat.zero_add, List.length_singleton] at h2
      rw [h1, h2]
      simp only [f1CrashesBefore, List.range_zero, List.filter_nil, List.length_nil,
        Nat.add_zero]
    cases hcrash : f1IsCrash e with
    | true =>
      have he : e = .crash := f1IsCrash_eq.mp hcrash
      subst he
      cases seg with
      | zero =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte, List.not_mem_nil, false_iff]
        constructor
        · intro h
          obtain ⟨e', hev, hcand, hcount⟩ := h
          by_cases hib : i = bias
          · subst hib
            have hev' : e' = .crash := by
              have h1 : (pre ++ Ev.crash :: l)[bias]? = some .crash := by
                rw [← hbias]
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero]
              rw [h1] at hev
              exact Option.some.inj hev.symm
            subst hev'
            simp only [f1CandEv, Ev.ofHw, Bool.true_eq_false, and_false, decide_false] at hcand
          · have hlt : bias < i := by omega
            obtain ⟨j, hj⟩ : ∃ j, i = bias + (j + 1) := by omega
            subst hj
            have hcount2 : f1CrashesBefore (pre ++ Ev.crash :: l) (bias + (j + 1)) =
                f1CrashesBefore pre bias + (f1CrashesBefore (Ev.crash :: l) (j + 1)) := by
              have h1 := f1CrashesBefore_append pre (Ev.crash :: l) (j + 1)
              rwa [← hbias] at h1
            have hpos : 0 < f1CrashesBefore (Ev.crash :: l) (j + 1) := by
              have h2 := f1CrashesBefore_cons Ev.crash l j
              simp only [f1IsCrash, ↓reduceIte, ite_true] at h2
              rw [h2]
              omega
            rw [hcount2, Nat.add_zero] at hcount
            omega
        · intro h
          cases h
      | succ m =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte]
        have hstep := ih (seg := m) (bias := bias + 1) (pre := pre ++ [Ev.crash])
          (by simp only [List.length_append, List.length_singleton, ← hbias]) hi
        rw [List.append_assoc] at hstep
        rw [hstep]
        constructor
        · rintro ⟨e', hev, hcand, hcount⟩
          refine ⟨e', by rwa [List.append_assoc], hcand, ?_⟩
          have hk' : f1CrashesBefore (pre ++ [Ev.crash]) (bias + 1) =
              f1CrashesBefore pre bias + 1 := by
            rw [hcrash'] 
            simp only [hcrash, ↓reduceIte, ite_true]
          rw [hk'] at hcount
          omega
        · rintro ⟨e', hev, hcand, hcount⟩
          refine ⟨e', by rwa [List.append_assoc] at hev ⊢, hcand, ?_⟩
          have hk' : f1CrashesBefore (pre ++ [Ev.crash]) (bias + 1) =
              f1CrashesBefore pre bias + 1 := by
            rw [hcrash']
            simp only [hcrash, ↓reduceIte, ite_true]
          rw [hk'] at hcount
          omega
    | false =>
      cases seg with
      | zero =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte, Bool.false_eq_true, ite_false,
          show ¬ ((0 : Nat) = 0) by decide]
        cases hcand : f1CandEv c e with
        | true =>
          simp only [hcand, ↓reduceIte, ite_true]
          have hstep := ih (seg := 0) (bias := bias + 1) (pre := pre ++ [e])
            (by simp only [List.length_append, List.length_singleton, ← hbias])
          rw [List.append_assoc] at hstep
          constructor
          · intro hmem
            simp only [List.mem_cons, List.mem_append] at hmem
            rcases hmem with rfl | hmem
            · refine ⟨e, ?_, hcand, ?_⟩
              · rw [← hbias]
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero]
              · have happ := f1CrashesBefore_append pre (e :: l) 0
                rw [← hbias] at happ
                simp only [Nat.add_zero, f1CrashesBefore, List.range_zero, List.filter_nil,
                  List.length_nil] at happ
                rw [happ]
            · have hstep' := (hstep (by omega)).mp hmem
              obtain ⟨e', hev, hcand', hcount⟩ := hstep'
              refine ⟨e', by rwa [List.append_assoc] at hev ⊢, hcand', ?_⟩
              have hk' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
                  f1CrashesBefore pre bias := by
                rw [hcrash']
                simp only [hcrash, ↓reduceIte, Bool.false_eq_true, ite_false, Nat.add_zero]
              rw [hk'] at hcount
              omega
          · rintro ⟨e', hev, hcand', hcount⟩
            by_cases hib : i = bias
            · subst hib
              have hev' : e' = e := by
                have h1 : (pre ++ e :: l)[bias]? = some e := by
                  rw [← hbias]
                  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero]
                rw [h1] at hev
                exact Option.some.inj hev.symm
              subst hev'
              exact List.mem_cons_self _ _
            · have hlt : bias + 1 ≤ i := by omega
              have hstep' := (hstep hlt).mpr ⟨e', by rwa [List.append_assoc] at hev ⊢,
                hcand', ?_⟩
              · exact List.mem_append_right _ hstep'
              · have hk' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
                    f1CrashesBefore pre bias := by
                  rw [hcrash']
                  simp only [hcrash, ↓reduceIte, Bool.false_eq_true, ite_false, Nat.add_zero]
                rw [hk'] at hcount
                omega
        | false =>
          simp only [hcand, ↓reduceIte, Bool.false_eq_true, ite_false, List.not_mem_nil,
            false_iff, List.nil_append, List.mem_cons]
          have hstep := ih (seg := 0) (bias := bias + 1) (pre := pre ++ [e])
            (by simp only [List.length_append, List.length_singleton, ← hbias])
          rw [List.append_assoc] at hstep
          constructor
          · intro hmem
            have hstep' := (hstep (by omega)).mp hmem
            obtain ⟨e', hev, hcand', hcount⟩ := hstep'
            refine ⟨e', by rwa [List.append_assoc] at hev ⊢, hcand', ?_⟩
            have hk' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
                f1CrashesBefore pre bias := by
              rw [hcrash']
              simp only [hcrash, ↓reduceIte, Bool.false_eq_true, ite_false, Nat.add_zero]
            rw [hk'] at hcount
            omega
          · rintro ⟨e', hev, hcand', hcount⟩
            have hlt : bias + 1 ≤ i := by
              by_contra hle
              have hib : i = bias := by omega
              subst hib
              have hev' : e' = e := by
                have h1 : (pre ++ e :: l)[bias]? = some e := by
                  rw [← hbias]
                  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero]
                rw [h1] at hev
                exact Option.some.inj hev.symm
              subst hev'
              rw [hcand] at hcand'
              cases hcand'
            have hstep' := (hstep hlt).mpr ⟨e', by rwa [List.append_assoc] at hev ⊢,
              hcand', ?_⟩
            · exact hstep'
            · have hk' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
                  f1CrashesBefore pre bias := by
                rw [hcrash']
                simp only [hcrash, ↓reduceIte, Bool.false_eq_true, ite_false, Nat.add_zero]
              rw [hk'] at hcount
              omega
      | succ m =>
        simp only [f1IdxFrom, hcrash, ↓reduceIte, Bool.false_eq_true, ite_false,
          show ¬ (m + 1 = 0) by omega]
        have hstep := ih (seg := m + 1) (bias := bias + 1) (pre := pre ++ [e])
          (by simp only [List.length_append, List.length_singleton, ← hbias])
        rw [List.append_assoc] at hstep
        rw [hstep (by omega)]
        constructor
        · rintro ⟨e', hev, hcand, hcount⟩
          refine ⟨e', by rwa [List.append_assoc] at hev ⊢, hcand, ?_⟩
          have hk' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
              f1CrashesBefore pre bias := by
            rw [hcrash']
            simp only [hcrash, ↓reduceIte, Bool.false_eq_true, ite_false, Nat.add_zero]
          rw [hk'] at hcount
          omega
        · rintro ⟨e', hev, hcand, hcount⟩
          refine ⟨e', by rwa [List.append_assoc] at hev ⊢, hcand, ?_⟩
          have hk' : f1CrashesBefore (pre ++ [e]) (bias + 1) =
              f1CrashesBefore pre bias := by
            rw [hcrash']
            simp only [hcrash, ↓reduceIte, Bool.false_eq_true, ite_false, Nat.add_zero]
          rw [hk'] at hcount
          omega

/-- The course of a segment of a list execution. -/
theorem f1_courseIn_iff {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {outside : Ctx → Bool} {c n : Nat} {es : List Ev}
    (hout : ∀ c, outside c = false)
    (hnoend : ∀ e ∈ evs, ∀ c, e ≠ .endCtx c) :
    (Execution.ofList evs dom dur).CourseIn outside c n es ↔ es = f1SegCourse c n evs := by
  classical
  have hmemiff : ∀ i, i ∈ f1IdxList evs c n ↔
      (Execution.ofList evs dom dur).InCourse outside c n i := by
    intro i
    have hstep := f1_mem_idxFrom c n 0 [] evs rfl (Nat.zero_le i)
    simp only [List.nil_append, f1CrashesBefore, List.range_zero, List.filter_nil,
      List.length_nil, Nat.zero_add] at hstep
    rw [hstep]
    constructor
    · rintro ⟨e, hev, hcand, hcount⟩
      have hcand' : e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
        have h1 : f1CandEv c e = true := hcand
        simp only [f1CandEv, decide_eq_true_eq] at h1
        exact h1
      refine ⟨⟨e, hev, Or.inl hcand'.1, hcand'.2.1, hcand'.2.2, ?_⟩, ?_⟩
      · rw [f1_startOf_ofList (by rw [hev]; simp), hcount]
      · intro j _ _ hje
        have hmem : Ev.endCtx c ∈ evs := List.mem_of_getElem? hje
        exact hnoend _ hmem c rfl
    · intro hinc
      obtain ⟨⟨e, hev, hctx, hof, htim, hstart⟩, -⟩ := hinc
      have hctxc : e.ctx = c := by
        rcases hctx with h1 | h1
        · exact h1
        · rw [hout] at h1
          cases h1
      refine ⟨e, hev, ?_, ?_⟩
      · simp only [f1CandEv, decide_eq_true_eq]
        exact ⟨hctxc, hof, htim⟩
      · rw [← hcount] at hstart
        · exact hstart
        · rw [← f1_startOf_ofList (by rw [hev]; simp)]
          exact hstart
  have hsortedIdx : (f1IdxList evs c n).SortedLT :=
    ((List.sortedLT_range evs.length).pairwise.filter _).sortedLT
  rw [f1SegCourse_eq_idxMap]
  constructor
  · rintro ⟨is, hpw, hmem, hmap⟩
    have his : is = f1IdxList evs c n :=
      List.SortedLT.eq_of_mem_iff hpw.sortedLT hsortedIdx
        (fun i => (hmem i).trans (hmemiff i).symm)
    have hval : is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) = es := by
      have hmap' : is.map (fun i => (evs[i]?).map Ev.untimed) = es.map some := hmap
      have h2 : is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) =
          (is.map (fun i => (evs[i]?).map Ev.untimed)).map (fun o => o.getD .crash) := by
        rw [List.map_map]
        rfl
      rw [h2, hmap']
      simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id']
    rw [← his, hval]
  · intro hes
    subst hes
    refine ⟨f1IdxList evs c n, hsortedIdx.pairwise, fun i => (hmemiff i).symm, ?_⟩
    rw [f1SegCourse_eq_idxMap, List.map_map]
    apply List.map_congr_left
    intro i hi
    obtain ⟨e, hev, -, -⟩ := (hmemiff i).mpr ((hmemiff i).mp hi)
    simp only [Function.comp_apply, hev, Option.map_some, Option.getD_some]

end Gabbro.Core.Goal.M1.FamA
