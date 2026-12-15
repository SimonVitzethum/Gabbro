module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.ProbMid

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
theorem f1_enabledChanges_corrProb {code : Code} {decl : Decl} {K Ls Ch ℓ : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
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
theorem f1_pairTraceProb_lowObs {M : CodeModel} {p : String} {K Ls Ch ℓ : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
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
theorem F1PairTraceProb.of_uniform_zeroMsg {code : Code} {decl : Decl} {K Ls Ch ℓ : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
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
theorem F1PairTraceProb.of_uniform_id {code : Code} {decl : Decl} {K Ls Ch ℓ : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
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
theorem F1PairTraceProb.symm {code : Code} {decl : Decl} {K Ls Ch ℓ : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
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

/-- The literal forms of the read events of the F1 family. -/
def F1EvForm2' (decl : Decl) (Ls Ch : Nat) (ev : Ev) : Prop :=
  ev = .send 0 ⟨0, Ls, 0⟩ Ch false none ∨ (∃ d, ev = .tick 0 d false) ∨
  (∃ cell w, ev = .touch 0 cell w) ∨
  (∃ m, ev = .recv 0 (AB.toMessage m) ∧ m.label = decl.qlabel m.qid ∧
    m.payload < 2 ^ 64) ∨
  ev = .crash ∨ (∃ l, ev = .writeBack l) ∨
  (∃ pc n cell w sc ds, ev = .spec 0 pc n cell w sc ds) ∨ (∃ cell w, ev = .noise cell w)
/-- The send/tick pattern of a read event list, by segment phase: a crash resets the
    phase, a send is forced at phase `0`, a tick at phases `1` and `2`, every other
    event leaves the phase unchanged. -/
def f1EvsPat : Nat → List Ev → Prop
  | _, [] => True
  | p, e :: l => match e with
    | .crash => f1EvsPat 0 l
    | .send _ _ _ _ _ => p = 0 ∧ f1EvsPat 1 l
    | .tick _ _ _ => (p = 1 ∧ f1EvsPat 2 l) ∨ (p = 2 ∧ f1EvsPat 0 l)
    | _ => f1EvsPat p l


/-- A non-crash non-candidate head event is skipped by the segment course. -/
theorem f1_segCourse_cons_skip {c seg : Nat} {e : Ev} {l : List Ev}
    (hcrash : f1IsCrash e = false) (hcand : f1CandEv c e = false) :
    f1SegCourse c seg (e :: l) = f1SegCourse c seg l := by
  cases seg with
  | zero =>
    simp only [f1SegCourse, hcrash, hcand, ↓reduceIte, Bool.false_eq_true, ite_false,
      List.nil_append]
  | succ m =>
    simp only [f1SegCourse, hcrash, ↓reduceIte, Bool.false_eq_true, ite_false,
      show ¬ (m + 1 = 0) by omega]

/-- The segment course of a patterned event list follows the pattern from the segment
    start, with only send, tick and receipt events. -/
theorem f1_segCourse_patpref {decl : Decl} :
    ∀ (phase seg : Nat) (evs : List Ev),
      (∀ e ∈ evs, F1EvForm2' decl 0 0 e) → f1EvsPat phase evs →
      f1PatPref (match seg with | 0 => phase | _ + 1 => 0)
        ((f1SegCourse 0 seg evs).filter f1NotRecv) ∧
      (∀ e ∈ f1SegCourse 0 seg evs, e = f1S ∨ e = f1T ∨ ∃ c m, e = .recv c m) := by
  intro phase seg evs
  induction evs generalizing phase seg with
  | nil =>
    intro _ _
    exact ⟨True.intro, fun e he => by cases he⟩
  | cons e l ih =>
    intro hforms hpat
    have htail : ∀ e ∈ l, F1EvForm2' decl 0 0 e :=
      fun e he => hforms e (List.mem_cons_of_mem _ he)
    rcases hforms e List.mem_cons_self with rfl | ⟨d, rfl⟩ | ⟨cell, w, rfl⟩ |
      ⟨m, rfl, -, -⟩ | rfl | ⟨l', rfl⟩ | ⟨pc, nn, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
    · simp only [f1EvsPat] at hpat
      cases seg with
      | zero =>
        have hseg : f1SegCourse 0 0 (Ev.send 0 ⟨0, 0, 0⟩ 0 false none :: l) =
            f1S :: f1SegCourse 0 0 l := by
          simp only [f1SegCourse, show f1IsCrash (Ev.send 0 ⟨0, 0, 0⟩ 0 false none) = false from rfl,
            show f1CandEv 0 (Ev.send 0 ⟨0, 0, 0⟩ 0 false none) = true from rfl, ↓reduceIte,
            Bool.false_eq_true, ite_false, Ev.untimed, f1S, List.cons_append, List.nil_append]
        obtain ⟨rfl, hpat1⟩ := hpat
        rw [hseg]
        simp only [List.filter_cons, show f1NotRecv f1S = true from rfl, ↓reduceIte, ite_true]
        obtain ⟨ihpat, ihforms⟩ := ih (phase := 1) (seg := 0) htail hpat1
        refine ⟨⟨rfl, ihpat⟩, ?_⟩
        intro e' he'
        simp only [List.mem_cons, List.mem_append] at he'
        rcases he' with rfl | he'
        · exact Or.inl rfl
        · exact ihforms e' he'
      | succ m =>
        have hseg : f1SegCourse 0 (m + 1) (Ev.send 0 ⟨0, 0, 0⟩ 0 false none :: l) =
            f1SegCourse 0 (m + 1) l := by
          simp only [f1SegCourse, show f1IsCrash (Ev.send 0 ⟨0, 0, 0⟩ 0 false none) = false from rfl,
            ↓reduceIte, Bool.false_eq_true, ite_false, show ¬ (m + 1 = 0) by omega]
        obtain ⟨-, hpat1⟩ := hpat
        obtain ⟨ihpat, ihforms⟩ := ih (phase := 1) (seg := m + 1) htail hpat1
        rw [hseg]
        exact ⟨ihpat, ihforms⟩
    · cases seg with
      | zero =>
        have hseg : f1SegCourse 0 0 (Ev.tick 0 d false :: l) =
            f1T :: f1SegCourse 0 0 l := by
          simp only [f1SegCourse, show f1IsCrash (Ev.tick 0 d false) = false from rfl,
            show f1CandEv 0 (Ev.tick 0 d false) = true from rfl, ↓reduceIte,
            Bool.false_eq_true, ite_false, Ev.untimed, f1T, List.cons_append, List.nil_append]
        rw [hseg]
        simp only [List.filter_cons, show f1NotRecv f1T = true from rfl, ↓reduceIte, ite_true]
        simp only [f1EvsPat] at hpat
        rcases hpat with ⟨rfl, hpat1⟩ | ⟨rfl, hpat1⟩
        · obtain ⟨ihpat, ihforms⟩ := ih (phase := 2) (seg := 0) htail hpat1
          refine ⟨⟨rfl, ihpat⟩, ?_⟩
          intro e' he'
          simp only [List.mem_cons, List.mem_append] at he'
          rcases he' with rfl | he'
          · exact Or.inr (Or.inl rfl)
          · exact ihforms e' he'
        · obtain ⟨ihpat, ihforms⟩ := ih (phase := 0) (seg := 0) htail hpat1
          refine ⟨⟨rfl, ihpat⟩, ?_⟩
          intro e' he'
          simp only [List.mem_cons, List.mem_append] at he'
          rcases he' with rfl | he'
          · exact Or.inr (Or.inl rfl)
          · exact ihforms e' he'
      | succ m =>
        have hseg : f1SegCourse 0 (m + 1) (Ev.tick 0 d false :: l) =
            f1SegCourse 0 (m + 1) l := by
          simp only [f1SegCourse, show f1IsCrash (Ev.tick 0 d false) = false from rfl,
            ↓reduceIte, Bool.false_eq_true, ite_false, show ¬ (m + 1 = 0) by omega]
        rw [hseg]
        simp only [f1EvsPat] at hpat
        rcases hpat with ⟨-, hpat1⟩ | ⟨-, hpat1⟩
        · exact ih (phase := 2) (seg := m + 1) htail hpat1
        · exact ih (phase := 0) (seg := m + 1) htail hpat1
    · have hcrash : f1IsCrash (Ev.touch 0 cell w) = false := rfl
      have hcand : f1CandEv 0 (Ev.touch 0 cell w) = false := rfl
      simp only [f1EvsPat] at hpat
      rw [f1_segCourse_cons_skip hcrash hcand]
      exact ih (phase := phase) (seg := seg) htail hpat
    · cases seg with
      | zero =>
        have hseg : f1SegCourse 0 0 (Ev.recv 0 (AB.toMessage m) :: l) =
            Ev.recv 0 (AB.toMessage m) :: f1SegCourse 0 0 l := by
          simp only [f1SegCourse, show f1IsCrash (Ev.recv 0 (AB.toMessage m)) = false from rfl,
            show f1CandEv 0 (Ev.recv 0 (AB.toMessage m)) = true from rfl, ↓reduceIte,
            Bool.false_eq_true, ite_false, Ev.untimed, List.cons_append, List.nil_append]
        rw [hseg]
        simp only [List.filter_cons, show f1NotRecv (Ev.recv 0 (AB.toMessage m)) = false from rfl,
          ↓reduceIte, Bool.false_eq_true, ite_false]
        simp only [f1EvsPat] at hpat
        obtain ⟨ihpat, ihforms⟩ := ih (phase := phase) (seg := 0) htail hpat
        refine ⟨ihpat, ?_⟩
        intro e' he'
        simp only [List.mem_cons, List.mem_append] at he'
        rcases he' with rfl | he'
        · exact Or.inr (Or.inr ⟨0, AB.toMessage m, rfl⟩)
        · exact ihforms e' he'
      | succ mm =>
        have hseg : f1SegCourse 0 (mm + 1) (Ev.recv 0 (AB.toMessage m) :: l) =
            f1SegCourse 0 (mm + 1) l := by
          simp only [f1SegCourse, show f1IsCrash (Ev.recv 0 (AB.toMessage m)) = false from rfl,
            ↓reduceIte, Bool.false_eq_true, ite_false, show ¬ (mm + 1 = 0) by omega]
        rw [hseg]
        simp only [f1EvsPat] at hpat
        exact ih (phase := phase) (seg := mm + 1) htail hpat
    · cases seg with
      | zero =>
        have hseg : f1SegCourse 0 0 (Ev.crash :: l) = [] := by
          simp only [f1SegCourse, show f1IsCrash Ev.crash = true from rfl, ↓reduceIte]
        rw [hseg]
        exact ⟨True.intro, fun e' he' => by cases he'⟩
      | succ m =>
        have hseg : f1SegCourse 0 (m + 1) (Ev.crash :: l) = f1SegCourse 0 m l := by
          simp only [f1SegCourse, show f1IsCrash Ev.crash = true from rfl, ↓reduceIte]
        rw [hseg]
        simp only [f1EvsPat] at hpat
        cases m with
        | zero => exact ih (phase := 0) (seg := 0) htail hpat
        | succ m' => exact ih (phase := 0) (seg := m' + 1) htail hpat
    · have hcrash : f1IsCrash (Ev.writeBack l') = false := rfl
      have hcand : f1CandEv 0 (Ev.writeBack l') = false := rfl
      simp only [f1EvsPat] at hpat
      rw [f1_segCourse_cons_skip hcrash hcand]
      exact ih (phase := phase) (seg := seg) htail hpat
    · have hcrash : f1IsCrash (Ev.spec 0 pc nn cell w sc ds) = false := rfl
      have hcand : f1CandEv 0 (Ev.spec 0 pc nn cell w sc ds) = false := rfl
      simp only [f1EvsPat] at hpat
      rw [f1_segCourse_cons_skip hcrash hcand]
      exact ih (phase := phase) (seg := seg) htail hpat
    · have hcrash : f1IsCrash (Ev.noise cell w) = false := rfl
      have hcand : f1CandEv 0 (Ev.noise cell w) = false := rfl
      simp only [f1EvsPat] at hpat
      rw [f1_segCourse_cons_skip hcrash hcand]
      exact ih (phase := phase) (seg := seg) htail hpat
end Gabbro.Core.Goal.M1.FamA
