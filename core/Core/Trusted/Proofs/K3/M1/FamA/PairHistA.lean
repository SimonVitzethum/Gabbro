module

public import Core.Trusted.Proofs.K3.M1.FamA.ProbB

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
theorem f1_readRun_corrProbHist {code : Code} {decl : Decl} {K Ls ℓ : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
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
theorem F1PairHistProb.emitted_allowed {code : Code} {decl : Decl} {K Ls ℓ : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List Choice}
    (hp : F1PairHistProb code decl h K ℓ u v tr tr') :
    (∀ st ∈ emitted CEv.emit (tr.map Prod.fst), F1Allowed decl Ls st) ∧
      ∀ st ∈ emitted CEv.emit (tr'.map Prod.fst), F1Allowed decl Ls st := by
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
theorem f1_enabledChanges_corrProbHist {code : Code} {decl : Decl} {K Ls ℓ : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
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

/-- The low observations of probabilistically paired histories agree. -/
theorem f1_pairHistProb_lowObs {M : CodeModel} {p : String} {K Ls ℓ : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    {h : Hw} (hc : h.cpuFaults = false)
    {tr tr' : List Choice}
    (hp : F1PairHistProb (M.code p) (M.decl p) h K ℓ (M.init p) (M.init p) tr tr') :
    M.lowObs p h ℓ tr = M.lowObs p h ℓ tr' := by
  have hcorrEvList : F1ProbEvCorrList ℓ
      (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))
      (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) :=
    f1_readRun_corrProbHist hF hc hp (M.start p) (M.start p) [] [] F1ProbEvCorrList.nil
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
  have hshared : sharedSeen h tr' = sharedSeen h tr := f1_sharedSeen_corrProbHist hp
  have henabled : enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr =
      enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr' :=
    f1_enabledChanges_corrProbHist hF hc hp
  simp only [CodeModel.lowObs]
  exact Prod.ext hobs.1 (Prod.ext hshared.symm (Prod.ext henabled hobs.2))

/-!
  The course pattern of the F1 family over machine A (assignment K3-W1a, determinism):
  within one start the non-receipt course events of context `0` are forced: sends and
  ticks alternate `send, tick, tick` from the head, receipts enter at the positions the
  input view records, so a course is determined by its input view, and prefix-related
  input views give prefix-related courses.
-/

/-- The one send event of the family, untimed. -/
def f1S : Ev := .send 0 ⟨0, 0, 0⟩ 0 false none

/-- The one tick event of the family, untimed. -/
def f1T : Ev := .tick 0 0 false

/-- The input part of a course event: a receipt shows itself, every other event is blank. -/
def f1Inp : Ev → Option Ev
  | .recv c m => some (.recv c m)
  | _ => none

/-- A course event is not a receipt. -/
def f1NotRecv : Ev → Bool
  | .recv _ _ => false
  | _ => true

/-- The forced non-receipt event at a pattern phase (`0`: send, else tick). -/
def f1PatEv (phase : Nat) : Ev := if phase = 0 then f1S else f1T

/-- The next pattern phase after a forced event. -/
def f1PatNext (phase : Nat) : Nat := if phase = 0 then 1 else if phase = 1 then 2 else 0

/-- The course read off an input view at a pattern phase. -/
def f1CourseOfView : Nat → List (Option Ev) → List Ev
  | _, [] => []
  | phase, some e :: vs => e :: f1CourseOfView phase vs
  | phase, none :: vs => f1PatEv phase :: f1CourseOfView (f1PatNext phase) vs

/-- The pattern phase after an input view. -/
def f1PhaseAfter : Nat → List (Option Ev) → Nat
  | phase, [] => phase
  | phase, some _ :: vs => f1PhaseAfter phase vs
  | phase, none :: vs => f1PhaseAfter (f1PatNext phase) vs

/-- A list of forced events follows the pattern from a phase. -/
def f1PatPref : Nat → List Ev → Prop
  | _, [] => True
  | 0, e :: l => e = f1S ∧ f1PatPref 1 l
  | 1, e :: l => e = f1T ∧ f1PatPref 2 l
  | _ + 2, e :: l => e = f1T ∧ f1PatPref 0 l

/-- Reading a course off a view appends. -/
theorem f1CourseOfView_append (phase : Nat) (vs vs' : List (Option Ev)) :
    f1CourseOfView phase (vs ++ vs') =
      f1CourseOfView phase vs ++ f1CourseOfView (f1PhaseAfter phase vs) vs' := by
  induction vs generalizing phase with
  | nil => rfl
  | cons a vs ih =>
    cases a with
    | none =>
      simp only [List.cons_append, f1CourseOfView, f1PhaseAfter, ih]
    | some e =>
      simp only [List.cons_append, f1CourseOfView, f1PhaseAfter, ih]

/-- Prefix-related input views give prefix-related courses. -/
theorem f1CourseOfView_prefix (phase : Nat) {vs vs' : List (Option Ev)}
    (h : vs <+: vs') : f1CourseOfView phase vs <+: f1CourseOfView phase vs' := by
  obtain ⟨t, rfl⟩ := h
  rw [f1CourseOfView_append]
  exact ⟨f1CourseOfView (f1PhaseAfter phase vs) t, rfl⟩

/-- A course following the pattern is the course read off its input view. -/
theorem f1_course_eq {phase : Nat} {vs : List (Option Ev)} {es : List Ev}
    (hpat : f1PatPref phase (es.filter f1NotRecv))
    (hform : ∀ e ∈ es, e = f1S ∨ e = f1T ∨ ∃ c m, e = .recv c m)
    (hinp : es.map f1Inp = vs) : es = f1CourseOfView phase vs := by
  induction es generalizing phase vs with
  | nil =>
    simp only [List.map_nil] at hinp
    subst hinp
    rfl
  | cons a es ih =>
    have htail : ∀ e ∈ es, e = f1S ∨ e = f1T ∨ ∃ c m, e = .recv c m :=
      fun e he => hform e (List.mem_cons_of_mem _ he)
    obtain (rfl | rfl | ⟨c, m, rfl⟩) := hform a List.mem_cons_self
    · have hfil : (f1S :: es).filter f1NotRecv = f1S :: es.filter f1NotRecv := rfl
      rw [hfil] at hpat
      cases phase with
      | zero =>
        simp only [f1PatPref] at hpat
        cases vs with
        | nil => simp only [List.map_cons] at hinp; cases hinp
        | cons b vs' =>
          simp only [List.map_cons, List.cons.injEq] at hinp
          obtain ⟨hb, hinp'⟩ := hinp
          have hb' : b = none := hb.symm
          subst hb'
          simp only [f1CourseOfView, f1PatEv, f1PatNext, ↓reduceIte]
          rw [ih hpat.2 htail hinp']
      | succ p1 =>
        cases p1 with
        | zero =>
          simp only [f1PatPref] at hpat
          obtain ⟨hcontra, -⟩ := hpat
          cases hcontra
        | succ p2 =>
          simp only [f1PatPref] at hpat
          obtain ⟨hcontra, -⟩ := hpat
          cases hcontra
    · have hfil : (f1T :: es).filter f1NotRecv = f1T :: es.filter f1NotRecv := rfl
      rw [hfil] at hpat
      cases phase with
      | zero =>
        simp only [f1PatPref] at hpat
        obtain ⟨hcontra, -⟩ := hpat
        cases hcontra
      | succ p1 =>
        cases p1 with
        | zero =>
          simp only [f1PatPref] at hpat
          cases vs with
          | nil => simp only [List.map_cons] at hinp; cases hinp
          | cons b vs' =>
            simp only [List.map_cons, List.cons.injEq] at hinp
            obtain ⟨hb, hinp'⟩ := hinp
            have hb' : b = none := hb.symm
            subst hb'
            simp only [f1CourseOfView, f1PatEv, f1PatNext, ↓reduceIte,
              show ¬ ((1 : Nat) = 0) by omega, ite_false]
            rw [ih hpat.2 htail hinp']
        | succ p2 =>
          simp only [f1PatPref] at hpat
          cases vs with
          | nil => simp only [List.map_cons] at hinp; cases hinp
          | cons b vs' =>
            simp only [List.map_cons, List.cons.injEq] at hinp
            obtain ⟨hb, hinp'⟩ := hinp
            have hb' : b = none := hb.symm
            subst hb'
            simp only [f1CourseOfView, f1PatEv, f1PatNext, ↓reduceIte,
              show ¬ (p2 + 2 = 0) by omega, show ¬ (p2 + 2 = 1) by omega, ite_false]
            rw [ih hpat.2 htail hinp']
    · have hfil : ((Ev.recv c m) :: es).filter f1NotRecv = es.filter f1NotRecv := rfl
      rw [hfil] at hpat
      cases vs with
      | nil => simp only [List.map_cons] at hinp; cases hinp
      | cons b vs' =>
        simp only [List.map_cons, List.cons.injEq] at hinp
        obtain ⟨hb, hinp'⟩ := hinp
        have hb' : b = some (.recv c m) := hb.symm
        subst hb'
        simp only [f1CourseOfView]
        rw [ih hpat htail hinp']

end Gabbro.Core.Goal.M1.FamA
