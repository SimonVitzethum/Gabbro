module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.ProbA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Reading probabilistically paired traces (assignment K3-W1a): steps correspond, reads
  correspond, and the low observations agree.
-/

/-- Reading a step and its probabilistic mate gives corresponding events. -/
theorem f1_readStep_corrProb {ℓ : Nat} {Ls Ch : Nat} {decl : Decl} {r r' : Step}
    (hr : F1Allowed decl Ls Ch r) (hcorr : F1ProbStepCorr ℓ r r') (σ σ' : State)
    (evs evs' : List Ev) :
    F1ProbEvCorr ℓ (AB.readStep σ evs r) (AB.readStep σ' evs' r') := by
  rcases hr with hNF | ⟨l, vv, rfl, -⟩
  · rcases hNF with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c0, m0, mv, h1, h2, hqid, hlabel, hflows, hpay⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, hnot⟩
      · simp only [Step.recv.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        subst h2
        exact Or.inl ⟨0, m, mv, rfl, rfl, hqid, hlabel, hflows, hpay⟩
      · cases h1
      · exact (hnot 0 m rfl).elim
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, hcell⟩
      · cases h1
      · simp only [Step.spec.injEq] at h1
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h1
        subst hcell
        subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
  · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
      ⟨h2, -⟩
    · cases h1
    · cases h1
    · subst h2
      refine Or.inr (And.intro rfl ?_)
      intro c m hcontra
      simp only [AB.readStep] at hcontra
      cases hcontra

/-- Lists of steps correspond pointwise for the probabilistic coupling. -/
inductive F1ProbStepCorrList (ℓ : Nat) : List Step → List Step → Prop where
  | nil : F1ProbStepCorrList ℓ [] []
  | cons {a a' : Step} {l l' : List Step} (h : F1ProbStepCorr ℓ a a')
      (t : F1ProbStepCorrList ℓ l l') : F1ProbStepCorrList ℓ (a :: l) (a' :: l')

/-- A member of the right list of a step correspondence has a correspondent on the left. -/
theorem f1_probStepCorrList_mem {ℓ : Nat} {rs rs' : List Step}
    (h : F1ProbStepCorrList ℓ rs rs') {r' : Step} (hr' : r' ∈ rs') :
    ∃ s ∈ rs, F1ProbStepCorr ℓ s r' := by
  induction h with
  | nil => cases hr'
  | cons hstep _ ih =>
    cases hr' with
    | head _ => exact ⟨_, List.mem_cons_self, hstep⟩
    | tail _ htail =>
      obtain ⟨s, hs, hcorr1⟩ := ih htail
      exact ⟨s, List.mem_cons_of_mem _ hs, hcorr1⟩

/-- Corresponding step lists are read to corresponding events. -/
theorem f1_readRun_corrProb_list {ℓ : Nat} {Ls Ch : Nat} {decl : Decl} :
    ∀ {rs rs' : List Step} (hallow : ∀ r ∈ rs, F1Allowed decl Ls Ch r)
      (hcorr : F1ProbStepCorrList ℓ rs rs') (σ σ' : State) (evs evs' : List Ev),
      F1ProbEvCorrList ℓ evs evs' →
      F1ProbEvCorrList ℓ (AB.readRun σ evs rs) (AB.readRun σ' evs' rs') := by
  intro rs rs' hallow hcorr σ σ' evs evs' hevs
  revert hallow
  induction hcorr generalizing σ σ' evs evs' with
  | nil => intro _; exact hevs
  | cons hstep _ ih =>
    intro hallow
    have hr : F1Allowed decl Ls Ch _ := hallow _ List.mem_cons_self
    have htail : ∀ r' ∈ _, F1Allowed decl Ls Ch r' :=
      fun r' hr' => hallow r' (List.mem_cons_of_mem _ hr')
    exact ih _ _ _ _ (F1ProbEvCorrList.append hevs
      (F1ProbEvCorrList.cons (f1_readStep_corrProb hr hstep σ σ' evs evs') F1ProbEvCorrList.nil)) htail

/-- Allowedness is preserved by probabilistic step correspondence. -/
theorem f1_allowed_probStepCorr {ℓ : Nat} {Ls Ch : Nat} {decl : Decl} {r r' : Step}
    (hr : F1Allowed decl Ls Ch r) (hcorr : F1ProbStepCorr ℓ r r') :
    F1Allowed decl Ls Ch r' := by
  rcases hr with hNF | ⟨l, vv, rfl, hv⟩
  · rcases hNF with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        exact Or.inl (Or.inl rfl)
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        exact Or.inl (Or.inr (Or.inl ⟨d, rd, rfl⟩))
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        exact Or.inl (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
    · rcases hcorr with ⟨c0, m0, mv, h1, h2, hqid, hlabel, hflows, hpay⟩ |
        ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ | ⟨h2, hnot⟩
      · simp only [Step.recv.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        subst h2
        refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨mv, rfl, ?_, hpay⟩))))
        rw [hlabel, hqid]
        exact hl
      · cases h1
      · exact (hnot 0 m rfl).elim
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, hcell⟩
      · cases h1
      · simp only [Step.spec.injEq] at h1
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h1
        subst hcell
        subst h2
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨pc, n, cell, w, sc, ds, rfl⟩)))))))
      · subst h2
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨pc, n, cell, w, sc, ds, rfl⟩)))))))
    · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
        ⟨h2, -⟩
      · cases h1
      · cases h1
      · subst h2
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨cell, w, rfl⟩)))))))
  · rcases hcorr with ⟨c, m0, mv, h1, -, -, -, -, -⟩ | ⟨c, pc, n, cell, cell', w, sc, ds, h1, h2, hcell⟩ |
      ⟨h2, -⟩
    · cases h1
    · cases h1
    · subst h2
      exact Or.inr ⟨l, vv, rfl, hv⟩

/-- The emitted steps of probabilistically corresponding events correspond. -/
theorem f1_emit_corrProb_elem {code : Code} {decl : Decl} {K Ls Ch ℓ : Nat}
    {h : Hw} {u : CSys} {e : Option CEv}
    (he : @F1EvForm decl K Ls Ch h u e) {e' : Option CEv} (hev : F1ProbEvCorrOpt ℓ e e') :
    F1ProbStepCorrList ℓ (CEv.emit e) (CEv.emit e') := by
  rcases hev with ⟨c, m, mv, rfl, rfl, hqid, hlabel, hflows, hpay⟩ | ⟨rfl, hnot⟩
  · rcases he with ⟨d, cell, w, h1, -⟩ | ⟨d, cell, w, h1, -⟩ | ⟨m0, h1, -, -⟩ | h1 |
      ⟨l, h1⟩ | ⟨l, v, h1, -, -⟩ | ⟨pc, n, cell, w, sc, ds, h1, -⟩ | ⟨cell, w, h1⟩
    · cases h1
    · cases h1
    · simp only [Option.some.injEq, Step.recv.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact F1ProbStepCorrList.cons (Or.inl ⟨0, m, mv, rfl, rfl, hqid, hlabel, hflows, hpay⟩)
        F1ProbStepCorrList.nil
    · cases h1
    · cases h1
    · cases h1
    · cases h1
    · cases h1
  · rcases he with ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
      ⟨l, rfl⟩ | ⟨l, v, rfl, -, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩
    · exact F1ProbStepCorrList.cons (Or.inr (Or.inr ⟨rfl, fun c m h => by cases h⟩))
        (F1ProbStepCorrList.cons (Or.inr (Or.inr ⟨rfl, fun c m h => by cases h⟩))
          (F1ProbStepCorrList.cons (Or.inr (Or.inr ⟨rfl, fun c m h => by cases h⟩))
            F1ProbStepCorrList.nil))
    · exact F1ProbStepCorrList.cons (Or.inr (Or.inr ⟨rfl, fun c m h => by cases h⟩))
        (F1ProbStepCorrList.cons (Or.inr (Or.inr ⟨rfl, fun c m h => by cases h⟩))
          F1ProbStepCorrList.nil)
    · exact (hnot _ m rfl).elim
    · exact F1ProbStepCorrList.cons (Or.inr (Or.inr ⟨rfl, fun c m h => by cases h⟩))
        F1ProbStepCorrList.nil
    · exact F1ProbStepCorrList.cons (Or.inr (Or.inr ⟨rfl, fun c m h => by cases h⟩))
        F1ProbStepCorrList.nil
    · exact F1ProbStepCorrList.cons (Or.inr (Or.inr ⟨rfl, fun c m h => by cases h⟩))
        F1ProbStepCorrList.nil
    · exact F1ProbStepCorrList.cons (Or.inr (Or.inr ⟨rfl, fun c m h => by cases h⟩))
        F1ProbStepCorrList.nil
    · exact F1ProbStepCorrList.cons (Or.inr (Or.inr ⟨rfl, fun c m h => by cases h⟩))
        F1ProbStepCorrList.nil

/-- Reading probabilistically paired traces gives corresponding events. -/
theorem f1_readRun_corrProb {code : Code} {decl : Decl} {K Ls Ch ℓ : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') :
    ∀ (σ σ' : State) (evs evs' : List Ev), F1ProbEvCorrList ℓ evs evs' →
      F1ProbEvCorrList ℓ (AB.readRun σ evs (emitted CEv.emit (tr.map Prod.fst)))
        (AB.readRun σ' evs' (emitted CEv.emit (tr'.map Prod.fst))) := by
  induction hp with
  | nil hp0 =>
    intro σ σ' evs evs' hcorr
    exact hcorr
  | cons hp0 hs _ he _ _ ih =>
    intro σ σ' evs evs' hcorr
    have hform := (cstep_f1_class hF.cases hF.entry hF.outside hc hp0.1 hs).2.1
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

/-- Every emitted step of a probabilistically paired trace is allowed. -/
theorem F1PairTraceProb.emitted_allowed {code : Code} {decl : Decl} {K Ls Ch ℓ : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') :
    (∀ st ∈ emitted CEv.emit (tr.map Prod.fst), F1Allowed decl Ls Ch st) ∧
      ∀ st ∈ emitted CEv.emit (tr'.map Prod.fst), F1Allowed decl Ls Ch st := by
  induction hp with
  | nil =>
    constructor <;> intro st hst <;> cases hst
  | cons hp0 hs _ he _ _ ih =>
    have hform := (cstep_f1_class hF.cases hF.entry hF.outside hc hp0.1 hs).2.1
    have hcorrE := f1_emit_corrProb_elem (code := code) hform he
    obtain ⟨ih1, ih2⟩ := ih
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

/-- Observations and inputs agree along probabilistically paired traces. -/
theorem f1_obs_corrProb {ℓ : Nat}
    {x y : Execution} (hsize : x.size = y.size)
    (htick : ∀ i, (x.event i).bind Ev.tickOf = (y.event i).bind Ev.tickOf)
    (hhas : ∀ i, (x.event i).any Ev.hasTick = (y.event i).any Ev.hasTick)
    (hctx : ∀ i, (x.event i).elim 0 Ev.ctx = (y.event i).elim 0 Ev.ctx)
    (hxev : ∀ i, i < x.size → ∃ a, x.event i = some a)
    (hyev : ∀ i, i < y.size → ∃ a, y.event i = some a)
    (hformx : ∀ i a, x.event i = some a → F1EvForm2 a)
    (hcorrEv : ∀ (i : Nat) {a a' : Ev}, x.event i = some a → y.event i = some a' →
      F1ProbEvCorr ℓ a a')
    (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (release : Ctx → Nat → Bool)
    (level : Nat → Nat) (isolated : Nat → Bool) :
    x.lowOutputs hw outside conf clearance release level isolated ℓ =
      y.lowOutputs hw outside conf clearance release level isolated ℓ ∧
    x.lowInputs outside clearance hw.wall isolated ℓ = y.lowInputs outside clearance hw.wall isolated ℓ := by
  have hwall : ∀ i, x.wallAt hw.wall i = y.wallAt hw.wall i :=
    fun i => f1_wallAt_corr hsize htick hhas hctx hw.wall i
  have hper : ∀ i, i < x.size →
      ((x.obsOf hw outside conf clearance release ℓ i (x.event i)).toList.map
          (fun o => (o, x.wallAt hw.wall i)) ++
        (x.viewOf outside level ℓ i).toList.map (fun o => (o, x.timeAt hw.wall isolated i))) =
      ((y.obsOf hw outside conf clearance release ℓ i (y.event i)).toList.map
          (fun o => (o, y.wallAt hw.wall i)) ++
        (y.viewOf outside level ℓ i).toList.map (fun o => (o, y.timeAt hw.wall isolated i))) ∧
      (x.inputOf outside clearance ℓ i (x.event i)).map (fun o => (o, x.wallAt hw.wall i)) =
        (y.inputOf outside clearance ℓ i (y.event i)).map (fun o => (o, y.wallAt hw.wall i)) := by
    intro i hi
    obtain ⟨a, ha⟩ := hxev i hi
    obtain ⟨a', ha'⟩ := hyev i (by omega)
    have hcorr : F1ProbEvCorr ℓ a a' := hcorrEv i ha ha'
    have hform : F1EvForm2 a := hformx i a ha
    have hobs : x.obsOf hw outside conf clearance release ℓ i (x.event i) =
        y.obsOf hw outside conf clearance release ℓ i (y.event i) := by
      rw [ha, ha']
      rcases hcorr with ⟨c, m, mv, rfl, rfl, -, -, -, -⟩ | ⟨rfl, hnot⟩
      · simp only [Execution.obsOf]
      · rcases hform with ⟨c0, m0, ch, rel, aa, rfl⟩ | ⟨c0, d0, rd, rfl⟩ | ⟨c0, cell, w, rfl⟩ |
          ⟨c0, m0, rfl⟩ | rfl | ⟨l, rfl⟩ | ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨l, v, rfl⟩ | ⟨c0, pc, r0, v0, cap, rfl⟩
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · exact ((hnot c0 ⟨m0.qid, m0.label, m0.payload⟩) rfl).elim
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
    have hview : x.viewOf outside level ℓ i = none ∧ y.viewOf outside level ℓ i = none := by
      have hvn : ∀ {z : Execution} {a0 : Ev}, z.event i = some a0 → F1EvForm2 a0 →
          z.viewOf outside level ℓ i = none := by
        intro z a0 hz0 hform0
        simp only [Execution.viewOf, hz0]
        rcases hform0 with ⟨c0, m0, ch, rel, aa, rfl⟩ | ⟨c0, d0, rd, rfl⟩ | ⟨c0, cell, w, rfl⟩ |
          ⟨c0, m0, rfl⟩ | rfl | ⟨l, rfl⟩ | ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨l, v, rfl⟩ | ⟨c0, pc, r0, v0, cap, rfl⟩ <;> simp only [Execution.viewOf]
      refine ⟨hvn ha hform, hvn ha' ?_⟩
      rcases hcorr with ⟨c0, m0, mv, rfl, rfl, -, -, -, -⟩ | ⟨rfl, -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, _, rfl⟩)))
      · exact hform
    have hinput : x.inputOf outside clearance ℓ i (x.event i) = y.inputOf outside clearance ℓ i (y.event i) := by
      rw [ha, ha']
      rcases hcorr with ⟨c, m, mv, rfl, rfl, hqid, hlabel, hflows, hpay⟩ | ⟨rfl, hnot⟩
      · simp only [Execution.inputOf]
        split
        · rename_i h1
          split
          · rename_i h2
            simp only [AB.toMessage, hqid, hlabel, hflows h1]
          · rename_i h2
            have hpos : Flows (AB.toMessage mv).label ℓ := by
              rw [show (AB.toMessage mv).label = (AB.toMessage m).label from hlabel]
              exact h1
            exact absurd hpos h2
        · rename_i h1
          split
          · rename_i h2
            have hpos : Flows (AB.toMessage m).label ℓ := by
              rw [show (AB.toMessage mv).label = (AB.toMessage m).label from hlabel] at h2
              exact h2
            exact absurd hpos h1
          · rfl
      · rcases hform with ⟨c0, m0, ch, rel, aa, rfl⟩ | ⟨c0, d0, rd, rfl⟩ | ⟨c0, cell, w, rfl⟩ |
          ⟨c0, m0, rfl⟩ | rfl | ⟨l, rfl⟩ | ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨l, v, rfl⟩ | ⟨c0, pc, r0, v0, cap, rfl⟩
        · rfl
        · rfl
        · rfl
        · exact ((hnot c0 ⟨m0.qid, m0.label, m0.payload⟩) rfl).elim
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
    exact ⟨by simp only [hobs, hview.1, hview.2, hwall i, Option.toList_none, List.map_nil, List.append_nil], by rw [hinput, hwall i]⟩
  constructor
  · simp only [Execution.lowOutputs, hsize]
    exact f1_flatMap_congr (fun i hi => (hper i (by have hi2 := List.mem_range.mp hi; omega)).1)
  · simp only [Execution.lowInputs, hsize]
    exact f1_filterMap_congr (fun i hi => (hper i (by have hi2 := List.mem_range.mp hi; omega)).2)
end Gabbro.Core.Goal.M1.FamA
