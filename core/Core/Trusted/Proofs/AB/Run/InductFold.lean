module
public import Core.Trusted.Proofs.AB.Run.Sim
public import Core.Trusted.Proofs.AB.Run.Steps
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- The outside-fold invariant at `τ` (zero registers and labels, following its events). -/
def FoldInv (x : Execution) (code : Code) (hw : Hw) (c₁ τ : Nat) : Prop :=
  ∃ t' evs, CtrlFold x code hw c₁ (TCtl.init code c₁) evs t' ∧
    t'.reg = (fun _ => 0) ∧ t'.lab = (fun _ => 0) ∧
    (∀ p ∈ evs, p.1 < τ ∧ x.event p.1 = some p.2 ∧
      ((p.2.ctx = c₁ ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
    (∀ j e, x.event j = some e →
      ((e.ctx = c₁ ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ → (j, e) ∈ evs)

theorem fold_act_none {decl : Decl} {code : Code} {hw : Hw} {x : Execution} {c' c₁ τ d cell w : Nat} {rd : Bool}
    (hact : decl.outside c' = false) (hout1 : decl.outside c₁ = true)
    (hevtick : x.event τ = some (.tick c' d rd))
    (hevtouch : x.event (τ + 1) = some (.touch c' cell w))
    (hfold : FoldInv x code hw c₁ τ) : FoldInv x code hw c₁ (τ + 1 + 1) := by
  obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfold
  refine ⟨t', evs, hfold', hreg', hlab', fun p hp => ⟨by have h1 := (hmem' p hp).1; omega,
    (hmem' p hp).2.1, (hmem' p hp).2.2⟩, ?_⟩
  intro j e' he' hcond hj1
  rcases (show j < τ ∨ j = τ ∨ j = τ + 1 from by omega) with hj | rfl | rfl
  · exact hcomp' j e' he' hcond hj
  · have hee := Option.some.inj (he'.symm.trans hevtick)
    subst hee
    have hcc : c' = c₁ := by
      rcases hcond with ⟨h1, -⟩ | h1 | h1
      · exact h1
      · cases h1
      · cases h1
    rw [hcc] at hact
    rw [hout1] at hact
    cases hact
  · have hee := Option.some.inj (he'.symm.trans hevtouch)
    subst hee
    have hcc : c' = c₁ := by
      rcases hcond with ⟨h1, -⟩ | h1 | h1
      · exact h1
      · cases h1
      · cases h1
    rw [hcc] at hact
    rw [hout1] at hact
    cases hact

theorem fold_act_some {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    {dR : Option (Nat × Nat)} {c' c₁ τ d cell w : Nat} {rd : Bool} {r : Step}
    (hact : decl.outside c' = false) (hout1 : decl.outside c₁ = true)
    (hevτ : (readX dom dR run).event τ = some (readStep ((State.empty dom dR).after (run.take τ))
      (readRun (State.empty dom dR) [] (run.take τ)) r))
    (hevtick : (readX dom dR run).event (τ + 1) = some (.tick c' d rd))
    (hevtouch : (readX dom dR run).event (τ + 1 + 1) = some (.touch c' cell w))
    (hctx : (readStep ((State.empty dom dR).after (run.take τ))
      (readRun (State.empty dom dR) [] (run.take τ)) r).ctx = c')
    (hfold : FoldInv (readX dom dR run) code hw c₁ τ) :
    FoldInv (readX dom dR run) code hw c₁ (τ + 1 + 1 + 1) := by
  obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfold
  by_cases hcrash : r = .crash
  · subst hcrash
    refine ⟨TCtl.init code c₁, evs ++ [(τ, .crash)],
      ctrlFold_append hfold' (CtrlFold.cons (CtrlStep.crash (t' := TCtl.init code c₁) (Or.inr rfl)) CtrlFold.nil),
      rfl, rfl, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem' p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨by omega, hevτ, Or.inr (Or.inl rfl)⟩
    · intro j e' he' hcond hj1
      rcases (show j < τ ∨ j = τ ∨ j = τ + 1 ∨ j = τ + 1 + 1 from by omega) with hj | rfl | rfl | rfl
      · exact List.mem_append_left _ (hcomp' j e' he' hcond hj)
      · have hee : e' = .crash := Option.some.inj (he'.symm.trans hevτ)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · have hee := Option.some.inj (he'.symm.trans hevtick)
        subst hee
        have hcc : c' = c₁ := by
          rcases hcond with ⟨h1, -⟩ | h1 | h1
          · exact h1
          · cases h1
          · cases h1
        rw [hcc] at hact
        rw [hout1] at hact
        cases hact
      · have hee := Option.some.inj (he'.symm.trans hevtouch)
        subst hee
        have hcc : c' = c₁ := by
          rcases hcond with ⟨h1, -⟩ | h1 | h1
          · exact h1
          · cases h1
          · cases h1
        rw [hcc] at hact
        rw [hout1] at hact
        cases hact
  by_cases hcwarm : r = .crashWarm
  · subst hcwarm
    refine ⟨TCtl.init code c₁, evs ++ [(τ, .crashWarm)],
      ctrlFold_append hfold' (CtrlFold.cons (CtrlStep.crashWarm (t' := TCtl.init code c₁) (Or.inr rfl)) CtrlFold.nil),
      rfl, rfl, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem' p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨by omega, hevτ, Or.inr (Or.inr rfl)⟩
    · intro j e' he' hcond hj1
      rcases (show j < τ ∨ j = τ ∨ j = τ + 1 ∨ j = τ + 1 + 1 from by omega) with hj | rfl | rfl | rfl
      · exact List.mem_append_left _ (hcomp' j e' he' hcond hj)
      · have hee : e' = .crashWarm := Option.some.inj (he'.symm.trans hevτ)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · have hee := Option.some.inj (he'.symm.trans hevtick)
        subst hee
        have hcc : c' = c₁ := by
          rcases hcond with ⟨h1, -⟩ | h1 | h1
          · exact h1
          · cases h1
          · cases h1
        rw [hcc] at hact
        rw [hout1] at hact
        cases hact
      · have hee := Option.some.inj (he'.symm.trans hevtouch)
        subst hee
        have hcc : c' = c₁ := by
          rcases hcond with ⟨h1, -⟩ | h1 | h1
          · exact h1
          · cases h1
          · cases h1
        rw [hcc] at hact
        rw [hout1] at hact
        cases hact
  refine ⟨t', evs, hfold', hreg', hlab', fun p hp => ⟨by have h1 := (hmem' p hp).1; omega,
    (hmem' p hp).2.1, (hmem' p hp).2.2⟩, ?_⟩
  intro j e' he' hcond hj1
  rcases (show j < τ ∨ j = τ ∨ j = τ + 1 ∨ j = τ + 1 + 1 from by omega) with hj | rfl | rfl | rfl
  · exact hcomp' j e' he' hcond hj
  · have hee :=
      Option.some.inj (he'.symm.trans hevτ)
    subst hee
    have hcc : c' = c₁ := by
      rcases hcond with ⟨h1, -⟩ | h1 | h1
      · rw [hctx] at h1
        exact h1
      · exfalso
        cases r <;> first | exact absurd rfl hcrash | exact absurd rfl hcwarm | (cases h1)
      · exfalso
        cases r <;> first | exact absurd rfl hcrash | exact absurd rfl hcwarm | (cases h1)
    rw [hcc] at hact
    rw [hout1] at hact
    cases hact
  · have hee := Option.some.inj (he'.symm.trans hevtick)
    subst hee
    have hcc : c' = c₁ := by
      rcases hcond with ⟨h1, -⟩ | h1 | h1
      · exact h1
      · cases h1
      · cases h1
    rw [hcc] at hact
    rw [hout1] at hact
    cases hact
  · have hee := Option.some.inj (he'.symm.trans hevtouch)
    subst hee
    have hcc : c' = c₁ := by
      rcases hcond with ⟨h1, -⟩ | h1 | h1
      · exact h1
      · cases h1
      · cases h1
    rw [hcc] at hact
    rw [hout1] at hact
    cases hact

theorem fold_env {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    {dR : Option (Nat × Nat)} {c₁ τ : Nat} {r : Step}
    (hout1 : decl.outside c₁ = true)
    (hevτ : (readX dom dR run).event τ = some (readStep ((State.empty dom dR).after (run.take τ))
      (readRun (State.empty dom dR) [] (run.take τ)) r))
    (hfold : FoldInv (readX dom dR run) code hw c₁ τ) :
    FoldInv (readX dom dR run) code hw c₁ (τ + 1) := by
  obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfold
  by_cases hcrash : r = .crash
  · subst hcrash
    refine ⟨TCtl.init code c₁, evs ++ [(τ, .crash)],
      ctrlFold_append hfold' (CtrlFold.cons (CtrlStep.crash (t' := TCtl.init code c₁) (Or.inr rfl)) CtrlFold.nil),
      rfl, rfl, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem' p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨by omega, hevτ, Or.inr (Or.inl rfl)⟩
    · intro j e' he' hcond hj1
      rcases (show j < τ ∨ j = τ from by omega) with hj | rfl
      · exact List.mem_append_left _ (hcomp' j e' he' hcond hj)
      · have hee : e' = .crash := Option.some.inj (he'.symm.trans hevτ)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  by_cases hcwarm : r = .crashWarm
  · subst hcwarm
    refine ⟨TCtl.init code c₁, evs ++ [(τ, .crashWarm)],
      ctrlFold_append hfold' (CtrlFold.cons (CtrlStep.crashWarm (t' := TCtl.init code c₁) (Or.inr rfl)) CtrlFold.nil),
      rfl, rfl, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem' p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨by omega, hevτ, Or.inr (Or.inr rfl)⟩
    · intro j e' he' hcond hj1
      rcases (show j < τ ∨ j = τ from by omega) with hj | rfl
      · exact List.mem_append_left _ (hcomp' j e' he' hcond hj)
      · have hee : e' = .crashWarm := Option.some.inj (he'.symm.trans hevτ)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  by_cases hrd : ∃ o, r = .resetDev o
  · obtain ⟨o, rfl⟩ := hrd
    by_cases ho1 : c₁ = o
    · subst ho1
      refine ⟨TCtl.init code c₁, evs ++ [(τ, .resetDev c₁)],
        ctrlFold_append hfold' (CtrlFold.cons CtrlStep.resetDev CtrlFold.nil),
        rfl, rfl, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨h1, h2, h3⟩ := hmem' p hp
          exact ⟨by omega, h2, h3⟩
        · rw [List.mem_singleton.mp hp]
          exact ⟨by omega, hevτ, Or.inl ⟨rfl, rfl⟩⟩
      · intro j e' he' hcond hj1
        rcases (show j < τ ∨ j = τ from by omega) with hj | rfl
        · exact List.mem_append_left _ (hcomp' j e' he' hcond hj)
        · have hee : e' = .resetDev c₁ := Option.some.inj (he'.symm.trans hevτ)
          subst hee
          exact List.mem_append_right _ (List.mem_singleton_self _)
    · refine ⟨t', evs, hfold', hreg', hlab', fun p hp => ⟨by have h1 := (hmem' p hp).1; omega,
        (hmem' p hp).2.1, (hmem' p hp).2.2⟩, ?_⟩
      intro j e' he' hcond hj1
      rcases (show j < τ ∨ j = τ from by omega) with hj | rfl
      · exact hcomp' j e' he' hcond hj
      · have hee : e' = .resetDev o := Option.some.inj (he'.symm.trans hevτ)
        subst hee
        have hcc : o = c₁ := by
          rcases hcond with ⟨h1, -⟩ | h1 | h1
          · exact h1
          · cases h1
          · cases h1
        exact (ho1 hcc.symm).elim
  by_cases hmine : Mine c₁ (readStep ((State.empty dom dR).after (run.take τ))
      (readRun (State.empty dom dR) [] (run.take τ)) r)
  · rcases hmine with ⟨hctx, hofhw⟩ | hcr
    · refine ⟨t', evs ++ [(τ, readStep ((State.empty dom dR).after (run.take τ))
          (readRun (State.empty dom dR) [] (run.take τ)) r)],
        ctrlFold_append hfold' (CtrlFold.cons (CtrlStep.envAct hctx hofhw) CtrlFold.nil),
        hreg', hlab', ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨h1, h2, h3⟩ := hmem' p hp
          exact ⟨by omega, h2, h3⟩
        · rw [List.mem_singleton.mp hp]
          exact ⟨by omega, hevτ, Or.inl ⟨hctx, hofhw⟩⟩
      · intro j e' he' hcond hj1
        rcases (show j < τ ∨ j = τ from by omega) with hj | rfl
        · exact List.mem_append_left _ (hcomp' j e' he' hcond hj)
        · have hee :=
            Option.some.inj (he'.symm.trans hevτ)
          subst hee
          exact List.mem_append_right _ (List.mem_singleton_self _)
    · exfalso
      cases r <;> first | exact absurd rfl hcrash | exact absurd rfl hcwarm | cases hcr
  · refine ⟨t', evs, hfold', hreg', hlab', fun p hp => ⟨by have h1 := (hmem' p hp).1; omega,
      (hmem' p hp).2.1, (hmem' p hp).2.2⟩, ?_⟩
    intro j e' he' hcond hj1
    rcases (show j < τ ∨ j = τ from by omega) with hj | rfl
    · exact hcomp' j e' he' hcond hj
    · have hee :=
        Option.some.inj (he'.symm.trans hevτ)
      subst hee
      have hm : Mine c₁ (readStep ((State.empty dom dR).after (run.take j))
          (readRun (State.empty dom dR) [] (run.take j)) r) := by
        rcases hcond with ⟨h1, h2⟩ | h1 | h1
        · exact Or.inl ⟨h1, h2⟩
        · exfalso
          cases r <;> first | exact absurd rfl hcrash | exact absurd rfl hcwarm | (cases h1)
        · exfalso
          cases r <;> first | exact absurd rfl hcrash | exact absurd rfl hcwarm | (cases h1)
      exact (hmine hm).elim

/-- The outside fold over a step whose event is not `c₁`'s: unchanged. -/
theorem fold_other {decl : Decl} {code : Code} {hw : Hw} {x : Execution} {c₁ τ : Nat}
    (hout1 : decl.outside c₁ = true)
    (hnotmine : ∀ e, x.event τ = some e → ¬ Mine c₁ e)
    (hfold : FoldInv x code hw c₁ τ) : FoldInv x code hw c₁ (τ + 1) := by
  obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfold
  have hCond : ∀ {e : Ev}, ((e.ctx = c₁ ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) →
      Mine c₁ e := by
    intro e h
    rcases h with ⟨h1, h2⟩ | rfl | rfl
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr rfl
    · exact Or.inr rfl
  refine ⟨t', evs, hfold', hreg', hlab', fun p hp => ⟨by have h1 := (hmem' p hp).1; omega,
    (hmem' p hp).2.1, (hmem' p hp).2.2⟩, ?_⟩
  intro j e' he' hcond hj1
  rcases (show j < τ ∨ j = τ from by omega) with hj | rfl
  · exact hcomp' j e' he' hcond hj
  · exact absurd (hCond hcond) (hnotmine e' he')

/-- The simulation invariant over one environment step, for every program context. -/
theorem upd_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  show (if a = a then b else f a) = b
  rw [if_pos rfl]

theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) : upd f a b x = f x := by
  by_cases hxa : x = a
  · subst hxa; exact absurd rfl h
  · simp only [upd, hxa, ite_false]

theorem simInv_env {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {τ : Nat} {u : CSys} {r : Step} {ctl' : Ctx → Ctl}
    (hτl : τ < run.length) (hrun : run[τ] = r)
    (ho : OutsideStep decl hw hw.confined hw.faults hw.crashes u.ref r)
    (hnd : ((r = .crash ∨ r = .crashWarm) → RestartCtlOk code ctl') ∧
      (r ≠ .crash ∧ r ≠ .crashWarm → ctl' = afterOutside code r u.ctl)) :
    ∀ c₁, decl.outside c₁ = false → SimInv code hw dom dR run c₁ τ u →
      SimInv code hw dom dR run c₁ (τ + 1) ⟨r.apply u.ref, ctl', u.uarch, u.timeline⟩ := by
  intro c₁ hc₁ hinv
  have he : (readX dom dR run).event τ = some (readStep ((State.empty dom dR).after (run.take τ))
      (readRun (State.empty dom dR) [] (run.take τ)) r) := readX_at hτl hrun
  have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
  cases r with
  | recv c'' m =>
    by_cases hcc : c₁ = c''
    · subst hcc
      exact simInv_answer hτs he (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) _) rfl hinv
    · refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
      rw [he] at he'
      rw [← Option.some.inj he']
      exact not_mine (Ne.symm hcc) rfl
  | access o cap ev a dur =>
    obtain ⟨hout, _, _, hctxo, _⟩ := ho
    have hoc : o ≠ c₁ := fun h => by rw [h, hc₁] at hout; cases hout
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    refine not_mine ?_ rfl
    show ev.ctx ≠ c₁
    rw [hctxo]
    exact hoc
  | alloc o base size label kind purpose dur layout exec shp =>
    have hout := ho.1
    have hoc : o ≠ c₁ := fun h => by rw [h, hc₁] at hout; cases hout
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine hoc rfl
  | allocFresh o base size label kind purpose dur layout exec shp content =>
    have hout := ho.1
    have hoc : o ≠ c₁ := fun h => by rw [h, hc₁] at hout; cases hout
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine hoc rfl
  | grant o d cap a =>
    have hout := ho.1
    have hoc : o ≠ c₁ := fun h => by rw [h, hc₁] at hout; cases hout
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine hoc rfl
  | share o d cap =>
    have hout := ho.1
    have hoc : o ≠ c₁ := fun h => by rw [h, hc₁] at hout; cases hout
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine hoc rfl
  | crash =>
    obtain ⟨t', hr, hrel⟩ := ctlRel_restart (readRun (State.empty dom dR) [] run) code c₁ (τ + 1)
      ctl' (hnd.1 (Or.inl rfl))
    exact simInv_crash (u := u) hR.wf.domain hτs he hr hrel rfl hinv
  | crashWarm =>
    obtain ⟨t', hr, hrel⟩ := ctlRel_restart (readRun (State.empty dom dR) [] run) code c₁ (τ + 1)
      ctl' (hnd.1 (Or.inr rfl))
    exact simInv_crashWarm (u := u) hR.wf.domain hτs he hr hrel rfl hinv
  | fault l v =>
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | writeBack l =>
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | preempt o c' =>
    have hout := ho.1
    have hoc : o ≠ c₁ := fun h => by rw [h, hc₁] at hout; cases hout
    have hev : ∀ e, (readX dom dR run).event τ = some e → ¬ Mine c₁ e := by
      intro e' he'
      rw [he] at he'
      rw [← Option.some.inj he']
      exact not_mine hoc rfl
    by_cases hc' : c₁ = c'
    · subst hc'
      have hctl1 : ctl' c₁ = u.ctl c₁ :=
        congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁
      rcases hinv with ⟨t, hup, hown, hrel⟩ | ⟨he2, τs, t, dm, hlt, hup, hS, hreg0, hlab0⟩
      · refine Or.inl ⟨t, Upto.other hup hev, hown, ?_⟩
        change CtlRel (readRun (State.empty dom dR) [] run) c₁ (τ + 1) (ctl' c₁) t
        rw [hctl1]
        refine hrel.mono (Nat.le_succ τ) fun k h1 h2 hk => ?_
        have hkτ : k = τ := by omega
        subst hkτ
        exact hev _ hk (Or.inr rfl)
      · exact Or.inr ⟨upd_self _ _ _, τs, t, dm, by omega, hup,
          { hS with rest := Stopped.other hS.rest hev }, by change (ctl' c₁).reg = (fun _ => 0); rw [hctl1]; exact hreg0, by change (ctl' c₁).lab = (fun _ => 0); rw [hctl1]; exact hlab0⟩
    · refine simInv_other (u := u) hev (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) ?_ hinv
      exact upd_other _ _ hc'
  | devWrite o via ev =>
    obtain ⟨hout, _, _, _, hctxo, _⟩ := ho
    have hoc : o ≠ c₁ := fun h => by rw [h, hc₁] at hout; cases hout
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    refine not_mine ?_ rfl
    show ev.ctx ≠ c₁
    rw [hctxo]
    exact hoc
  | drainDev l =>
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | flushDev o loc gen =>
    have hout : decl.outside o = true := ho
    have hoc : o ≠ c₁ := fun h => by rw [h, hc₁] at hout; cases hout
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine hoc rfl
  | resetDev d =>
    by_cases hd : c₁ = d
    · subst hd
      have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
      exact simInv_resetDev (u := u) hR.wf.domain hτs he ((congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁).trans (upd_self u.ctl c₁ (Ctl.init code c₁))) rfl hinv
    · refine simInv_other (fun e' he' => ?_) ((congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁).trans (upd_other u.ctl (Ctl.init code d) hd)) rfl hinv
      rw [he] at he'
      rw [← Option.some.inj he']
      exact not_mine (fun h => hd h.symm) rfl
  | undRead l =>
    refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | undWrite l v =>
    refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | undReg o pc r v cap npc => exact (ho : False).elim
  | copyOut l =>
    refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | physObs l =>
    refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | undRegRead o r' v =>
    refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | aliasPage virt phys size =>
    refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | physObsCF o pc nxt =>
    refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | hwFlip k v =>
    refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | fork snap =>
    refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | drainDevTo c via ev v =>
    refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c₁) rfl hinv
    rw [he] at he'
    rw [← Option.some.inj he']
    exact not_mine_hw rfl rfl
  | _ => exact (ho : False).elim

end Gabbro.Core.AB
