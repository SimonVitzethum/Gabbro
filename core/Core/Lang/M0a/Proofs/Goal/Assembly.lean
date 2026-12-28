module

public import Core.Lang.M0a.Proofs.A.Effects
public import Core.Lang.M0a.Proofs.B.Flow.Answers
public import Core.Lang.M0a.Proofs.B.Serial.Goal
public import Core.Lang.M0a.Proofs.B.Flow.Effects
public import Core.Lang.M0a.Proofs.B.Flow.Kept
public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Lang.M0a.Proofs.Live.OnA
public import Core.Lang.M0a.Proofs.Live.OnB
public import Core.Lang.M0a.Proofs.Image.OnA.Realises
public import Core.Lang.M0a.Proofs.Image.OnA.Ends
public import Core.Lang.M0a.Proofs.Image.Forward.Script.Whole
public import Core.Lang.M0a.Proofs.Goal.Bounded
public import Core.Lang.M0a.Proofs.Goal.Code
public import Core.Lang.M0a.Proofs.Goal.Compose
public import Core.Lang.M0a.Proofs.Goal.MachineS
public import Core.Lang.M0a.Proofs.Goal.System
public import Core.Lang.M0a.Proofs.Goal.Coupling
public import Core.Lang.M0a.Proofs.Goal.Entry
public import Core.Lang.M0a.Proofs.Goal.Portable
public import Core.Lang.M0a.Proofs.Goal.Secret

/-
  The legs of the goal put together (`legs_of`): they hold for every model with the checker, the elaboration, the
  sites, the loader and the forms of the stage, so for the model of the stage (`stage_legs`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

/-- Progress from every admissible start, on both machines. -/
theorem goal_progressFree (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) :
    ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
      ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
      AdmissibleStart s →
      s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      AdmissibleTCtl (M.code p) t0 →
      (∀ state label, IsInfRun (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ state label →
        FairRun (M.code p) (M.decl p) h state label → M.Progresses p state label ∧ M.Finishes p state label) ∧
      M.ContinuesFrom p h ⟨s, ctl, ua, []⟩ ∧
      ProgressesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.code p) h
        (fun c => (M.decl p).outside c || deviceCtx p c)
        (deviceCtx p) (M.decl p).delivers h.lineDelivered ∧
      FinishesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.code p) h
        (fun c => (M.decl p).outside c || deviceCtx p c)
        (deviceCtx p) (M.decl p).endless (M.decl p).delivers h.lineDelivered :=
    fun p h hp hr hf s ctl ua t0 img ua0 h1 h2 h3 h4 h5 =>
  let ⟨h6, h7⟩ := goal_progressAFree M ha he p h hp hr hf s ctl ua h1 h2 h3 h4
  ⟨fun state label h8 h9 => ⟨h6 state label h8 h9,
      goal_finishesAFree M ha he p h hp hr hf s ctl ua h1 h2 h3 h4 state label h8 h9⟩,
    h7, goal_progressBFree M ha he p h hp hr hf t0 img ua0 h5, goal_finishesBFree M ha he p h hp hr hf t0 img ua0⟩

/-- Effects, flows and current answers, from the canonical start and from every free one. -/
theorem goal_effects (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
    (hs : M.siteOf = siteOfAddr) :
    ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
      EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p)
        (deviceCtx p) ∧
      EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl p).outside (sitesOf p)
        (M.siteOf p) (deviceCtx p) ∧
      FlowsKept (M.step p h) (M.code p) h (M.decl p).level (M.decl p).channelLevel (M.init p) ∧
      FlowsKeptB (M.execsB p h) (M.code p) h (M.decl p).outside (M.decl p).level (M.decl p).channelLevel ∧
      AnswersCurrent (M.step p h) (M.code p) (M.init p) (M.decl p) ∧
        AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl p) := fun p h hp hr hf hc =>
  have h1 := aEffects M ha he hs p h hp hr
  ⟨h1.1, goal_effectsB M ha he (fun _ _ => by rw [hs]) p h hp hr hf hc, h1.2, goal_flowsB M ha he p h hp hr hf hc,
    aAnswers M ha he p h hp hr, goal_answersB M ha he p h hp hr hf hc⟩

theorem goal_effectsFree (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) (hs : M.siteOf = siteOfAddr) :
    ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
      ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
      AdmissibleStart s →
      s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      AdmissibleTCtl (M.code p) t0 →
      EffectsFaithful (M.step p h) ⟨s, ctl, ua, []⟩ (sitesOf p) (M.siteOf p) (deviceCtx p) ∧
      EffectsFaithfulB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p).outside (sitesOf p)
        (M.siteOf p) (deviceCtx p) ∧
      FlowsKept (M.step p h) (M.code p) h (M.decl p).level (M.decl p).channelLevel ⟨s, ctl, ua, []⟩ ∧
      FlowsKeptB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p).outside (M.decl p).level
        (M.decl p).channelLevel ∧
      AnswersCurrent (M.step p h) (M.code p) ⟨s, ctl, ua, []⟩ (M.decl p) ∧
      AnswersCurrentB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p) :=
  fun p h hp hr hf hc s ctl ua t0 img ua0 h2 h3 h4 h5 h6 =>
  have h1 := aEffectsFrom M ha he hs p h hp hr s ctl ua h2 h3 h4 h5
  ⟨h1.1, goal_effectsBFrom M ha he (fun _ _ => by rw [hs]) p h hp hr hf hc t0 img ua0 h6, h1.2,
    goal_flowsBFrom M ha he p h hp hr hf hc t0 img ua0 h6,
    aAnswersFrom M ha he p h hp hr s ctl ua h2 h3 h4 h5, goal_answersBFrom M ha he p h hp hr hf hc t0 img ua0 h6⟩

/-- The image of every accepted text realises it: machine S does what machine A does, and nothing else. -/
theorem goal_realises (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
    (hr : M.srules = srules) (ho : M.ownMemory = ownMemory) : ∀ t, M.accepts t → M.SRealises t := by
  intro t ht
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  cases hc : p.code.alone with
  | true => exact OnS.srealises M hr ho he ⟨hp, hc⟩
  | false => exact OnS.Script.crew_srealises M hr ho he hp hc

/-- Every leg of the goal holds for a model with the checker, the elaboration, the sites, the loader and the forms of
    the stage. No theorem of the goal: the stage is too small for `NonVacuous` (no durable region, no device), whose
    place is a later stage. -/
theorem legs_of (M : CodeModel)
    (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) (hsite : M.siteOf = siteOfAddr)
    (hrules : M.srules = srules) (hown : M.ownMemory = ownMemory) (hlock : M.lockMemory = lockMemory)
    (hload : M.loadFree = canonicalLoaderFreeCtl) : GabbroLegs M := by
  have guaranteesA := aGuarantees M ha he
  have guaranteesAFree := aGuaranteesFrom M ha he
  have guaranteesB := goal_B M ha he
  have guaranteesBFree := goal_BFrom M ha he
  exact ⟨goal_declsWellFormed M ha, goal_wellFormed M ha, goal_strip M ha, goal_admissibleStart M,
    goal_loader M hload, goal_elaborate M he, goal_always M ha,
    goal_clockRow M ha he, goal_durable M ha, goal_session M ha he, goal_noFaults M ha,
    goal_bounds M ha he, goal_randomRow M ha he, goal_guessRow M ha he, goal_keyRows M ha he, goal_secretRows M ha he,
    goal_confined M ha, goal_parties M ha, guaranteesA, guaranteesAFree, guaranteesB, guaranteesBFree,
    ⟨goal_coupling M ha he guaranteesA, goal_couplingFree M ha he guaranteesAFree⟩,
    goal_secure M he ha guaranteesA, goal_secureFree M he ha guaranteesAFree (goal_probFree M ha he),
    goal_refines M ha guaranteesA guaranteesAFree guaranteesB guaranteesBFree, goal_progressA M ha he,
    goal_continues M ha he, goal_progressB M ha he, goal_finishesA M ha he, goal_finishesB M ha he,
    goal_progressFree M ha he, goal_scOnlyB M ha he, goal_portable M ha he, goal_deterministic M ha, goal_probGuarantees M ha he, goal_shares M ha, goal_sharesFree M ha,
    goal_compose M ha, goal_composeFree M ha, goal_effects M ha he hsite,
    goal_effectsFree M ha he hsite, goal_faultsMasked M ha,
    goal_faultsMaskedFree M ha, goal_splits M hrules, goal_machineS M ha hrules hown hlock
      (goal_system M ha hrules hown),
    fun p hp => ⟨goal_osCatalogue M ha he p hp, goal_durableMappable M ha he p hp,
      (goal_image M ha hrules p hp).1, goal_realises M ha he hrules hown p hp, goal_entryBoundAll M ha he hrules p hp,
      goal_bounded M ha he p hp, goal_closed M ha he p hp,
      (goal_image M ha hrules p hp).2,
      goal_noAlloc M ha he p hp, goal_belowDevices M ha he p hp, goal_jumps M ha he p hp, goal_branches M ha he p hp,
      goal_lastInstr M ha he p hp⟩,
    goal_siteOf M hsite, goal_isolated M ha, goal_refinesB M ha guaranteesB guaranteesBFree, goal_clockPrefixA M,
    goal_clockPrefixB M, fun p _ hp hh => clockForwardA (goal_clockRow M ha he p hp) hh,
    fun p _ hp hh => clockForwardB (goal_clockRow M ha he p hp) hh,
    fun p _ hp hh t0 img ua0 _ => (clocksB_from (goal_clockRow M ha he p hp) hh t0 img ua0).imp_left
      fun h _ _ => h⟩

/-! The model of the stage meets the premises of `legs_of` about the model. -/

theorem stage_accepts : stage.accepts = accepts := rfl

theorem stage_elaborate : stage.elaborate = elaborateText := rfl

theorem stage_siteOf : stage.siteOf = siteOfAddr := rfl

theorem stage_srules : stage.srules = srules := rfl

theorem stage_ownMemory : stage.ownMemory = ownMemory :=
  have h : ∀ f g, ({ model template with ownMemory := f, lockMemory := g } : CodeModel).ownMemory = f :=
    fun _ _ => rfl
  h ownMemory lockMemory

theorem stage_lockMemory : stage.lockMemory = lockMemory :=
  have h : ∀ f g, ({ model template with ownMemory := f, lockMemory := g } : CodeModel).lockMemory = g :=
    fun _ _ => rfl
  h ownMemory lockMemory

theorem stage_loadFree : stage.loadFree = canonicalLoaderFreeCtl := rfl

/-- Every leg of the goal holds for the model of the stage. -/
theorem stage_legs : GabbroLegs stage :=
  legs_of stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) stage_siteOf stage_srules stage_ownMemory stage_lockMemory
    stage_loadFree

end Gabbro.Core.Lang.M0a
