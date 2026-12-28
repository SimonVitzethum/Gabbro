module

public import Core.Lang.M0a.Proofs.Front.Held
public import Core.Lang.M0a.Proofs.A.Shadow.Current
public import Core.Lang.M0a.Proofs.A.Model
public import Core.Lang.M0a.Proofs.Place.Sites

/-
  The effects of a run of an accepted text are those its text names, each at its line; and with the flow and the answer
  leg the three legs of the goal about effects on machine A.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

section model

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
  (hs : M.siteOf = siteOfAddr)

include ha he

theorem model_starts {t : String} {hw : Hw} (h : M.accepts t = true) (hr : M.rowsHold t hw) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ M.code p.text = elaborateText p.text ∧ Selected p.text hw ∧
      Starts p hw (M.init p.text) ∧
      ∀ s ctl ua, AdmissibleStart s → s.dom = M.initDom p.text → s.durRegion = durableOfText p.text →
        AdmissibleCtl (M.code p.text) ctl → Starts p hw ⟨s, ctl, ua, []⟩ := by
  obtain ⟨p, hp, rfl, hc, hw'⟩ := accepted_text ha he h hr
  refine ⟨p, hp, rfl, hc, hw', ?_, fun s ctl ua h5 h6 h7 h8 => ?_⟩
  · rw [CodeModel.init, hc]
    exact hp.init hw
  · rw [hc] at h8
    exact hp.free hw h5 h6 h7 h8

/-- The answer leg on A, from the start of the text. -/
theorem aAnswers : ∀ p h, M.accepts p → M.rowsHold p h →
    AnswersCurrent (M.step p h) (M.code p) (M.init p) (M.decl p) := by
  intro t hw h1 h2
  obtain ⟨p, hp, rfl, hc, hw', h3, _⟩ := model_starts M ha he h1 h2
  have := h3.current hp hw'
  rw [CodeModel.step, hc]
  exact this

/-- The answer leg on A, from every free start. -/
theorem aAnswersFrom : ∀ p h, M.accepts p → M.rowsHold p h → ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat),
    AdmissibleStart s → s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      AnswersCurrent (M.step p h) (M.code p) ⟨s, ctl, ua, []⟩ (M.decl p) := by
  intro t hw h1 h2 s ctl ua h5 h6 h7 h8
  obtain ⟨p, hp, rfl, hc, hw', _, h3⟩ := model_starts M ha he h1 h2
  have := (h3 s ctl ua h5 h6 h7 h8).current hp hw'
  rw [CodeModel.step, hc]
  exact this

include hs

/-- The effect and the flow leg on A, from the start of the text. -/
theorem aEffects : ∀ p h, M.accepts p → M.rowsHold p h →
    EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p) (deviceCtx p) ∧
      FlowsKept (M.step p h) (M.code p) h (M.decl p).level (M.decl p).channelLevel (M.init p) := by
  intro t hw h1 h2
  obtain ⟨p, hp, rfl, hc, hw', h3, _⟩ := model_starts M ha he h1 h2
  rw [CodeModel.step, hs]
  have h5 := h3.flows hp hw' (level := (M.decl p.text).level) (chan := (M.decl p.text).channelLevel)
  rw [hc]
  exact ⟨effects_always _ _ _ _ _, h5⟩

/-- The effect and the flow leg on A, from every free start. -/
theorem aEffectsFrom : ∀ p h, M.accepts p → M.rowsHold p h → ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat),
    AdmissibleStart s → s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      EffectsFaithful (M.step p h) ⟨s, ctl, ua, []⟩ (sitesOf p) (M.siteOf p) (deviceCtx p) ∧
        FlowsKept (M.step p h) (M.code p) h (M.decl p).level (M.decl p).channelLevel ⟨s, ctl, ua, []⟩ := by
  intro t hw h1 h2 s ctl ua h5 h6 h7 h8
  obtain ⟨p, hp, rfl, hc, hw', _, h3⟩ := model_starts M ha he h1 h2
  have h3 := h3 s ctl ua h5 h6 h7 h8
  rw [CodeModel.step, hs]
  have h5 := h3.flows hp hw' (level := (M.decl p.text).level) (chan := (M.decl p.text).channelLevel)
  rw [hc]
  exact ⟨effects_always _ _ _ _ _, h5⟩

end model

end Gabbro.Core.Lang.M0a
