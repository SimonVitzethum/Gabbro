module

public import Core.Lang.M0a.Proofs.A.Guarantees

/-
  The guarantees of machine A in the terms of the goal, for every model with the checker and the elaboration of the
  stage: from the start of the text, from every free start, and what a run is between two crashes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- An accepted text on selected hardware, as the proofs of the stage take it. -/
theorem accepted_text {M : CodeModel} (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
    {t : String} {hw : Hw} (h : M.accepts t = true) (hr : M.rowsHold t hw) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ M.code p.text = elaborateText p.text ∧ Selected p.text hw := by
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  refine ⟨p, hp, rfl, ?_, hr.1, hr.2.1, hr.2.2.2.2.2.2.trans (he _).2⟩
  rw [CodeModel.code, hp.headed.devices, (he _).1]
  rfl

section model

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)

include ha he

/-- The guarantees of A for every run from the start of an accepted text. -/
theorem aGuarantees : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ {es u},
    ReachesBy (M.step p h) (M.init p) es u → WithinEnvelope (M.decl p) es → M.AGuarantees p h es := by
  intro t hw h1 h2 _ es u h3 _
  obtain ⟨p, hp, rfl, hcode, hw'⟩ := accepted_text ha he h1 h2
  rw [CodeModel.step, CodeModel.init, hcode] at h3
  exact ((hp.init hw).guarantees hp hw' h3).2

/-- The guarantees of A for every run from a free start. -/
theorem aGuaranteesFrom : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
      s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl → ∀ {es u},
        ReachesBy (M.step p h) ⟨s, ctl, ua, []⟩ es u → WithinEnvelope (M.decl p) es → M.AGuaranteesFrom p h s es := by
  intro t hw h1 h2 _ s ctl ua h5 h6 h7 h8 es u h3 _
  obtain ⟨p, hp, rfl, hcode, hw'⟩ := accepted_text ha he h1 h2
  rw [hcode] at h8
  rw [CodeModel.step, hcode] at h3
  obtain ⟨h9, _, h10⟩ := (hp.free hw h5 h6 h7 h8).guarantees hp hw' h3
  exact ⟨h9 _, h10⟩

/-- Preservation with crashes: for every accepted text there is a program whose core text it is, and on every hardware
    with the selected rows each stretch of a run without a crash, from the start or from a crash on, does the exchanges
    of a run of the program from its beginning, and never goes wrong. -/
theorem model_between {t : String} (h : M.accepts t = true) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ (p.code.alone = true → ∀ hw, M.rowsHold t hw → ∀ u₀,
      (u₀ = M.init t ∨ ∃ s ctl ua, u₀ = ⟨s, ctl, ua, []⟩ ∧
        AdmissibleStart s ∧ s.dom = M.initDom t ∧ s.durRegion = durableOfText t ∧ AdmissibleCtl (M.code t) ctl) →
      ∀ es es' v w, ReachesBy (M.step t hw) u₀ es v → (∀ e, es.getLast? = some e → Crash e) →
        ReachesBy (M.step t hw) v es' w → (∀ e ∈ es', ¬ Crash e) →
        ∃ tr o, Goes (M.code t) (M.decl t) hw es'.length v tr w ∧ p.Runs p.number tr o ∧ o ≠ .wrong ∧
          (w.ref.ended 0 = true → o.over)) := by
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  refine ⟨p, hp, rfl, fun hc hw hr u₀ h0 es es' v w h1 h2 h3 h4 => ?_⟩
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, (he _).1]
    rfl
  have hw' : Selected p.text hw := selected he hr
  rw [CodeModel.step, hcode] at h1 h3
  rw [hcode]
  have hs : Starts p hw u₀ := by
    rcases h0 with rfl | ⟨s, ctl, ua, rfl, h5, h6, h7, h8⟩
    · rw [CodeModel.init, hcode]
      exact hp.init hw
    · rw [hcode] at h8
      exact hp.free hw h5 h6 h7 h8
  exact hs.between ⟨hp, hc⟩ hw' h1 h2 h3 h4

end model

end Gabbro.Core.Lang.M0a
