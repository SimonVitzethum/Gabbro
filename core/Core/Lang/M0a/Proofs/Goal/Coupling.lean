module

public import Core.Lang.M0a.Proofs.Goal.Secret
public import Core.Lang.M0a.Proofs.Live.OnA
public import Core.Trusted.Proofs.AB.Run.Coupled

/-
  The coupling of the goal for the stage: every run of A of an accepted text, read event by event, is an execution of B,
  from the start of the text and from every free start. What it takes of A are A's guarantees, in the goal's wording.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)

include ha he

theorem goal_coupling (hA : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ {es u},
      ReachesBy (M.step p h) (M.init p) es u → WithinEnvelope (M.decl p) es → M.AGuarantees p h es) :
    ∀ p h, M.accepts p → M.rowsHold p h → ∀ x, M.execsA p h x → M.execsB p h x := by
  intro p h hp hr
  obtain ⟨q, hq, rfl, hs, -, -⟩ := model_text M ha he hp hr
  have hc := hq.calm hs
  exact AB.coupled M hc.coherent fun _ _ h1 =>
    (hA _ h hp hr hc.cpuFaults h1 (model_within M (model_ordered M ha hp) _)).1

theorem goal_couplingFree (hAf : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
      ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
        s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl → ∀ {es u},
          ReachesBy (M.step p h) ⟨s, ctl, ua, []⟩ es u → WithinEnvelope (M.decl p) es → M.AGuaranteesFrom p h s es) :
    ∀ p h, M.accepts p → M.rowsHold p h → ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat),
      AdmissibleStart s → s.dom = M.initDom p → s.durRegion = durableOfText p →
      AdmissibleCtl (M.code p) ctl → ∀ x, M.execsAFrom p h s ctl ua x →
      ∃ t0, CtlAgrees ctl t0 ∧ AdmissibleTCtl (M.code p) t0 ∧ M.execsBFrom p h t0 s.durable ua x := by
  intro p h hp hr s ctl ua h1 h2 h3 h4
  obtain ⟨q, hq, rfl, hs, -, hd⟩ := model_text M ha he hp hr
  have hc := hq.calm hs
  exact AB.coupled_free M hc.coherent hd h1 h2 h3 h4 fun _ _ h5 =>
    (hAf _ h hp hr hc.cpuFaults s ctl ua h1 h2 h3 h4 h5 (model_within M (model_ordered M ha hp) _)).1

end Gabbro.Core.Lang.M0a
