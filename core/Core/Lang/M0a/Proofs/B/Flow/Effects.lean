module

public import Core.Lang.M0a.Proofs.Decls.Single
public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Lang.M0a.Proofs.A.Effects

/-
  The effects of B follow the sites of the text (`goal_effectsB`, `goal_effectsBFrom`): an instruction of the stage
  names its effect, and every event it emits is that effect.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
  (hsite : ∀ p pc, M.siteOf p pc = siteOfAddr p pc)
include ha he hsite

/-- The effects of B follow the sites, from the canonical start. -/
theorem goal_effectsB : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl p).outside (sitesOf p) (M.siteOf p) (deviceCtx p) := by
  intro t h hac hr _ _
  obtain ⟨p, hp, rfl, hs, hc, -⟩ := on_text M ha he hac hr
  rw [hc, funext (hsite p.text)]
  exact effects_alwaysB _ _ _ _ _

/-- The effects of B follow the sites, from every free start. -/
theorem goal_effectsBFrom : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 →
      EffectsFaithfulB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p).outside (sitesOf p) (M.siteOf p)
        (deviceCtx p) := by
  intro t h hac hr _ _ t0 img ua0 _
  obtain ⟨p, hp, rfl, hs, hc, -⟩ := on_text M ha he hac hr
  rw [hc, funext (hsite p.text)]
  exact effects_alwaysB _ _ _ _ _

end Gabbro.Core.Lang.M0a
