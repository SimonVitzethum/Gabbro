module

public import Core.Lang.M0a.Proofs.Decls.Single
public import Core.Lang.M0a.Proofs.B.Flow.Addresses
public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Lang.M0a.Proofs.A.Effects

/-
  The effects of B follow the sites of the text (`goal_effectsB`, `goal_effectsBFrom`): an instruction of the stage
  names its effect, and every event it emits is that effect.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable {x : Execution} {hw : Hw} {p : Prog} {t t' : TCtl} {ins : Instr} {c : Ctx} {n : Nat}

/-- The event an instruction of the stage emits has the effect the instruction names. -/
theorem effect_names (hz : hw.zeroesFresh = true) (hi : TeamForm ins)
    (hn : ∀ n, ins ≠ .mark n ∧ ins ≠ .require n) {dur : Instr → Nat} {e : Ev}
    (h : Axiomatic.Emits x hw dur c n t ins e t') : e.effect = ins.names := by
  cases h with
  | allocSFresh _ _ _ _ _ _ _ _ _ _ _ _ h => rw [hz] at h; cases h
  | mark n => exact ((hn n).1 rfl).elim
  | require n => exact ((hn n).2 rfl).elim
  | _ => first | rfl | exact hi.elim

/-- An instruction that names an effect is not silent. -/
theorem silent_names {f : Nat → Nat → Nat} (h : Axiomatic.Silent x f c n t ins t') : ins.names = none := by
  cases h <;> rfl

/-- The sites of the text of a program and the addresses that perform them correspond. -/
theorem Prog.sites (p : Prog) : (∀ s, s < (sitesOf p.text).length → ∃ pc, siteOfAddr p.text pc = some s) ∧
    (∀ pc pc' s, siteOfAddr p.text pc = some s → siteOfAddr p.text pc' = some s → pc = pc') ∧
    ∀ pc ins, (elaborateText p.text).instr pc = some ins → (siteOfAddr p.text pc = none ∧ ins.names = none) ∨
      ∃ s ef, siteOfAddr p.text pc = some s ∧ (sitesOf p.text)[s]? = some [ef] ∧ ins.names = some ef :=
  sites_core headLines_ne p.whole

/-- The effect leg of B over any executions of the text of a program. -/
theorem effects_kept (hp : p.Ok) (hs : Selected p.text hw) (E : Execution → Prop) (out dev : Ctx → Bool) :
    EffectsFaithfulB E (elaborateText p.text) hw out (sitesOf p.text) (siteOfAddr p.text) dev := by
  obtain ⟨h1, h2, h3⟩ := p.sites
  refine ⟨h1, h2, fun x _ c evs u rest ins _ _ _ _ t0 _ _ _ hi => ?_⟩
  have hf := (Prog.heldForm hi).team
  have hz := (hp.calm hs).zeroes
  rcases h3 _ _ hi with ⟨h4, h5⟩ | ⟨s, ef, h4, h5, h6⟩
  · refine ⟨fun w i e t' ef hem hef => ?_, fun s es hs => (by rw [h4] at hs; cases hs)⟩
    rw [effect_names hz hf (Prog.pointless hi) hem, h5] at hef
    cases hef
  · refine ⟨fun w i e t' ef' hem hef => ?_, fun s' es hs hes => ?_⟩
    · rw [effect_names hz hf (Prog.pointless hi) hem, h6] at hef
      cases hef
      exact ⟨s, [ef], h4, h5, List.mem_singleton.mpr rfl⟩
    · cases h4.symm.trans hs
      cases h5.symm.trans hes
      refine ⟨fun h => (by rw [h] at h6; cases h6), fun t' h => ?_, fun w i e t' hem =>
        ⟨ef, (effect_names hz hf (Prog.pointless hi) hem).trans h6, List.mem_singleton.mpr rfl⟩⟩
      rw [silent_names h] at h6
      cases h6

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)
  (hsite : ∀ p pc, M.siteOf p pc = siteOfAddr p pc)
include ha he hsite

/-- The effects of B follow the sites, from the canonical start. -/
theorem goal_effectsB : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl p).outside (sitesOf p) (M.siteOf p) (deviceCtx p) := by
  intro t h hac hr _ _
  obtain ⟨p, hp, rfl, hs, hc, -⟩ := on_text M ha he hac hr
  rw [hc, funext (hsite p.text)]
  exact effects_kept hp.toOk hs _ _ _

/-- The effects of B follow the sites, from every free start. -/
theorem goal_effectsBFrom : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 →
      EffectsFaithfulB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p).outside (sitesOf p) (M.siteOf p)
        (deviceCtx p) := by
  intro t h hac hr _ _ t0 img ua0 _
  obtain ⟨p, hp, rfl, hs, hc, -⟩ := on_text M ha he hac hr
  rw [hc, funext (hsite p.text)]
  exact effects_kept hp.toOk hs _ _ _

end Gabbro.Core.Lang.M0a
