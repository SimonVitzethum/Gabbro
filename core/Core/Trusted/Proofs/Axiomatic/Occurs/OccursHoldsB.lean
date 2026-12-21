module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursWellFormed
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursHoldsA

/-
  Handle ownership in the witness run: the contexts that act hold the handles they use. Handles that
  are never lost satisfy a strong no-loss lemma; handles that end in a losing event satisfy a bounded
  one, where the loss can only be the final event itself. Each use then holds its handle.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The granted handle is lost only by its grant, before its free at the switch approach. -/
theorem noLosesH1free : ∀ l, Hb occursX 14 l → Hb occursX l 43 → ¬ occursX.Loses 0 occursH1 l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, shp, hg⟩ | ⟨d, shp, hf⟩ | ⟨shp, hq⟩ | ⟨shp, hr⟩ | ⟨h0, shp, hp, hb, -⟩ | ⟨shp, he⟩ | hcr | hcw | hres | ⟨_, _, shp, hpe⟩ | ⟨d, shp, hsw⟩
  · obtain ⟨rfl, _, _, _, _, _⟩ := uniqGrant l 0 d occursH1 a shp hg
    exact (Nat.lt_irrefl 14) (occursHbForward 14 14 hsl)
  · rcases uniqFree l 0 occursH1 d shp hf with ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨rfl, -, -, -⟩ |
      ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ <;>
      first | cases hh | (have hf2 := occursHbForward _ _ hli; omega)
  · rcases uniqQuarantine l 0 occursH1 shp hq with ⟨-, -, hh⟩ | ⟨-, -, hh⟩ <;> cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursH1 shp hr
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqProtect l 0 h0 shp hp
    subst hh
    change (212 : Nat) = 116 at hb
    omega
  · rcases uniqEndCtx l 0 _ he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  · have := uniqCrash l hcr
    have := occursHbForward _ _ hsl
    omega
  · have := uniqCrashWarm l hcw
    have := occursHbForward _ _ hsl
    omega
  · exact False.elim (uniqResetDev l _ hres)
  · exact absurd (uniqPreempt _ _ _ _ shp hpe).2.2.1 (by decide)
  · obtain ⟨rfl, _, _⟩ := uniqSwitchDomain l 0 d shp hsw
    first | omega | (have hf2 := occursHbForward _ _ hli; omega)

/-- The erased handle is lost only by its free before the switch. -/
theorem noLosesHeFree : ∀ l, Hb occursX 6 l → Hb occursX l 44 → ¬ occursX.Loses 0 occursHe l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, shp, hg⟩ | ⟨d, shp, hf⟩ | ⟨shp, hq⟩ | ⟨shp, hr⟩ | ⟨h0, shp, hp, hb, -⟩ | ⟨shp, he⟩ | hcr | hcw | hres | ⟨_, _, shp, hpe⟩ | ⟨d, shp, hsw⟩
  · obtain ⟨_, _, _, hh, _, _⟩ := uniqGrant l 0 d occursHe a shp hg
    cases hh
  · rcases uniqFree l 0 occursHe d shp hf with ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ |
      ⟨rfl, -, -, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ <;>
      first | cases hh | (have hf2 := occursHbForward _ _ hli; omega)
  · rcases uniqQuarantine l 0 occursHe shp hq with ⟨-, -, hh⟩ | ⟨-, -, hh⟩ <;> cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursHe shp hr
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqProtect l 0 h0 shp hp
    subst hh
    change (212 : Nat) = 180 at hb
    omega
  · rcases uniqEndCtx l 0 _ he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  · have := uniqCrash l hcr
    have := occursHbForward _ _ hsl
    omega
  · have := uniqCrashWarm l hcw
    have := occursHbForward _ _ hsl
    omega
  · exact False.elim (uniqResetDev l _ hres)
  · exact absurd (uniqPreempt _ _ _ _ shp hpe).2.2.1 (by decide)
  · obtain ⟨rfl, _, _⟩ := uniqSwitchDomain l 0 d shp hsw
    first | omega | (have hf2 := occursHbForward _ _ hli; omega)

/-- The handle of the cell at 196 is lost only by its free before the switch. -/
theorem noLosesH196 : ∀ l, Hb occursX 7 l → Hb occursX l 45 → ¬ occursX.Loses 0 occursH196 l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, shp, hg⟩ | ⟨d, shp, hf⟩ | ⟨shp, hq⟩ | ⟨shp, hr⟩ | ⟨h0, shp, hp, hb, -⟩ | ⟨shp, he⟩ | hcr | hcw | hres | ⟨_, _, shp, hpe⟩ | ⟨d, shp, hsw⟩
  · obtain ⟨_, _, _, hh, _, _⟩ := uniqGrant l 0 d occursH196 a shp hg
    cases hh
  · rcases uniqFree l 0 occursH196 d shp hf with ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ |
      ⟨-, -, hh, -⟩ | ⟨rfl, -, -, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ <;>
      first | cases hh | (have hf2 := occursHbForward _ _ hli; omega)
  · rcases uniqQuarantine l 0 occursH196 shp hq with ⟨-, -, hh⟩ | ⟨-, -, hh⟩ <;> cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursH196 shp hr
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqProtect l 0 h0 shp hp
    subst hh
    change (212 : Nat) = 196 at hb
    omega
  · rcases uniqEndCtx l 0 _ he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  · have := uniqCrash l hcr
    have := occursHbForward _ _ hsl
    omega
  · have := uniqCrashWarm l hcw
    have := occursHbForward _ _ hsl
    omega
  · exact False.elim (uniqResetDev l _ hres)
  · exact absurd (uniqPreempt _ _ _ _ shp hpe).2.2.1 (by decide)
  · obtain ⟨rfl, _, _⟩ := uniqSwitchDomain l 0 d shp hsw
    first | omega | (have hf2 := occursHbForward _ _ hli; omega)

/-- The read-only protected handle is lost only by its free before the switch. -/
theorem noLosesHpR : ∀ l, Hb occursX 18 l → Hb occursX l 46 → ¬ occursX.Loses 0 occursHpR l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, shp, hg⟩ | ⟨d, shp, hf⟩ | ⟨shp, hq⟩ | ⟨shp, hr⟩ | ⟨h0, shp, hp, hb, -⟩ | ⟨shp, he⟩ | hcr | hcw | hres | ⟨_, _, shp, hpe⟩ | ⟨d, shp, hsw⟩
  · obtain ⟨_, _, _, hh, _, _⟩ := uniqGrant l 0 d occursHpR a shp hg
    cases hh
  · rcases uniqFree l 0 occursHpR d shp hf with ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ |
      ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ <;> cases hh
  · rcases uniqQuarantine l 0 occursHpR shp hq with ⟨-, -, hh⟩ | ⟨rfl, -, -⟩ <;>
      first | cases hh | (have hf2 := occursHbForward _ _ hli; omega)
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursHpR shp hr
    cases hh
  · obtain ⟨hl, -, hh⟩ := uniqProtect l 0 h0 shp hp
    subst hl
    exact (Nat.lt_irrefl 18) (occursHbForward 18 18 hsl)
  · rcases uniqEndCtx l 0 _ he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  · have := uniqCrash l hcr
    have := occursHbForward _ _ hsl
    omega
  · have := uniqCrashWarm l hcw
    have := occursHbForward _ _ hsl
    omega
  · exact False.elim (uniqResetDev l _ hres)
  · exact absurd (uniqPreempt _ _ _ _ shp hpe).2.2.1 (by decide)
  · obtain ⟨rfl, _, _⟩ := uniqSwitchDomain l 0 d shp hsw
    first | omega | (have hf2 := occursHbForward _ _ hli; omega)

/-- The key handle is lost only by its free before the switch. -/
theorem noLosesHkeyFree : ∀ l, Hb occursX 9 l → Hb occursX l 47 → ¬ occursX.Loses 0 occursHkey l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, shp, hg⟩ | ⟨d, shp, hf⟩ | ⟨shp, hq⟩ | ⟨shp, hr⟩ | ⟨h0, shp, hp, hb, -⟩ | ⟨shp, he⟩ | hcr | hcw | hres | ⟨_, _, shp, hpe⟩ | ⟨d, shp, hsw⟩
  · obtain ⟨_, _, _, hh, _, _⟩ := uniqGrant l 0 d occursHkey a shp hg
    cases hh
  · rcases uniqFree l 0 occursHkey d shp hf with ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ |
      ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨rfl, -, -, -⟩ | ⟨-, -, hh, -⟩ <;>
      first | cases hh | (have hf2 := occursHbForward _ _ hli; omega)
  · rcases uniqQuarantine l 0 occursHkey shp hq with ⟨-, -, hh⟩ | ⟨-, -, hh⟩ <;> cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursHkey shp hr
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqProtect l 0 h0 shp hp
    subst hh
    change (212 : Nat) = 300 at hb
    omega
  · rcases uniqEndCtx l 0 _ he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  · have := uniqCrash l hcr
    have := occursHbForward _ _ hsl
    omega
  · have := uniqCrashWarm l hcw
    have := occursHbForward _ _ hsl
    omega
  · exact False.elim (uniqResetDev l _ hres)
  · exact absurd (uniqPreempt _ _ _ _ shp hpe).2.2.1 (by decide)
  · obtain ⟨rfl, _, _⟩ := uniqSwitchDomain l 0 d shp hsw
    first | omega | (have hf2 := occursHbForward _ _ hli; omega)

/-- The handle of the cell at 500 is lost only by its free before the switch. -/
theorem noLosesH500 : ∀ l, Hb occursX 10 l → Hb occursX l 48 → ¬ occursX.Loses 0 occursH500 l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, shp, hg⟩ | ⟨d, shp, hf⟩ | ⟨shp, hq⟩ | ⟨shp, hr⟩ | ⟨h0, shp, hp, hb, -⟩ | ⟨shp, he⟩ | hcr | hcw | hres | ⟨_, _, shp, hpe⟩ | ⟨d, shp, hsw⟩
  · obtain ⟨_, _, _, hh, _, _⟩ := uniqGrant l 0 d occursH500 a shp hg
    cases hh
  · rcases uniqFree l 0 occursH500 d shp hf with ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ |
      ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨-, -, hh, -⟩ | ⟨rfl, -, -, -⟩ <;>
      first | cases hh | (have hf2 := occursHbForward _ _ hli; omega)
  · rcases uniqQuarantine l 0 occursH500 shp hq with ⟨-, -, hh⟩ | ⟨-, -, hh⟩ <;> cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursH500 shp hr
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqProtect l 0 h0 shp hp
    subst hh
    change (212 : Nat) = 500 at hb
    omega
  · rcases uniqEndCtx l 0 _ he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  · have := uniqCrash l hcr
    have := occursHbForward _ _ hsl
    omega
  · have := uniqCrashWarm l hcw
    have := occursHbForward _ _ hsl
    omega
  · exact False.elim (uniqResetDev l _ hres)
  · exact absurd (uniqPreempt _ _ _ _ shp hpe).2.2.1 (by decide)
  · obtain ⟨rfl, _, _⟩ := uniqSwitchDomain l 0 d shp hsw
    first | omega | (have hf2 := occursHbForward _ _ hli; omega)

theorem holdsH0free : occursX.Holds 0 occursH0 42 := by
  refine ⟨1, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesH0 l (Nat.lt_of_le_of_lt (Nat.zero_le _) (occursHbForward _ _ hsl))
      (by have b := occursHbForward _ _ hli; omega))

theorem holdsH1free : occursX.Holds 0 occursH1 43 := by
  refine ⟨14, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨0, none, 0, rfl⟩))
  · intro l hsl hli hlos
    exact absurd hlos (noLosesH1free l hsl hli)

theorem holdsHeFree : occursX.Holds 0 occursHe 44 := by
  refine ⟨6, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesHeFree l hsl hli)

theorem holdsH196free : occursX.Holds 0 occursH196 45 := by
  refine ⟨7, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesH196 l hsl hli)

theorem holdsHpRquar : occursX.Holds 0 occursHpR 46 := by
  refine ⟨18, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨occursHp, 0, rfl, rfl, rfl, rfl⟩))))
  · intro l hsl hli hlos
    exact absurd hlos (noLosesHpR l hsl hli)

theorem holdsHkeyFree : occursX.Holds 0 occursHkey 47 := by
  refine ⟨9, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .key, 5, 0, _, _, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesHkeyFree l hsl hli)

theorem holdsH500free : occursX.Holds 0 occursH500 48 := by
  refine ⟨10, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesH500 l hsl hli)

end Gabbro.Core.Axiomatic
