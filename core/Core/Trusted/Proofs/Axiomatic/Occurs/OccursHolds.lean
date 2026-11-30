module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursWellFormed

/-
  Handle ownership in the witness run: the contexts that act hold the handles they use. Handles that
  are never lost satisfy a strong no-loss lemma; handles that end in a losing event satisfy a bounded
  one, where the loss can only be the final event itself. Each use then holds its handle.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The plain handle is never lost. -/
theorem noLosesH0 : ∀ l, ¬ occursX.Loses 0 occursH0 l := by
  intro l h
  rcases h with ⟨d, a, hg⟩ | ⟨d, hf⟩ | hq | htb | hr | ⟨r, hp⟩ | he
  · obtain ⟨_, _, _, hh, _⟩ := uniqGrant l 0 d occursH0 a hg
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqFree l 0 occursH0 d hf
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqQuarantine l 0 occursH0 hq
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqTakeBack l 0 occursH0 htb
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursH0 hr
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqProtect l 0 occursH0 r hp
    cases hh
  · rcases uniqEndCtx l 0 he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

/-- The erased handle is never lost. -/
theorem noLosesHe : ∀ l, ¬ occursX.Loses 0 occursHe l := by
  intro l h
  rcases h with ⟨d, a, hg⟩ | ⟨d, hf⟩ | hq | htb | hr | ⟨r, hp⟩ | he
  · obtain ⟨_, _, _, hh, _⟩ := uniqGrant l 0 d occursHe a hg
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqFree l 0 occursHe d hf
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqQuarantine l 0 occursHe hq
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqTakeBack l 0 occursHe htb
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursHe hr
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqProtect l 0 occursHe r hp
    cases hh
  · rcases uniqEndCtx l 0 he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

/-- The key handle is never lost. -/
theorem noLosesHkey : ∀ l, ¬ occursX.Loses 0 occursHkey l := by
  intro l h
  rcases h with ⟨d, a, hg⟩ | ⟨d, hf⟩ | hq | htb | hr | ⟨r, hp⟩ | he
  · obtain ⟨_, _, _, hh, _⟩ := uniqGrant l 0 d occursHkey a hg
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqFree l 0 occursHkey d hf
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqQuarantine l 0 occursHkey hq
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqTakeBack l 0 occursHkey htb
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursHkey hr
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqProtect l 0 occursHkey r hp
    cases hh
  · rcases uniqEndCtx l 0 he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

/-- The device handle is never lost. -/
theorem noLosesHdev : ∀ l, ¬ occursX.Loses 0 occursHdev l := by
  intro l h
  rcases h with ⟨d, a, hg⟩ | ⟨d, hf⟩ | hq | htb | hr | ⟨r, hp⟩ | he
  · obtain ⟨_, _, _, hh, _⟩ := uniqGrant l 0 d occursHdev a hg
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqFree l 0 occursHdev d hf
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqQuarantine l 0 occursHdev hq
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqTakeBack l 0 occursHdev htb
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursHdev hr
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqProtect l 0 occursHdev r hp
    cases hh
  · rcases uniqEndCtx l 0 he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

/-- The granted handle is lost only by its grant. -/
theorem noLosesH1 : ∀ l, Hb occursX 2 l → Hb occursX l 14 → ¬ occursX.Loses 0 occursH1 l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, hg⟩ | ⟨d, hf⟩ | hq | htb | hr | ⟨r, hp⟩ | he
  · obtain ⟨rfl, _, _, _, _⟩ := uniqGrant l 0 d occursH1 a hg
    exact (Nat.lt_irrefl 14) (occursHbForward 14 14 hli)
  · obtain ⟨_, _, hh, _⟩ := uniqFree l 0 occursH1 d hf
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqQuarantine l 0 occursH1 hq
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqTakeBack l 0 occursH1 htb
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursH1 hr
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqProtect l 0 occursH1 r hp
    cases hh
  · rcases uniqEndCtx l 0 he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

/-- The quarantined handle is lost only by its quarantine. -/
theorem noLosesHq : ∀ l, Hb occursX 3 l → Hb occursX l 19 → ¬ occursX.Loses 0 occursHq l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, hg⟩ | ⟨d, hf⟩ | hq | htb | hr | ⟨r, hp⟩ | he
  · obtain ⟨_, _, _, hh, _⟩ := uniqGrant l 0 d occursHq a hg
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqFree l 0 occursHq d hf
    cases hh
  · obtain ⟨rfl, _, _⟩ := uniqQuarantine l 0 occursHq hq
    exact (Nat.lt_irrefl 19) (occursHbForward 19 19 hli)
  · obtain ⟨_, _, hh⟩ := uniqTakeBack l 0 occursHq htb
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursHq hr
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqProtect l 0 occursHq r hp
    cases hh
  · rcases uniqEndCtx l 0 he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

/-- The freed handle is lost only by its free. -/
theorem noLosesHf : ∀ l, Hb occursX 4 l → Hb occursX l 20 → ¬ occursX.Loses 0 occursHf l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, hg⟩ | ⟨d, hf⟩ | hq | htb | hr | ⟨r, hp⟩ | he
  · obtain ⟨_, _, _, hh, _⟩ := uniqGrant l 0 d occursHf a hg
    cases hh
  · obtain ⟨rfl, _, _, _⟩ := uniqFree l 0 occursHf d hf
    exact (Nat.lt_irrefl 20) (occursHbForward 20 20 hli)
  · obtain ⟨_, _, hh⟩ := uniqQuarantine l 0 occursHf hq
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqTakeBack l 0 occursHf htb
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursHf hr
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqProtect l 0 occursHf r hp
    cases hh
  · rcases uniqEndCtx l 0 he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

/-- The revoked handle is lost only by its revoke. -/
theorem noLosesHr : ∀ l, Hb occursX 5 l → Hb occursX l 21 → ¬ occursX.Loses 0 occursHr l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, hg⟩ | ⟨d, hf⟩ | hq | htb | hr | ⟨r, hp⟩ | he
  · obtain ⟨_, _, _, hh, _⟩ := uniqGrant l 0 d occursHr a hg
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqFree l 0 occursHr d hf
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqQuarantine l 0 occursHr hq
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqTakeBack l 0 occursHr htb
    cases hh
  · obtain ⟨rfl, _, _⟩ := uniqRevoke l 0 occursHr hr
    exact (Nat.lt_irrefl 21) (occursHbForward 21 21 hli)
  · obtain ⟨_, _, hh, _⟩ := uniqProtect l 0 occursHr r hp
    cases hh
  · rcases uniqEndCtx l 0 he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

/-- The taken-back handle is lost only by its take-back. -/
theorem noLosesHtb : ∀ l, Hb occursX 7 l → Hb occursX l 22 → ¬ occursX.Loses 0 occursHtb l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, hg⟩ | ⟨d, hf⟩ | hq | htb | hr | ⟨r, hp⟩ | he
  · obtain ⟨_, _, _, hh, _⟩ := uniqGrant l 0 d occursHtb a hg
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqFree l 0 occursHtb d hf
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqQuarantine l 0 occursHtb hq
    cases hh
  · obtain ⟨rfl, _, _⟩ := uniqTakeBack l 0 occursHtb htb
    exact (Nat.lt_irrefl 22) (occursHbForward 22 22 hli)
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursHtb hr
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqProtect l 0 occursHtb r hp
    cases hh
  · rcases uniqEndCtx l 0 he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

/-- The shrunk handle is lost only by its protect. -/
theorem noLosesHp : ∀ l, Hb occursX 8 l → Hb occursX l 18 → ¬ occursX.Loses 0 occursHp l := by
  intro l hsl hli hlos
  rcases hlos with ⟨d, a, hg⟩ | ⟨d, hf⟩ | hq | htb | hr | ⟨r, hp⟩ | he
  · obtain ⟨_, _, _, hh, _⟩ := uniqGrant l 0 d occursHp a hg
    cases hh
  · obtain ⟨_, _, hh, _⟩ := uniqFree l 0 occursHp d hf
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqQuarantine l 0 occursHp hq
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqTakeBack l 0 occursHp htb
    cases hh
  · obtain ⟨_, _, hh⟩ := uniqRevoke l 0 occursHp hr
    cases hh
  · obtain ⟨rfl, _, _, _⟩ := uniqProtect l 0 occursHp r hp
    exact (Nat.lt_irrefl 18) (occursHbForward 18 18 hli)
  · rcases uniqEndCtx l 0 he with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

theorem holdsH0access : occursX.Holds 0 occursH0 11 := by
  refine ⟨1, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩
  · intro l _ _ hlos
    exact absurd hlos (noLosesH0 l)

theorem holdsH0persist : occursX.Holds 0 occursH0 12 := by
  refine ⟨1, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩
  · intro l _ _ hlos
    exact absurd hlos (noLosesH0 l)

theorem holdsHeErase : occursX.Holds 0 occursHe 13 := by
  refine ⟨6, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩
  · intro l _ _ hlos
    exact absurd hlos (noLosesHe l)

theorem holdsH1grant : occursX.Holds 0 occursH1 14 := by
  refine ⟨2, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesH1 l hsl hli)

theorem holdsHkeyWrap : occursX.Holds 0 occursHkey 15 := by
  refine ⟨9, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .key, 5, 0, rfl, rfl⟩
  · intro l _ _ hlos
    exact absurd hlos (noLosesHkey l)

theorem holdsHkeyCrypto : occursX.Holds 0 occursHkey 16 := by
  refine ⟨9, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .key, 5, 0, rfl, rfl⟩
  · intro l _ _ hlos
    exact absurd hlos (noLosesHkey l)

theorem holdsHdevPhase : occursX.Holds 0 occursHdev 17 := by
  refine ⟨10, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .device, 0, 0, rfl, rfl⟩
  · intro l _ _ hlos
    exact absurd hlos (noLosesHdev l)

theorem holdsHpProtect : occursX.Holds 0 occursHp 18 := by
  refine ⟨8, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesHp l hsl hli)

theorem holdsHqQuar : occursX.Holds 0 occursHq 19 := by
  refine ⟨3, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesHq l hsl hli)

theorem holdsHfFree : occursX.Holds 0 occursHf 20 := by
  refine ⟨4, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesHf l hsl hli)

theorem holdsHrRevoke : occursX.Holds 0 occursHr 21 := by
  refine ⟨5, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesHr l hsl hli)

theorem holdsHtbTakeBack : occursX.Holds 0 occursHtb 22 := by
  refine ⟨7, ?_, ?_, ?_⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · exact Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩
  · intro l hsl hli hlos
    exact absurd hlos (noLosesHtb l hsl hli)

end Gabbro.Core.Axiomatic
