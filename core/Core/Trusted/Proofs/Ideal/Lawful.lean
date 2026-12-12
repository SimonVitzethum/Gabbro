module

public import Core.Trusted.Proofs.Ideal.Equiv

/- The laws of the three implementation machines. Tier 1 carries the instances as data only
  (`implOf`, `implB`, `implS` without proof fields); the `Impl.Lawful` bundle that
  `RefinesIdeal` (and with it `GabbroGoal`) demands is proved here, in tier 2. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref

/-- Machine A is lawful: its equivalence is reflexive, symmetric and transitive, it preserves
    being at the end of a unit, its next step continues to an equivalent successor by the same
    context (`cstep_exists_congr` of the core agreement), and forced exits and crashes are
    visible. -/
theorem implOf_lawful {code : Code} {decl : Decl} {hw : Hw} :
    (Gabbro.Core.Goal.implOf code decl hw).Lawful := by
  refine ⟨fun s => implOf_equiv_of_core rfl rfl rfl (List.Perm.refl _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩
  · intro a b c h₁ h₂
    refine ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
      h₁.2.2.2.1.trans h₂.2.2.2.1, ?_, ?_⟩
    · intro e' u hs
      obtain ⟨v, hv, hr, hc, hu, hp⟩ := h₁.2.2.2.2.1 e' u hs
      obtain ⟨w, hw, hr2, hc2, hu2, hp2⟩ := h₂.2.2.2.2.1 e' v hv
      exact ⟨w, hw, hr2.trans hr, hc2.trans hc, hu2.trans hu, hp2.trans hp⟩
    · intro e' u hs
      obtain ⟨v, hv, hr, hc, hu, hp⟩ := h₂.2.2.2.2.2 e' u hs
      obtain ⟨w, hw, hr2, hc2, hu2, hp2⟩ := h₁.2.2.2.2.2 e' v hv
      exact ⟨w, hw, hr2.trans hr, hc2.trans hc, hu2.trans hu, hp2.trans hp⟩
  · intro a b c h hd l u hs ha
    have hro : ∀ x, Gabbro.Core.Goal.readsOthers code a x = Gabbro.Core.Goal.readsOthers code b x := by
      intro x; cases x <;> simp only [Gabbro.Core.Goal.readsOthers, h.1, h.2.1]
    obtain ⟨e', w, hst, rfl⟩ := hs
    obtain ⟨v, ⟨w2, hst2⟩, _⟩ := h.2.2.2.2.2 _ u ⟨w, hst⟩
    exact hd _ v ⟨e', w2, hst2, by cases e' <;> simp only [Option.map_none, Option.map_some, hro]⟩ ha
  · intro a b l h u hs
    have hro : ∀ x, Gabbro.Core.Goal.readsOthers code a x = Gabbro.Core.Goal.readsOthers code b x := by
      intro x; cases x <;> simp only [Gabbro.Core.Goal.readsOthers, h.1, h.2.1]
    obtain ⟨e', w, hst, rfl⟩ := hs
    obtain ⟨v, ⟨w2, hst2⟩, hr, hc, hu, hp⟩ := h.2.2.2.2.1 _ u ⟨w, hst⟩
    refine ⟨_, v, rfl, ⟨e', w2, hst2, by cases e' <;> simp only [Option.map_none, Option.map_some, hro]⟩, ?_, rfl⟩
    exact implOf_equiv_of_core hr hc hu hp
  · intro l c h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e with
      | act c r vis d cell w => cases r with
        | none => cases h
        | some s => cases s <;> first | rfl | cases h
      | env x => cases h
      | spec c pc n cell w sc => cases h
      | noise cell w => cases h
      | glitch c pc r v cap => cases h
  · intro l h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e with
      | act c r vis d cell w => cases h
      | env x => cases x <;> first | rfl | cases h
      | spec c pc n cell w sc => cases h
      | noise cell w => cases h
      | glitch c pc r v cap => cases h

/-- The implementation machine of program `p` is lawful, as `implOf` at its code and declarations. -/
theorem impl_lawful {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw} :
    (Gabbro.Core.Goal.impl M p h).Lawful :=
  implOf_lawful

/-- Machine B is lawful: its equivalence (permutation with continuability and shownness for
    every continuation) is reflexive, symmetric and transitive, it preserves being at the end
    of a unit and continues to an equivalent successor, and forced exits and crashes are visible. -/
theorem implB_lawful {E : Gabbro.Core.Axiomatic.Execution → Prop}
    {outside : Ctx → Bool} {dur : Option (Nat × Nat)} :
    (Gabbro.Core.Axiomatic.implB E outside dur).Lawful := by
  refine ⟨fun _ => ⟨List.Perm.refl _, fun _ _ h => ⟨h, rfl⟩, fun _ _ h => ⟨h, rfl⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩
  · intro a b c h₁ h₂
    refine ⟨h₁.1.trans h₂.1, ?_, ?_⟩
    · intro es e he
      obtain ⟨hb, hs1⟩ := h₁.2.1 es e he
      obtain ⟨hc, hs2⟩ := h₂.2.1 es e hb
      exact ⟨hc, hs1.trans hs2⟩
    · intro es e he
      obtain ⟨hb, hs1⟩ := h₂.2.2 es e he
      obtain ⟨ha, hs2⟩ := h₁.2.2 es e hb
      exact ⟨ha, hs1.trans hs2⟩
  · show ∀ {a b : List Gabbro.Core.Axiomatic.Ev} (c : Nat),
      (Gabbro.Core.Axiomatic.implB E outside dur).equiv a b →
      (∀ l u, (Gabbro.Core.Axiomatic.implB E outside dur).step a l u →
        (Gabbro.Core.Axiomatic.implB E outside dur).actor a l = some c →
        (Gabbro.Core.Axiomatic.implB E outside dur).visible l = true) →
      ∀ l u, (Gabbro.Core.Axiomatic.implB E outside dur).step b l u →
        (Gabbro.Core.Axiomatic.implB E outside dur).actor b l = some c →
        (Gabbro.Core.Axiomatic.implB E outside dur).visible l = true
    intro a b c h hd l u hs ha
    obtain ⟨e, x, hx, hst, rfl, rfl⟩ := hs
    have hst' : x.StartsWith (b ++ [] ++ [e]) := by simpa only [List.append_nil] using hst
    obtain ⟨hx2, hs2⟩ := h.2.2 [] e ⟨x, hx, hst'⟩
    obtain ⟨x2, hx3, hst3⟩ := hx2
    have hs2' : e.shown outside dur b = e.shown outside dur a := by
      simpa only [List.append_nil] using hs2
    have hst3' : x2.StartsWith (a ++ [e]) := by simpa only [List.append_nil] using hst3
    exact hd _ _ ⟨e, x2, hx3, hst3', rfl, by rw [hs2']⟩ ha
  · show ∀ {a b : List Gabbro.Core.Axiomatic.Ev} (l : Option (Gabbro.Core.Axiomatic.implB E outside dur).Label),
      (Gabbro.Core.Axiomatic.implB E outside dur).equiv a b →
      ∀ u, (Gabbro.Core.Axiomatic.implB E outside dur).step a l u →
      ∃ l' v, (Gabbro.Core.Axiomatic.implB E outside dur).labelEq a b l l' ∧
        (Gabbro.Core.Axiomatic.implB E outside dur).step b l' v ∧
        (Gabbro.Core.Axiomatic.implB E outside dur).equiv v u ∧
        (Gabbro.Core.Axiomatic.implB E outside dur).actor b l' =
          (Gabbro.Core.Axiomatic.implB E outside dur).actor a l
    intro a b l h u hs
    obtain ⟨e, x, hx, hst, rfl, rfl⟩ := hs
    have hst' : x.StartsWith (a ++ [] ++ [e]) := by simpa only [List.append_nil] using hst
    obtain ⟨hx2, hs2⟩ := h.2.1 [] e ⟨x, hx, hst'⟩
    obtain ⟨x2, hx3, hst3⟩ := hx2
    have hs2' : e.shown outside dur a = e.shown outside dur b := by
      simpa only [List.append_nil] using hs2
    have hst3' : x2.StartsWith (b ++ [e]) := by simpa only [List.append_nil] using hst3
    refine ⟨_, b ++ [e], rfl, ⟨e, x2, hx3, hst3', rfl, by rw [hs2']⟩, ?_, rfl⟩
    refine ⟨List.Perm.append h.1.symm (List.Perm.refl _), ?_, ?_⟩
    · intro es e2 he
      obtain ⟨hx2, hs2⟩ := h.2.2 ([e] ++ es) e2 (by simpa only [List.append_assoc] using he)
      refine ⟨by simpa only [List.append_assoc] using hx2,
        by simpa only [List.append_assoc] using hs2⟩
    · intro es e2 he
      obtain ⟨hx2, hs2⟩ := h.2.1 ([e] ++ es) e2 (by simpa only [List.append_assoc] using he)
      refine ⟨by simpa only [List.append_assoc] using hx2,
        by simpa only [List.append_assoc] using hs2⟩
  · intro l c h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e <;> first | rfl | cases h
  · intro l h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e <;> first | rfl | cases h

/-- Machine S is lawful: its equivalence is equality, so congruence is substitution, and
    forced exits and traps and crashes are visible. -/
theorem implS_lawful {img : Gabbro.Core.S.SImage} {os : Gabbro.Core.S.Os} {hw : Gabbro.Core.S.SHw} :
    (Gabbro.Core.S.implS img os hw).Lawful := by
  refine ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂, ?_, ?_, ?_, ?_⟩
  · intro a b c h hd l u hs ha; cases h; exact hd l u hs ha
  · intro a b l h u hs; cases h; exact ⟨l, u, rfl, hs, rfl, rfl⟩
  · intro l c h; cases l with
    | none => cases h
    | some p => obtain ⟨e, ws⟩ := p; cases e <;> first | rfl | cases h
  · intro l h; cases l with
    | none => cases h
    | some p => obtain ⟨e, ws⟩ := p; cases e <;> first | rfl | cases h

end Gabbro.Core.IdealRun
