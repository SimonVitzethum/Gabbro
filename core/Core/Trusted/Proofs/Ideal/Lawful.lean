module

public import Core.Trusted.Proofs.Ideal.Equiv
public import Core.Trusted.Proofs.Ideal.TransportStep
public import Core.Trusted.Proofs.Ideal.TransportStep.TransportStep2
public import Core.Trusted.Proofs.Ideal.TransportStep.TransportStep3
public import Core.Trusted.Proofs.Ideal.LawfulS2

/- The laws of the three implementation machines. Tier 1 carries the instances as data only
  (`implOf`, `implB`, `implS` without proof fields); the `Impl.Lawful` bundle that
  `RefinesIdeal` (and with it `GabbroGoal`) demands is proved here, in tier 2. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref

/-- Machine A is lawful: its equivalence is reflexive, symmetric and transitive over the core
    agreement, it preserves being at the end of a unit, its next step continues to an equivalent
    successor by the same context under a transported label (`cstep_transport`), and forced exits
    and crashes are visible. -/
theorem implOf_lawful {code : Code} {decl : Decl} {hw : Hw} :
    (Gabbro.Core.Goal.implOf code decl hw).Lawful := by
  refine ⟨fun s => implOf_equiv_of_coreEquiv (csys_coreEquiv_refl s), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    exact implOf_equiv_of_coreEquiv (csys_coreEquiv_symm h.1)
  · intro a b c h₁ h₂
    exact implOf_equiv_of_coreEquiv (csys_coreEquiv_trans h₁.1 h₂.1)
  · intro a b c h hd l u hs ha
    obtain ⟨e', w, hst, rfl⟩ := hs
    obtain ⟨e'', v, ⟨w2, hst2⟩, htrans, hcore2⟩ := h.2.2 _ u ⟨w, hst⟩
    cases e' with
    | none =>
        cases e'' with
        | none => simp only [Gabbro.Core.Goal.implOf, Option.map_none, ↓reduceCtorEq] at ha
        | some e2 => cases htrans
    | some e' =>
        cases e'' with
        | none => cases htrans
        | some e'' =>
            have hstepa : (Gabbro.Core.Goal.implOf code decl hw).step a
                (some (Gabbro.Core.Goal.CEv.untimed e'', Gabbro.Core.Goal.readsOthers code a e'')) v :=
              ⟨some e'', w2, hst2, rfl⟩
            have hactor : (Gabbro.Core.Goal.implOf code decl hw).actor a
                (some (Gabbro.Core.Goal.CEv.untimed e'', Gabbro.Core.Goal.readsOthers code a e'')) = some c :=
              (implOf_actor_congr htrans).trans ha
            have hvis : (Gabbro.Core.Goal.implOf code decl hw).visible
                (some (Gabbro.Core.Goal.CEv.untimed e', Gabbro.Core.Goal.readsOthers code b e')) =
                (Gabbro.Core.Goal.implOf code decl hw).visible
                  (some (Gabbro.Core.Goal.CEv.untimed e'', Gabbro.Core.Goal.readsOthers code a e'')) :=
              implOf_visible_congr htrans (readsOthers_congr (csys_coreEquiv_symm h.1) htrans)
            exact hvis.trans (hd _ v hstepa hactor)
  · intro a b l h u hs
    obtain ⟨e', w, hst, rfl⟩ := hs
    obtain ⟨e'', v, ⟨w2, hst2⟩, htrans, hcore2⟩ := h.2.1 _ u ⟨w, hst⟩
    cases e' with
    | none =>
        cases e'' with
        | none =>
            exact ⟨none, v, True.intro, ⟨none, w2, hst2, rfl⟩, implOf_equiv_of_coreEquiv hcore2, rfl⟩
        | some e2 => cases htrans
    | some e' =>
        cases e'' with
        | none => cases htrans
        | some e'' =>
            refine ⟨some (Gabbro.Core.Goal.CEv.untimed e'', Gabbro.Core.Goal.readsOthers code b e''), v, ?_,
              ⟨some e'', w2, hst2, rfl⟩, implOf_equiv_of_coreEquiv hcore2, ?_⟩
            · exact ⟨readsOthers_congr h.1 htrans, transport_untimed htrans⟩
            · exact implOf_actor_congr htrans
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
      | glitchPc c pc r v cap npc => cases h
      | undSet _ _ _ _ _ _ => cases h
      | undRegRead _ _ _ => cases h
      | physObsCF _ _ _ => cases h
      | restore _ => cases h
      | clockJump c d => cases h
  · intro l h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e with
      | act c r vis d cell w => cases h
      | env x => cases x <;> first | rfl | cases h
      | spec c pc n cell w sc => cases h
      | noise cell w => cases h
      | glitch c pc r v cap => cases h
      | glitchPc c pc r v cap npc => cases h
      | undSet _ _ _ _ _ _ => cases h
      | undRegRead _ _ _ => cases h
      | physObsCF _ _ _ => cases h
      | restore _ => cases h
      | clockJump c d => cases h
  · intro s l c h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e <;> first | cases h | rfl

/-- The implementation machine of program `p` is lawful, as `implOf` at its code and declarations. -/
theorem impl_lawful {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw} :
    (Gabbro.Core.Goal.impl M p h).Lawful :=
  implOf_lawful

/-- Machine A's equivalence holds of two distinct states: the start state with the two private
    writes' history entries in either order (the `written` list is a multiset in
    `coreEquivState`, everything else literally equal), as an interleaved and a grouped run end. -/
theorem implOf_equiv_erfuellbar {code : Code} {decl : Decl} {hw : Hw} :
    ∃ a b : CSys, a ≠ b ∧ (Gabbro.Core.Goal.implOf code decl hw).equiv a b := by
  set s0 := codeInit code (fun _ => 0) with hs0
  refine ⟨{ s0 with ref := { s0.ref with written := [(0, 1), (0, 0)] } },
    { s0 with ref := { s0.ref with written := [(0, 0), (0, 1)] } }, ?_, ?_⟩
  · intro h
    have hw2 := congrArg (fun s : CSys => s.ref.written) h
    dsimp only [] at hw2
    simp only [List.cons.injEq, Prod.mk.injEq] at hw2
    cases hw2.1.2
  · apply implOf_equiv_of_coreEquiv
    refine ⟨?_, rfl, rfl, List.Perm.refl _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | exact List.Perm.refl _ | exact List.Perm.swap _ _ []

/-- Machine S is lawful: its equivalence (`equivS`, equality on every field except `stale` as a
    multiset) is reflexive, symmetric and transitive; it preserves being at the end of a unit (a
    step of the equivalent state is the transport back of a step, with the same thread and the same
    visibility); it continues to an equivalent successor under the renumbered label
    (`sstep_transport`, with touched words agreeing by `touchedWords_transport`); and forced exits
    and crashes are visible. -/
theorem implS_lawful {img : Gabbro.Core.S.SImage} {os : Gabbro.Core.S.Os} {hw : Gabbro.Core.S.SHw} :
    (Gabbro.Core.S.implS img os hw).Lawful := by
  refine ⟨fun a => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    exact equivS_symm h
  · intro a b c h₁ h₂
    exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.1.trans h₂.2.2.2.1,
      h₁.2.2.2.2.1.trans h₂.2.2.2.2.1, h₁.2.2.2.2.2.1.trans h₂.2.2.2.2.2.1,
      h₁.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.1, h₁.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.1,
      h₁.2.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.2.1,
      h₁.2.2.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.2.2.1,
      h₁.2.2.2.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.2.2.2.1,
      h₁.2.2.2.2.2.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro a b c h hd l u hs ha
    obtain ⟨e, rfl, hstep⟩ := hs
    obtain ⟨e₀, v₀, he₀, hstep₀, -⟩ := sstep_transport (equivS_symm h) hstep
    have hthr_e : e.thread = some c := ha
    have hactor₀ : (Gabbro.Core.S.implS img os hw).actor a
        (some (e₀, Gabbro.Core.S.touchedWords img os a e₀)) = some c := by
      show e₀.thread = some c
      rw [he₀]; exact (transportSEvS_thread e).trans hthr_e
    have hvis := hd (some (e₀, Gabbro.Core.S.touchedWords img os a e₀)) v₀ ⟨e₀, rfl, hstep₀⟩ hactor₀
    rw [he₀] at hvis
    exact (visible_transport e _ _).symm.trans hvis
  · intro a b l h u hs
    obtain ⟨e, rfl, hstep⟩ := hs
    obtain ⟨e', v, he', hstep', hequiv⟩ := sstep_transport h hstep
    refine ⟨some (e', Gabbro.Core.S.touchedWords img os b e'), v, ⟨he', ?_⟩, ⟨e', rfl, hstep'⟩,
      hequiv, ?_⟩
    · rw [he']; exact touchedWords_transport h e
    · show e'.thread = e.thread
      rw [he']; exact transportSEvS_thread e
  · intro l c h; cases l with
    | none => cases h
    | some p => obtain ⟨e, ws⟩ := p; cases e <;> first | rfl | cases h
  · intro l h; cases l with
    | none => cases h
    | some p => obtain ⟨e, ws⟩ := p; cases e <;> first | rfl | cases h
  · intro s l c h; cases l with
    | none => cases h
    | some p => obtain ⟨e, ws⟩ := p; cases e <;> first | cases h | rfl

end Gabbro.Core.IdealRun
