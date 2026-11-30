/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Erfuellbar.lean
  Subject:   SATISFIABILITY of the lowering: a non-empty source graph with several contexts whose
             lowering is AArch64-consistent. The store-buffering hardware instance is reused as
             both sides of the identity lowering; no new event vocabulary is introduced.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Katalog

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph
open a64SbEv

namespace LowerAArch64

/-- No event of the store-buffering instance is release/acquire. -/
theorem a64sb_kein_stark (a : a64SbEv) : ¬ (a64sbLab a).modus.stark := by
  cases a <;> simp only [a64sbLab, Modus.stark, reduceCtorEq] <;> trivial

/-- The context groups of `a64sbZ` are disjoint. -/
theorem a64sbZ_getrennt01 {a : a64SbEv} (h0 : a = ix ∨ a = iy) (h1 : a = wx ∨ a = ry ∨ a = d1) : False := by
  cases a <;> simp only [reduceCtorEq] at h0 h1 <;> tauto

theorem a64sbZ_getrennt02 {a : a64SbEv} (h0 : a = ix ∨ a = iy) (h2 : a = wy ∨ a = rx ∨ a = d2) : False := by
  cases a <;> simp only [reduceCtorEq] at h0 h2 <;> tauto

theorem a64sbZ_getrennt12 {a : a64SbEv} (h1 : a = wx ∨ a = ry ∨ a = d1) (h2 : a = wy ∨ a = rx ∨ a = d2) : False := by
  cases a <;> simp only [reduceCtorEq] at h1 h2 <;> tauto

/-- The identity is a lowering of the store-buffering graph: no event is strong, no program-order
    edge runs from a read to a write, and there are no synchronising fences. -/
def a64sbLower : LowerAArch64 a64sbGraph a64sbGraph a64sbZ id where
  einbettung := ⟨fun _ _ h => h, fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl⟩
  akq := by
    intro a _ h
    exact False.elim (a64sb_kein_stark a h)
  frg := by
    intro a _ h
    exact False.elim (a64sb_kein_stark a h)
  ctrl := by
    intro a b hpo hl hs hn
    clear hn
    change a64sbPo a b at hpo
    change (a64sbLab a).art.liest at hl
    change (a64sbLab b).art.schreibt at hs
    change False
    cases a <;> cases b <;>
      simp only [a64sbPo, a64sbLab, Art.liest, Art.schreibt, reduceCtorEq]
        at hpo hl hs ⊢ <;> tauto
  syncZaun := by
    intro a h
    exact False.elim (a64sb_kein_stark a h.2)
  scZaun := by
    intro a h
    exfalso
    have hs : (a64sbGraph.modus a) = .sc := h.2
    change (a64sbLab a).modus = .sc at hs
    apply a64sb_kein_stark a
    rw [hs]
    trivial
  gleich_refl := by
    intro a
    change a64sbZ.gleich a a
    dsimp only [a64sbZ]
    cases a <;> simp only [reduceCtorEq] <;> tauto
  gleich_symm := by
    intro a b h
    change a64sbZ.gleich b a
    change a64sbZ.gleich a b at h
    dsimp only [a64sbZ] at h ⊢
    rcases h with h | h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
  gleich_trans := by
    intro a b c h₁ h₂
    change a64sbZ.gleich a b at h₁
    change a64sbZ.gleich b c at h₂
    change a64sbZ.gleich a c
    dsimp only [a64sbZ] at h₁ h₂ ⊢
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
    · exact Or.inl ⟨h₁.1, h₂.2⟩
    · exact False.elim (a64sbZ_getrennt01 (a := b) h₁.2 h₂.1)
    · exact False.elim (a64sbZ_getrennt02 (a := b) h₁.2 h₂.1)
    · exact False.elim (a64sbZ_getrennt01 (a := b) h₂.1 h₁.2)
    · exact Or.inr (Or.inl ⟨h₁.1, h₂.2⟩)
    · exact False.elim (a64sbZ_getrennt12 (a := b) h₁.2 h₂.1)
    · exact False.elim (a64sbZ_getrennt02 (a := b) h₂.1 h₁.2)
    · exact False.elim (a64sbZ_getrennt12 (a := b) h₂.1 h₁.2)
    · exact Or.inr (Or.inr ⟨h₁.1, h₂.2⟩)
  rf_intern_po := by
    intro a b hrf hgl
    rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [a64sbZ, reduceCtorEq] at hgl <;> tauto

/-- **The lowering is satisfiable with several contexts.** -/
def lowerAArch64ErfuellbarAussage : Prop :=
  ∃ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert)
    (Z : a64Zusatz F) (ab : E → F),
    Nonempty E ∧ (∃ a b : E, ¬ Z.gleich (ab a) (ab b)) ∧
      LowerAArch64 G H Z ab ∧ H.a64AArch64Konsistent Z

theorem lowerAArch64_erfuellbar : lowerAArch64ErfuellbarAussage := by
  refine ⟨a64SbEv, a64SbEv, Bool, Nat, a64sbGraph, a64sbGraph, a64sbZ, id, ?_, ?_, ?_,
    a64sb_konsistent⟩
  · exact ⟨ix⟩
  · refine ⟨wx, wy, ?_⟩
    show ¬ a64sbZ.gleich wx wy
    simp only [a64sbZ, reduceCtorEq] <;> tauto
  · exact a64sbLower

end LowerAArch64

end Gabbro.Core.Speicher
