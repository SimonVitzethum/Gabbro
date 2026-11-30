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
    cases a <;> simp only [a64sbZ, reduceCtorEq]
  gleich_symm := by
    intro a b h
    cases a <;> cases b <;> simp only [a64sbZ, reduceCtorEq] at h ⊢ <;> tauto
  gleich_trans := by
    intro a b c h₁ h₂
    cases a <;> cases b <;> cases c <;>
      simp only [a64sbZ, reduceCtorEq] at h₁ h₂ ⊢ <;> tauto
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
