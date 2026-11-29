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

namespace LowerAArch64

/-- No event of the store-buffering instance is release/acquire. -/
theorem a64sb_kein_stark (a : a64SbEv) : ¬ (a64sbLab a).modus.stark := by
  cases a <;> simp only [a64sbLab, Modus.stark, reduceCtorEq]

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
    exfalso
    cases a <;> cases b <;>
      simp only [a64sbPo, a64sbLab, Graph.liest, Graph.schreibt, Art.liest, Art.schreibt,
        Modus.stark, reduceCtorEq] at hpo hl hs hn ⊢ <;> tauto
  syncZaun := by
    intro a h
    cases a <;> simp only [Graph.istSyncZaun, Graph.istZaun, Graph.modus, a64sbGraph,
      a64sbLab, Modus.stark, reduceCtorEq] at h ⊢ <;> tauto
  scZaun := by
    intro a h
    cases a <;> simp only [Graph.istSCZaun, Graph.istZaun, Graph.modus, a64sbGraph,
      a64sbLab, Modus.stark, reduceCtorEq] at h ⊢ <;> tauto

/-- **The lowering is satisfiable with several contexts.** -/
def lowerAArch64ErfuellbarAussage : Prop :=
  ∃ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert)
    (Z : a64Zusatz F) (ab : E → F),
    Nonempty E ∧ (∃ a b : E, ¬ Z.gleich (ab a) (ab b)) ∧
      LowerAArch64 G H Z ab ∧ H.a64AArch64Konsistent Z

theorem lowerAArch64_erfuellbar : lowerAArch64ErfuellbarAussage := by
  refine ⟨a64SbEv, a64SbEv, Bool, Nat, a64sbGraph, a64sbGraph, a64sbZ, id, ?_, ?_, ?_,
    a64sb_konsistent⟩
  · exact ⟨wx⟩
  · refine ⟨wx, wy, ?_⟩
    show ¬ a64sbZ.gleich wx wy
    cases wx <;> cases wy <;> simp only [a64sbZ, reduceCtorEq]
  · exact a64sbLower

end LowerAArch64

end Gabbro.Core.Speicher
