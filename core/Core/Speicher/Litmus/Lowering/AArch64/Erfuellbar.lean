/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Erfuellbar.lean
  Subject:   SATISFIABILITY of the lowering: a non-empty source graph with several contexts whose
              lowering is AArch64-consistent. The context relation of this instance is the identity,
              so every context is a one-element program-order chain and the mapping's well-formedness
              (in particular `gleich_po`) holds. The store-buffering hardware instance is reused as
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

/-- The identity context relation: every event sits in its own context, hence every context is a
    one-element program-order chain. All other extra relations are empty. -/
def a64sbZId : a64Zusatz a64SbEv where
  gleich a b := a = b
  addr _ _ := False
  data _ _ := False
  ctrl _ _ := False
  isb _ := False
  dmbVoll _ := False
  dmbLese _ := False
  dmbSchreibe _ := False
  q _ := False

/-- With the identity context there is no dependency and no barrier. -/
theorem a64sbZId_kein_dob (a b : a64SbEv) : ¬ a64sbGraph.a64dob a64sbZId a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · exact h
  · exact h
  · exact h.1
  · obtain ⟨x, hx, _, _, _⟩ := h
    rcases hx with hx | ⟨y, hy, _⟩
    · exact hx
    · exact hy
  · obtain ⟨x, hx, _, _⟩ := h
    exact hx
  · obtain ⟨x, hx, _⟩ := h
    rcases hx with hx | hx <;> exact hx
  · obtain ⟨x, hx, _⟩ := h
    rcases hx with hx | hx <;> exact hx

/-- With the identity context no event is a release or an acquire. -/
theorem a64sbZId_kein_bob (a b : a64SbEv) : ¬ a64sbGraph.a64bob a64sbZId a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨f, _, hf, _⟩ := h
    exact hf
  · exact (a64sb_kein_freigabe a) h.1
  · obtain ⟨f, _, hf, _⟩ := h.2
    exact hf
  · rcases h.1 with ha | hq
    · exact (a64sb_kein_akquire a) ha
    · exact hq.2
  · obtain ⟨f, _, hf, _, _⟩ := h.2
    exact hf
  · exact (a64sb_kein_freigabe b) h.2
  · obtain ⟨x, _, hx, _⟩ := h
    exact (a64sb_kein_freigabe x) hx

/-- With the identity context an ordered-before step is a plain external visibility step. -/
theorem a64sbZId_ob_schritt {a b : a64SbEv} (h : a64sbGraph.a64obSchritt a64sbZId a b) :
    a64sbObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · rcases h with ⟨hrf, hne⟩
      cases a <;> cases b <;>
        simp only [a64sbGraph, a64sbRf, a64sbZId, a64sbObs] at hrf hne ⊢ <;> tauto
    · rcases h with ⟨hrb, hne⟩
      have hb := a64sb_rb hrb
      cases a <;> cases b <;>
        simp only [a64sbRb, a64sbZId, a64sbObs] at hb hne ⊢ <;> tauto
    · rcases h with ⟨hmo, hne⟩
      cases a <;> cases b <;>
        simp only [a64sbGraph, a64sbMo, a64sbZId, a64sbObs] at hmo hne ⊢ <;> tauto
  · exact False.elim ((a64sbZId_kein_dob a b) h)
  · exact False.elim ((a64sb_kein_rmw a) h.1)
  · exact False.elim ((a64sbZId_kein_bob a b) h)

theorem a64sbZId_rang_ob (a b : a64SbEv) (h : a64sbGraph.a64obSchritt a64sbZId a b) :
    a64sbRang a < a64sbRang b :=
  a64sb_rang_ob_closed a b (a64sbZId_ob_schritt h)

/-- The store-buffering instance is AArch64-consistent with the identity context. -/
theorem a64sbZId_konsistent : a64sbGraph.a64AArch64Konsistent a64sbZId :=
  a64aarch64_konsistent_von_rang a64sb_wf a64sbRang a64sb_rang_intern a64sbRang a64sbZId_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((a64sb_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((a64sb_kein_rmw u) hu))

/-- The identity is a lowering of the store-buffering graph with the identity context: no event is
    strong, no program-order edge runs from a read to a write, and there are no synchronising fences. -/
def a64sbLowerId : LowerAArch64 a64sbGraph a64sbGraph a64sbZId id where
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
    simp only [a64sbZId]
  gleich_symm := by
    intro a b h
    simpa only [id_eq, a64sbZId] using h.symm
  gleich_trans := by
    intro a b c h₁ h₂
    exact h₁.trans h₂
  rf_intern_po := by
    intro a b hrf hgl
    rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [id_eq, a64sbZId, reduceCtorEq] at hgl <;> tauto
  gleich_po := by
    intro a b hgl
    left
    simpa only [id_eq, a64sbZId] using hgl

/-- **The lowering is satisfiable with several contexts.** -/
def lowerAArch64ErfuellbarAussage : Prop :=
  ∃ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert)
    (Z : a64Zusatz F) (ab : E → F),
    Nonempty E ∧ (∃ a b : E, ¬ Z.gleich (ab a) (ab b)) ∧
      LowerAArch64 G H Z ab ∧ H.a64AArch64Konsistent Z

theorem lowerAArch64_erfuellbar : lowerAArch64ErfuellbarAussage := by
  refine ⟨a64SbEv, a64SbEv, Bool, Nat, a64sbGraph, a64sbGraph, a64sbZId, id, ?_, ?_, ?_,
    a64sbZId_konsistent⟩
  · exact ⟨ix⟩
  · refine ⟨wx, wy, ?_⟩
    show ¬ wx = wy
    decide
  · exact a64sbLowerId

end LowerAArch64

end Gabbro.Core.Speicher
