/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/StandardKorrekt.lean
  Subject:   THE PROVABLE PART of correctness for the cheap lowering. Shape, atomicity and
             "source before update" lift from an RVWMO-consistent target because `rf`, `mo`, the
             update kind and the embedding are unchanged, and RVWMO's coherence relation is acyclic.
             The remaining obligations (happens-before, coherence, no-thin-air and partial SC) are
             tracked in the report; no unproved statement is asserted here.
 -/
module

public import Core.Katalog.Rows.RiscV.Lowering.StandardOrdnung

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

namespace LowerRiscVStandard

/-- A write cannot read from itself in an RVWMO-consistent target. -/
theorem rvwmoRfIrrefl (hk : RvwmoKonsistent H W) (a : F) : ¬ H.rf a a := by
  intro h
  exact hk.2.1 a (Relation.TransGen.single (Or.inr (Or.inl h)))

/-- An update writes, so its image writes too. -/
private theorem rmwSchreibt (L : LowerRiscVStandard G H W ab) {u : E} (hu : G.istRmw u) :
    H.schreibt (ab u) := by
  have hsu : G.schreibt u := by
    unfold Graph.schreibt
    unfold Graph.istRmw at hu
    rw [hu]
    trivial
  exact (L.einbettung.schreibt u).1 hsu

/-- The write an update reads precedes the update in modification order. -/
theorem liest_vorher (L : LowerRiscVStandard G H W ab) (hk : RvwmoKonsistent H W)
    {w u : E} (hrf : G.rf w u) (hu : G.istRmw u) : G.mo w u := by
  have hrfH : H.rf (ab w) (ab u) := (L.einbettung.rf w u).1 hrf
  have hwH : H.schreibt (ab w) := hk.1.rf_schreibt _ _ hrfH
  have huH : H.schreibt (ab u) := rmwSchreibt L hu
  have hoH : H.ort (ab w) = H.ort (ab u) := hk.1.rf_ort _ _ hrfH
  have hneH : ab w ≠ ab u := by
    intro he
    have hrfH' : H.rf (ab u) (ab u) := by simpa only [he] using hrfH
    exact rvwmoRfIrrefl hk (ab u) hrfH'
  rcases hk.1.mo_total (ab w) (ab u) hwH huH hoH hneH with hmo | hmo
  · exact (L.einbettung.mo w u).2 hmo
  · exfalso
    exact hk.2.1 (ab u) (Relation.TransGen.tail (Relation.TransGen.single (Or.inl hmo))
      (Or.inr (Or.inl hrfH)))

/-- No write sits strictly between the write an update reads and the update. -/
theorem atomar (L : LowerRiscVStandard G H W ab) (hk : RvwmoKonsistent H W)
    {w u w' : E} (hrf : G.rf w u) (hu : G.istRmw u) (hmo1 : G.mo w w') :
    ¬ G.mo w' u := by
  intro hmo2
  have hrfH : H.rf (ab w) (ab u) := (L.einbettung.rf w u).1 hrf
  have hmo1H : H.mo (ab w) (ab w') := (L.einbettung.mo w w').1 hmo1
  have hmo2H : H.mo (ab w') (ab u) := (L.einbettung.mo w' u).1 hmo2
  have hne : ab u ≠ ab w' := by
    intro he
    have hmoSelf : H.mo (ab u) (ab u) := by simpa only [he] using hmo2H
    exact hk.1.mo_irrefl (ab u) hmoSelf
  have hrbH : H.rb (ab u) (ab w') := ⟨ab w, hrfH, hmo1H, hne⟩
  exact hk.2.1 (ab u) (Relation.TransGen.tail
    (Relation.TransGen.single (Or.inr (Or.inr (Or.inl hrbH)))) (Or.inl hmo2H))

end LowerRiscVStandard

/-- **The shape-and-atomicity part for the cheap lowering.** An RVWMO-consistent target of a
    standard-lowered source gives the source's well-formedness, its "source before update" clause
    and its "no write between" clause. -/
def LowerRiscVKorrektStandardTeilAussage : Prop :=
  ∀ {E F Ort Wert : Type} (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscVStandard G H W ab → RvwmoKonsistent H W →
      G.Wohlgeformt ∧
      (∀ w u, G.rf w u → G.istRmw u → G.mo w u) ∧
      (∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u)

/-- The shape-and-atomicity part is proved in full. -/
theorem lowerRiscVKorrektStandardTeil : LowerRiscVKorrektStandardTeilAussage := by
  intro E F Ort Wert G H W ab L hk
  refine ⟨L.wf hk, ?_, ?_⟩
  · intro w u hrf hu
    exact L.liest_vorher hk hrf hu
  · intro w u w' hrf hu hmo
    exact L.atomar hk hrf hu hmo

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
