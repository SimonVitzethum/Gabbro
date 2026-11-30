/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Kohaerenz.lean
  Subject:   LOWERING PROOF, PART (a): shape, atomicity and "source before update" are carried back
             from an RVWMO-consistent target. These three obligations of RC11 `Konsistent` need
             only that `rf`, `mo` and the update kind are unchanged and that RVWMO's coherence
             relation `mo | rf | rb | po-loc` is acyclic. No fence or dependency relation enters.
 -/
module

public import Core.Katalog.Rows.RiscV.Lowering.Abbildung

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

namespace LowerRiscV

/-- A write cannot read from itself in an RVWMO-consistent target: a single `rf` edge is already
    a coherence cycle. -/
theorem rvwmoRfIrrefl (hk : RvwmoKonsistent H W) (a : F) : ¬ H.rf a a := by
  intro h
  exact hk.2.1 a (Relation.TransGen.single (Or.inr (Or.inl h)))

/-- The shape of the source graph is the shape of the target restricted to source events. -/
theorem wf (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W) : G.Wohlgeformt :=
  L.einbettung.wf hk.1

/-- An update writes, so the target image of an update writes too. -/
private theorem rmwSchreibt (L : LowerRiscV G H W ab) {u : E} (hu : G.istRmw u) :
    H.schreibt (ab u) := by
  have hsu : G.schreibt u := by
    unfold Graph.schreibt
    unfold Graph.istRmw at hu
    rw [hu]
    trivial
  exact (L.einbettung.schreibt u).1 hsu

/-- The write an update reads precedes the update in modification order. A `mo` edge the other
    way would close a coherence cycle `u ->mo w ->rf u`. -/
theorem liest_vorher (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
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

/-- No write sits strictly between the write an update reads and the update. With the update
    reading `w` and `w <mo w' <mo u`, the from-read edge `u ->rb w'` followed by `w' ->mo u`
    is a coherence cycle. -/
theorem atomar (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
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

end LowerRiscV

/-- **Part (a) statement.** For every lowered graph, an RVWMO-consistent target gives the RC11
    shape, the "source before update" clause and the "no write between" clause of the source. -/
def LowerRiscVKohaerenzAussage : Prop :=
  ∀ {E F Ort Wert : Type} (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscV G H W ab → RvwmoKonsistent H W →
      G.Wohlgeformt ∧
      (∀ w u, G.rf w u → G.istRmw u → G.mo w u) ∧
      (∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u)

/-- Part (a) is proved in full. -/
theorem lowerRiscVKohaerenz : LowerRiscVKohaerenzAussage := by
  intro E F Ort Wert G H W ab L hk
  refine ⟨L.wf hk, ?_, ?_⟩
  · intro w u hrf hu
    exact L.liest_vorher hk hrf hu
  · intro w u w' hrf hu hmo
    exact L.atomar hk hrf hu hmo

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
