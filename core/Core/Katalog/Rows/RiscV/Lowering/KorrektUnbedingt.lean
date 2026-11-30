/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/KorrektUnbedingt.lean
  Subject:   THE UNCONDITIONAL RC11 -> RVWMO LOWERING CORRECTNESS. The access-chain lemma turns
             every ordering path with non-access nodes into an ordered-before path between its
             access endpoints; the target's ordered-before acyclicity then discharges all RC11
             obligations. No seq_cst or fence-free premise remains.
-/
module

public import Core.Katalog.Rows.RiscV.Lowering.Kette

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

namespace LowerRiscV

theorem zkPfadOb (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {a b : E} (h : Relation.TransGen (zkSchritt G) a b)
    (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b) :
    rvwmoOb H W (ab a) (ab b) := by
  by_cases hne : a = b
  · subst b
    exact False.elim (L.zkAzyklisch hk a h)
  · exact L.kettenZustandOb hk ha hb hne (L.kettenZustandVonPfad hk h)

theorem hbAccKette (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {a b : E} (h : G.hb a b) (ha : G.liest a ∨ G.schreibt a)
    (hb : G.liest b ∨ G.schreibt b) : rvwmoOb H W (ab a) (ab b) :=
  L.zkPfadOb hk (hbInZk h) ha hb

theorem ecoZugriff (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {a b : E} (h : G.eco a b) :
    (G.liest a ∨ G.schreibt a) ∧ (G.liest b ∨ G.schreibt b) := by
  have hwf := L.wf hk
  obtain ⟨_, hfirst⟩ := transGen_kopf h
  obtain ⟨_, hlast⟩ := transGen_ende h
  constructor
  · rcases hfirst with hrf | hmo | hrb
    · exact Or.inr (hwf.rf_schreibt _ _ hrf)
    · exact Or.inr (hwf.mo_schreibt _ _ hmo).1
    · rcases hrb with ⟨w, hrf, hmo, hne⟩
      exact Or.inl (hwf.rf_liest _ _ hrf)
  · rcases hlast with hrf | hmo | hrb
    · exact Or.inl (hwf.rf_liest _ _ hrf)
    · exact Or.inr (hwf.mo_schreibt _ _ hmo).2
    · exact Or.inr (Graph.rb_schreibt hwf hrb)

theorem ecoInOb (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {a b : E} (h : G.eco a b) : rvwmoOb H W (ab a) (ab b) := by
  obtain ⟨ha, hb⟩ := L.ecoZugriff hk h
  exact L.zkPfadOb hk (ecoInZk h) ha hb

theorem konsistentVonOb (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W) : G.Konsistent where
  wf := L.wf hk
  hb_irrefl := by
    intro a ha
    exact L.zkAzyklisch hk a (hbInZk ha)
  kohaerent := by
    intro a b hh he
    obtain ⟨hb, ha⟩ := L.ecoZugriff hk he
    exact hk.2.2.1 (ab a)
      (rvwmoOb_trans (L.hbAccKette hk hh ha hb) (L.ecoInOb hk he))
  atomar := by
    intro w u w' hrfu hu hmo1 hmo2
    exact L.atomar hk hrfu hu hmo1 hmo2
  psc := by
    intro a ha
    have hp : Relation.TransGen (fun x y => Relation.TransGen (zkSchritt G) x y) a a :=
      transGen_mono (fun x y hxy => pscInZk hxy) ha
    exact L.zkAzyklisch hk a (transGen_von_trans (r := fun x y : E => Relation.TransGen (zkSchritt G) x y)
      (fun _ _ _ h1 h2 => Relation.TransGen.trans h1 h2) hp)
  ohneLB := by
    intro a ha
    exact L.zkAzyklisch hk a (transGen_mono (fun x y hxy => porfInZk hxy) ha)
  liest_vorher := by
    intro w u hrfu hu
    exact L.liest_vorher hk hrfu hu

end LowerRiscV

/-- **The unconditional lowering correctness statement.** An RVWMO-consistent target of a lowered
    source gives an RC11-consistent source. No seq_cst or fence-free premise remains. -/
def LowerRiscVKorrektAussage : Prop :=
  ∀ {E F Ort Wert : Type} (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscV G H W ab → RvwmoKonsistent H W → G.Konsistent

theorem lowerRiscVKorrekt : LowerRiscVKorrektAussage := by
  intro E F Ort Wert G H W ab L hk
  exact L.konsistentVonOb hk

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
