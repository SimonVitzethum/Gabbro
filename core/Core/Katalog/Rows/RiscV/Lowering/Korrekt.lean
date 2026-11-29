/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Korrekt.lean
  Subject:   LOWERING PROOF, PARTS (b) and (c): ordering. Write `rvwmoOb` for the transitive closure
             of the row's model relation `mo | rfe | fr | ppo`. RVWMO makes that relation acyclic.
             If every RC11 ordering edge (`hb`, `eco`, `po u rf`, `psc`) between source events is
             carried into `rvwmoOb` of the target, then no RC11 ordering cycle exists. The mapping
             establishes those four ordering obligations for the ordered fragment (acquire and
             release annotations, RCsc, the blessed fences and the no-thin-air control branch);
             the obligations themselves are the compiler's ordering contract, stated only in the
             row's vocabulary.
 -/
module

public import Core.Katalog.Rows.RiscV.Lowering.Kohaerenz

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

/-- **Ordered-before in RVWMO:** the transitive closure of `modellSchritt`. The row's model axiom
    says this relation is irreflexive, which is exactly its acyclicity. -/
abbrev rvwmoOb (H : Graph F Ort Wert) (W : Welt F) (a b : F) : Prop :=
  Relation.TransGen (modellSchritt H W) a b

namespace LowerRiscV

/-- `rvwmoOb` is transitive, so a path of `rvwmoOb` paths is itself an `rvwmoOb` path. -/
theorem rvwmoOb_trans {a b c : F} (h1 : rvwmoOb H W a b) (h2 : rvwmoOb H W b c) :
    rvwmoOb H W a c := Relation.TransGen.trans h1 h2

/-- The row's model axiom gives acyclicity of `rvwmoOb`. -/
theorem rvwmoOb_azyklisch (hk : RvwmoKonsistent H W) : Azyklisch (rvwmoOb H W) := by
  intro a ha
  exact hk.2.2.1 a (transGen_von_trans (r := rvwmoOb H W)
    (fun _ _ _ h1 h2 => rvwmoOb_trans (H := H) (W := W) h1 h2) ha)

/-- **Part (b), happens-before is irreflexive.** A source `hb` cycle maps to an `rvwmoOb` cycle. -/
theorem hb_irrefl_von_ob (hk : RvwmoKonsistent H W)
    (hhb : ∀ a b, G.hb a b → rvwmoOb H W (ab a) (ab b)) : ∀ a, ¬ G.hb a a := by
  intro a ha
  apply rvwmoOb_azyklisch hk (ab a)
  exact transGen_abbild ab (fun _ _ h => hhb _ _ (Relation.TransGen.single h)) ha

/-- **Part (b), coherence.** `hb ; eco?` is irreflexive: an `hb` edge and an `eco` edge back form
    an `rvwmoOb` cycle. -/
theorem kohaerent_von_ob (hk : RvwmoKonsistent H W)
    (hhb : ∀ a b, G.hb a b → rvwmoOb H W (ab a) (ab b))
    (heco : ∀ a b, G.eco a b → rvwmoOb H W (ab a) (ab b)) :
    ∀ a b, G.hb a b → ¬ G.eco b a := by
  intro a b hh he
  exact hk.2.2.1 (ab a) (rvwmoOb_trans (hhb a b hh) (heco b a he))

/-- **Part (b), no thin air.** `po u rf` is acyclic: every step is carried into `rvwmoOb`. -/
theorem ohneLB_von_ob (hk : RvwmoKonsistent H W)
    (hporf : ∀ a b, G.porf a b → rvwmoOb H W (ab a) (ab b)) : Azyklisch G.porf :=
  azyklisch_abbild ab (fun _ _ h => hporf _ _ h) (rvwmoOb_azyklisch hk)

/-- **Part (c), the SC condition.** `psc` is acyclic: every step is carried into `rvwmoOb`. -/
theorem psc_von_ob (hk : RvwmoKonsistent H W)
    (hpsc : ∀ a b, G.psc a b → rvwmoOb H W (ab a) (ab b)) : Azyklisch G.psc :=
  azyklisch_abbild ab (fun _ _ h => hpsc _ _ h) (rvwmoOb_azyklisch hk)

/-- **The correctness theorem.** An RVWMO-consistent target satisfying the four ordering
    obligations has an RC11-consistent source: no behaviour of the target lies outside the source.
    Shape and atomicity come from Part (a), the four orderings from Parts (b) and (c). -/
theorem konsistent_von_ob (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    (hhb : ∀ a b, G.hb a b → rvwmoOb H W (ab a) (ab b))
    (heco : ∀ a b, G.eco a b → rvwmoOb H W (ab a) (ab b))
    (hporf : ∀ a b, G.porf a b → rvwmoOb H W (ab a) (ab b))
    (hpsc : ∀ a b, G.psc a b → rvwmoOb H W (ab a) (ab b)) : G.Konsistent where
  wf := L.wf hk
  hb_irrefl := hb_irrefl_von_ob hk hhb
  kohaerent := kohaerent_von_ob hk hhb heco
  atomar := by
    intro w u w' hrf hu hmo
    exact L.atomar hk hrf hu hmo
  psc := psc_von_ob hk hpsc
  ohneLB := ohneLB_von_ob hk hporf
  liest_vorher := by
    intro w u hrf hu
    exact L.liest_vorher hk hrf hu

end LowerRiscV

/-- **Parts (b) and (c) statement.** Given the four ordering obligations, the source is RC11
    consistent, including irreflexive `hb`, coherence, acyclic `po u rf` and acyclic `psc`. -/
def LowerRiscVKorrektAussage : Prop :=
  ∀ {E F Ort Wert : Type} (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscV G H W ab → RvwmoKonsistent H W →
      (∀ a b, G.hb a b → rvwmoOb H W (ab a) (ab b)) →
      (∀ a b, G.eco a b → rvwmoOb H W (ab a) (ab b)) →
      (∀ a b, G.porf a b → rvwmoOb H W (ab a) (ab b)) →
      (∀ a b, G.psc a b → rvwmoOb H W (ab a) (ab b)) →
      G.Konsistent

/-- Parts (b) and (c) are proved in full, conditional on the compiler's ordering contract. -/
theorem lowerRiscVKorrekt : LowerRiscVKorrektAussage := by
  intro E F Ort Wert G H W ab L hk hhb heco hporf hpsc
  exact L.konsistent_von_ob hk hhb heco hporf hpsc

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
