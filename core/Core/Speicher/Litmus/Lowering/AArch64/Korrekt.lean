/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Korrekt.lean
  Subject:   LOWERING PROOF, PARTS (b) and (c): the ordering obligations. If every RC11 ordering
             edge (`hb`, `eco`, `po ∪ rf`, `psc`) between source events is ordered by `a64ob` of
             the target, then the AArch64 axioms give every RC11 axiom: `hb` and `psc` cannot be
             cyclic and `hb ; eco?` and `po ∪ rf` cannot be cyclic. The mapping's fields (acquire,
             release, the no-thin-air branch, the DMB fences) discharge these obligations for the
             ordered fragment in Ordnung.lean; the obligations themselves are the compiler's
             ordering contract and are stated in the row's vocabulary only.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Kohaerenz

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

namespace LowerAArch64

/-- `a64ob` is transitive, so a path of `a64ob` paths is itself an `a64ob` path; the row's
    irreflexivity therefore makes `a64ob` acyclic in the sense of the relation algebra. -/
theorem a64ob_azyklisch (hk : H.a64AArch64Konsistent Z) : Azyklisch (H.a64ob Z) := by
  intro a ha
  exact hk.extern a (transGen_von_trans (fun _ _ _ h1 h2 => a64ob_trans h1 h2) ha)

/-- **Part (b), happens-before is irreflexive.** A source `hb` cycle is an `a64ob` cycle in the
    target, which the row forbids. -/
theorem hb_irrefl_von_ob (hk : H.a64AArch64Konsistent Z)
    (hhb : ∀ a b, G.hb a b → H.a64ob Z (ab a) (ab b)) : ∀ a, ¬ G.hb a a := by
  intro a ha
  exact a64ob_azyklisch hk (ab a) (transGen_abbild ab (fun _ _ h => hhb _ _ h) ha)

/-- **Part (b), coherence.** `hb ; eco?` is irreflexive: with `hb` and `eco` both carried into
    `a64ob`, an `hb`-edge and an `eco`-edge back form an `a64ob` cycle. The identity case is
    `hb_irrefl_von_ob`. -/
theorem kohaerent_von_ob (hk : H.a64AArch64Konsistent Z)
    (hhb : ∀ a b, G.hb a b → H.a64ob Z (ab a) (ab b))
    (heco : ∀ a b, G.eco a b → H.a64ob Z (ab a) (ab b)) :
    ∀ a b, G.hb a b → ¬ G.eco b a := by
  intro a b hh he
  exact hk.extern (ab a) (a64ob_trans (hhb a b hh) (heco b a he))

/-- **Part (b), no thin air.** `po ∪ rf` is acyclic: each step is carried into `a64ob`. -/
theorem ohneLB_von_ob (hk : H.a64AArch64Konsistent Z)
    (hporf : ∀ a b, G.porf a b → H.a64ob Z (ab a) (ab b)) : Azyklisch G.porf :=
  azyklisch_abbild ab (fun _ _ h => hporf _ _ h) (a64ob_azyklisch hk)

/-- **Part (c), the SC condition.** `psc` is acyclic: each step is carried into `a64ob`. -/
theorem psc_von_ob (hk : H.a64AArch64Konsistent Z)
    (hpsc : ∀ a b, G.psc a b → H.a64ob Z (ab a) (ab b)) : Azyklisch G.psc :=
  azyklisch_abbild ab (fun _ _ h => hpsc _ _ h) (a64ob_azyklisch hk)

/-- **The correctness theorem.** An AArch64-consistent target satisfying the four ordering
    obligations has an RC11-consistent source: no behaviour of the target is outside the source.
    Shape and atomicity come from Part (a), the four orderings from Parts (b) and (c). -/
theorem konsistent_von_ob (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hhb : ∀ a b, G.hb a b → H.a64ob Z (ab a) (ab b))
    (hporf : ∀ a b, G.porf a b → H.a64ob Z (ab a) (ab b))
    (heco : ∀ a b, G.eco a b → H.a64ob Z (ab a) (ab b))
    (hpsc : ∀ a b, G.psc a b → H.a64ob Z (ab a) (ab b)) : G.Konsistent where
  wf := L.wf hk
  hb_irrefl := hb_irrefl_von_ob hk hhb
  kohaerent := kohaerent_von_ob hk hhb heco
  atomar := L.atomar hk
  psc := psc_von_ob hk hpsc
  ohneLB := ohneLB_von_ob hk hporf
  liest_vorher := L.liest_vorher hk

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
