/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/StandardAussage.lean
  Subject:   THE TARGET STATEMENT for correctness of the cheap RVWMO lowering, together with the
              strongest unconditional part proved so far: shape, atomicity and the coherence case whose
              happens-before side is plain program order. The remaining obligations are named in the
              report; no unproved statement is asserted as a theorem here.
  -/
module

public import Core.Katalog.Rows.RiscV.Lowering.StandardPfad

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

/-- **The full correctness target for the cheap lowering.** An RVWMO-consistent target of a
     standard-lowered source gives an RC11-consistent source. This is a statement, not a theorem:
     the obligations that need internal reads-from are tracked separately. -/
def LowerRiscVKorrektStandardAussage : Prop :=
  ∀ {E F Ort Wert : Type} (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscVStandard G H W ab → RvwmoKonsistent H W → G.Konsistent

/-- **The unconditional part proved for the cheap lowering.** Besides shape and atomicity it
     includes coherence whenever the `hb` side is plain program order between accesses at one
     location; the target's coherence axiom closes that case directly. -/
def LowerRiscVKorrektStandardTeil2Aussage : Prop :=
  ∀ {E F Ort Wert : Type} (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscVStandard G H W ab → RvwmoKonsistent H W →
      G.Wohlgeformt ∧
      (∀ w u, G.rf w u → G.istRmw u → G.mo w u) ∧
      (∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u) ∧
      (∀ a b, G.po a b → G.ort a = G.ort b → ¬ G.eco b a)

/-- Part two is proved in full. -/
theorem lowerRiscVKorrektStandardTeil2 : LowerRiscVKorrektStandardTeil2Aussage := by
  intro E F Ort Wert G H W ab L hk
  refine ⟨L.wf hk, ?_, ?_, ?_⟩
  · intro w u hrf hu
    exact L.liest_vorher hk hrf hu
  · intro w u w' hrf hu hmo
    exact L.atomar hk hrf hu hmo
  · intro a b hpo hort he
    exact L.kohaerentVonPo hk hpo hort he

/-
  OPEN STEP (full cheap-lowering correctness). The four RC11 obligations that remain need a
  combined target relation, because neither RVWMO axiom alone carries every edge the cheap mapping
  produces: `rvwmoOb = (mo | rfe | rb | ppo)⁺` omits internal reads-from and plain same-location
  program order, both of which lie in `kohaerenzSchritt = mo | rf | rb | po-loc`.

    (1) In StandardPfad.lean, add
          theorem hbBildInObOderKoh (L) (hk) {a b} (h : G.hb a b)
            (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b) :
            Relation.TransGen (ObOderKohSchritt H W) (ab a) (ab b)
        Proof sketch: induct over the `po ∪ sw` path, keeping the last access. Collapse each maximal
        po run whose end is a strong write by `poVorFreigabeInOb` (StandardOrdnung.lean:60) and each
        whose start is a strong read by `poNachErwerbInOb` (StandardOrdnung.lean:52); transitive po
        makes the intermediate relaxed edges unnecessary. Each sw step is discharged by
        `swKlassischObOderKoh` above (fence-ended variants follow `swPoKern`, Kette.lean:51).

    (2) `ecoBildInObOderKoh` is `ecoInKoh` (StandardOrdnung.lean:117) lifted into the combined step.

    (3) In a `porf` cycle each maximal po segment runs from a read into a write, hence is one
        `poLesenSchreibenInOb` step (StandardOrdnung.lean:75); external reads-from is a `rvwmoOb`
        step and internal reads-from a `po-loc` step by `rfInternPo`.

    (4) Every sc–sc `psc` edge is rule 7 (`poScInOb`, StandardOrdnung.lean:68); the fence and
        `hb ; eco ; hb` branches follow (1)–(3) as in `pscInZk` (Kette.lean:113).

    (5) THE GAP: acyclicity of the combined relation on the mapped image. Global
        `Azyklisch (ObOderKohSchritt H W)` is false: a target with two relaxed loads of one write
        and a backwards `addrDep` closes `po-loc ; ppo9` while both RVWMO axioms hold. The lemma must
        therefore speak about the specific steps produced by (1)–(4):
          theorem bildZyklusFalsch (L) (hk) {a : E} (h : Relation.TransGen
            (fun x y : E => Relation.TransGen (ObOderKohSchritt H W) (ab x) (ab y)) a a) : False
        Proof sketch: a shortest cycle must contain a `koh`-only step (relaxed store→load `po-loc`
        or internal reads-from from a relaxed write) and a `modellSchritt`-only step (a cross-hart
        edge or a protected po edge). Every other mapped step is either in `kohSchritt` or in
        `modellSchritt`; collapsing maximal runs gives a cycle in one of the two axiom relations,
        contradicting `hk.2.1` or `hk.2.2.1`. A finite proof needs an explicit case split on the
        first `koh`-only step, with the `rfInternPo` attachment of standard mapping.

   Once (1)–(5) are proved, `lowerRiscVKorrektStandard : LowerRiscVKorrektStandardAussage` follows by
   `konsistentVonOb` (KorrektUnbedingt.lean:61) adapted to the combined relation, and the old
   `lowerRiscVKorrekt` is then `fun L hk => lowerRiscVKorrektStandard (standardVonUeberfenzt L) hk`
   (StandardVergleich.lean:26).

   IMM ROUTE (not completed). The alternative is `RvwmoKonsistent H W -> ImmKonsistent H I ->
   H.Konsistent -> G.Konsistent`, with `I` the pullback of `rvwmoImmZusatz W` along `ab` and the
   last step `Einbettung.konsistent`. The hardware-side transfer is `rvwmo_to_imm` in
   `Speicher/Litmus/Imm/RiscV.lean`; its basis clauses (shape, completeness, RMW atomicity,
    source-before-update) and the external `ar` edges are proved there. The model was aligned with
    the authoritative RVWMO definition: rules 12/13 require the intervening instruction in program
    order, and rule 14 carries transitive dependency chains; `immDepsKetteInModell` transfers those
    chains. Under the full-barrier-fence premise of the cheap lowering, `immBobZaunPfadInModell`
    contracts IMM fence barriers and `scBasisInArVonZaunen` carries SC-fence `pscBasis`; the
    same-location strong-RMW case is `starkPoLocInModell`. The remaining blockers are: the
    `hb;eco` transfer of (1) above (the restricted alternation lemma; global
    `ObOderKohSchritt` acyclicity is false), the strong-RMW cross-location `ar` clause, the
    SC-access branch of `scBasisInAr`, and IMM `bob` fences without a full-barrier premise.
   -/

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
