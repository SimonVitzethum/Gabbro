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

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
