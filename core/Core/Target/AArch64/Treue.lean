/-
  File:      core/Core/Target/AArch64/Treue.lean
  Subject:   The AArch64 instance of the neutral duty `Rc11FaithfulAussage` (Core/Speicher/Treue.lean):
             every AArch64-consistent target that is the image of an RC11 source under the lowering
             -- with the four orderings carried into `a64ob` -- carries RC11 consistency back to the
             source, via `lowerAArch64_korrekt`. The unconditional transfer (without the
             obligations) stays open; its missing link is named in Core/Target/Imm/Komposition.lean.
-/
module

public import Core.Target.AArch64.Lowering.Katalog
public import Core.Speicher.Treue

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

namespace LowerAArch64

/-- **The AArch64 target execution** over the given locations and values: an AArch64 graph with
    its extra relations, over any event type. -/
structure AArch64Tgt (Ort Wert : Type) where
  F : Type
  graph : Graph F Ort Wert
  z : a64Zusatz F

/-- **AArch64 consistency** of a target execution. -/
def aarch64Konsistent {Ort Wert : Type} (t : AArch64Tgt Ort Wert) : Prop :=
  t.graph.a64AArch64Konsistent t.z

/-- **The AArch64 lowering image**: `t` is the image of the RC11 source `G` when some event map
    carries `G` onto `t` through the lowering and the four RC11 orderings (`hb`, `porf`, `eco`,
    `psc`) are carried into the target's `a64ob`. -/
def aarch64Bild {E Ort Wert : Type} (G : Graph E Ort Wert) (t : AArch64Tgt Ort Wert) : Prop :=
  ∃ ab : E → t.F,
    LowerAArch64 G t.graph t.z ab ∧
    (∀ a b, G.hb a b → t.graph.a64ob t.z (ab a) (ab b)) ∧
    (∀ a b, G.porf a b → t.graph.a64ob t.z (ab a) (ab b)) ∧
    (∀ a b, G.eco a b → t.graph.a64ob t.z (ab a) (ab b)) ∧
    (∀ a b, G.psc a b → t.graph.a64ob t.z (ab a) (ab b))

/-- **AArch64 is RC11-faithful on the ordered fragment**: every AArch64-consistent image of a
    source graph whose RC11 orderings reach the target's `a64ob` forces the source to be
    RC11-consistent. -/
theorem lowerAArch64_rc11Faithful :
    Rc11FaithfulAussage AArch64Tgt aarch64Konsistent aarch64Bild := by
  intro E Ort Wert G t him htgt
  obtain ⟨ab, L, hhb, hporf, heco, hpsc⟩ := him
  exact lowerAArch64_korrekt E t.F Ort Wert G t.graph t.z ab L htgt hhb hporf heco hpsc

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
