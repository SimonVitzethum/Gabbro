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
public import Core.Speicher.Litmus.Treue

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

namespace LowerAArch64

/-- **The AArch64 target execution**: the target graph plus its extra relations. -/
def AArch64Tgt (F : Type) (_Ort _Wert : Type) (_ : Graph F _Ort _Wert) : Type :=
  a64Zusatz F

/-- **AArch64 consistency** of a target execution. -/
def aarch64Konsistent {F Ort Wert : Type} {H : Graph F Ort Wert}
    (t : AArch64Tgt F Ort Wert H) : Prop :=
  H.a64AArch64Konsistent t

/-- **The AArch64 lowering image**: the target is the image of the RC11 source `G` when some
    event map carries `G` onto it through the lowering and the four RC11 orderings (`hb`,
    `porf`, `eco`, `psc`) are carried into the target's `a64ob`. -/
def aarch64Bild {E Ort Wert : Type} (G : Graph E Ort Wert) {F : Type}
    {H : Graph F Ort Wert} (t : AArch64Tgt F Ort Wert H) : Prop :=
  ∃ ab : E → F,
    LowerAArch64 G H t ab ∧
    (∀ a b, G.hb a b → H.a64ob t (ab a) (ab b)) ∧
    (∀ a b, G.porf a b → H.a64ob t (ab a) (ab b)) ∧
    (∀ a b, G.eco a b → H.a64ob t (ab a) (ab b)) ∧
    (∀ a b, G.psc a b → H.a64ob t (ab a) (ab b))

/-- **AArch64 is RC11-faithful on the ordered fragment**: every AArch64-consistent image of a
    source graph whose RC11 orderings reach the target's `a64ob` forces the source to be
    RC11-consistent. -/
theorem lowerAArch64_rc11Faithful :
    Rc11FaithfulAussage AArch64Tgt aarch64Konsistent aarch64Bild := by
  intro E Ort Wert G F H t him htgt
  obtain ⟨ab, L, hhb, hporf, heco, hpsc⟩ := him
  exact lowerAArch64_korrekt E F Ort Wert G H t ab L htgt hhb hporf heco hpsc

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
