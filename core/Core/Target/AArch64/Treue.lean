/-
  File:      core/Core/Target/AArch64/Treue.lean
  Subject:   The AArch64 instance of the neutral duty `Rc11FaithfulAussage` (Core/Speicher/Treue.lean):
             every AArch64-consistent target that is the image of an RC11 source under the lowering
             -- with the four ordering obligations carried into `a64ob` -- carries RC11 consistency
             back to the source, via `lowerAArch64_korrekt`. The unconditional transfer (without the
             obligations) stays open; its missing link is named in Core/Target/Imm/Komposition.lean.
-/
module

public import Core.Target.AArch64.Lowering.Katalog
public import Core.Speicher.Treue

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

namespace LowerAArch64

universe u

/-- **The AArch64 target execution**: an AArch64 graph with its extra relations, over any event,
    location and value types. -/
def AArch64Tgt : Type (u + 1) :=
  Σ' (F : Type u), Σ' (Ort : Type u), Σ' (Wert : Type u), Graph F Ort Wert × a64Zusatz F

/-- **AArch64 consistency** of a target execution. -/
def aarch64Konsistent (t : AArch64Tgt) : Prop := t.2.2.2.1.a64AArch64Konsistent t.2.2.2.2

/-- **The AArch64 lowering image**: `t` is the image of the RC11 source `G` when both share
    locations and values, some event map carries `G` onto `t` through the lowering, and the four
    RC11 orderings (`hb`, `porf`, `eco`, `psc`) are carried into the target's `a64ob`. -/
def aarch64Bild {E : Type u} {Ort Wert : Type u} (G : Graph E Ort Wert) (t : AArch64Tgt) : Prop :=
  ∃ F' : Type u, ∃ Ht : Graph F' Ort Wert, ∃ Zt : a64Zusatz F',
    t = ⟨F', Ort, Wert, Ht, Zt⟩ ∧ ∃ ab : E → F',
      LowerAArch64 G Ht Zt ab ∧
      (∀ a b, G.hb a b → Ht.a64ob Zt (ab a) (ab b)) ∧
      (∀ a b, G.porf a b → Ht.a64ob Zt (ab a) (ab b)) ∧
      (∀ a b, G.eco a b → Ht.a64ob Zt (ab a) (ab b)) ∧
      (∀ a b, G.psc a b → Ht.a64ob Zt (ab a) (ab b))

/-- **AArch64 is RC11-faithful on the ordered fragment**: every AArch64-consistent image of a
    source graph whose RC11 orderings reach the target's `a64ob` forces the source to be
    RC11-consistent. -/
theorem lowerAArch64_rc11Faithful :
    Rc11FaithfulAussage AArch64Tgt aarch64Konsistent aarch64Bild := by
  intro E Ort Wert G t him htgt
  obtain ⟨F', Ht, Zt, rfl, ab, L, hhb, hporf, heco, hpsc⟩ := him
  exact lowerAArch64_korrekt E F' Ort Wert G Ht Zt ab L htgt hhb hporf heco hpsc

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
