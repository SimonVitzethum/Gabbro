/-
  File:      core/Core/Target/X86/Treue.lean
  Subject:   The x86-TSO instance of the neutral duty `Rc11FaithfulAussage` (Core/Speicher/Treue.lean):
             every TSO-consistent target that is the image of an RC11 source under the lowering
             carries RC11 consistency back to the source, via `xlower_korrekt`.
-/
module

public import Core.Target.X86.Lowering.Korrekt
public import Core.Speicher.Treue

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

universe u

/-- **The x86-TSO target execution**: a TSO graph over any event, location and value types. -/
def X86Tgt : Type (u + 1) :=
  Σ' (F : Type u), Σ' (Ort : Type u), Σ' (Wert : Type u), Graph F Ort Wert

/-- **x86-TSO consistency** of a target execution. -/
def x86Konsistent (t : X86Tgt) : Prop := t.2.2.2.XtsoKonsistent

/-- **The x86 lowering image**: `t` is the image of the RC11 source `G` when both share
    locations and values and some event map carries `G` onto `t` field by field. -/
def x86Bild {E : Type u} {Ort Wert : Type u} (G : Graph E Ort Wert) (t : X86Tgt) : Prop :=
  ∃ F' : Type u, ∃ Ht : Graph F' Ort Wert, t = ⟨F', Ort, Wert, Ht⟩ ∧
    ∃ g : E → F', Abbildung G Ht g

/-- **x86-TSO is RC11-faithful**: every TSO-consistent image of a source graph forces the
    source to be RC11-consistent. -/
theorem xLower_rc11Faithful : Rc11FaithfulAussage X86Tgt x86Konsistent x86Bild := by
  intro E Ort Wert G t him htgt
  obtain ⟨F', Ht, rfl, g, A⟩ := him
  exact xlower_korrekt E F' Ort Wert G Ht g A htgt

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
