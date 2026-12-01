/-
  File:      core/Core/Target/X86/Treue.lean
  Subject:   The x86-TSO instance of the neutral duty `Rc11FaithfulAussage` (Core/Speicher/Treue.lean):
             every TSO-consistent target that is the image of an RC11 source under the lowering
             carries RC11 consistency back to the source, via `xlower_korrekt`.
-/
module

public import Core.Target.X86.Lowering.Korrekt
public import Core.Speicher.Litmus.Treue

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

/-- **The x86-TSO target execution**: no data beyond the target graph itself. -/
def X86Tgt (_F _Ort _Wert : Type) (_ : Graph _F _Ort _Wert) : Type := Unit

/-- **x86-TSO consistency** of a target execution. -/
def x86Konsistent {F Ort Wert : Type} {H : Graph F Ort Wert}
    (_ : X86Tgt F Ort Wert H) : Prop :=
  H.XtsoKonsistent

/-- **The x86 lowering image**: the target is the image of the RC11 source `G` when some event
    map carries `G` onto it field by field. -/
def x86Bild {E Ort Wert : Type} (G : Graph E Ort Wert) {F : Type}
    {H : Graph F Ort Wert} (_ : X86Tgt F Ort Wert H) : Prop :=
  ∃ g : E → F, Abbildung G H g

/-- **x86-TSO is RC11-faithful**: every TSO-consistent image of a source graph forces the
    source to be RC11-consistent. -/
theorem xLower_rc11Faithful : Rc11FaithfulAussage X86Tgt x86Konsistent x86Bild := by
  intro E Ort Wert G F H t him htgt
  obtain ⟨g, A⟩ := him
  exact xlower_korrekt E F Ort Wert G H g A htgt

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
