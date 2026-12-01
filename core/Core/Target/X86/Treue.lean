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

/-- **The x86-TSO target execution** over the given locations and values: a TSO graph over any
    event type. -/
structure X86Tgt (Ort Wert : Type) where
  F : Type
  graph : Graph F Ort Wert

/-- **x86-TSO consistency** of a target execution. -/
def x86Konsistent {Ort Wert : Type} (t : X86Tgt Ort Wert) : Prop := t.graph.XtsoKonsistent

/-- **The x86 lowering image**: `t` is the image of the RC11 source `G` when some event map
    carries `G` onto `t` field by field. -/
def x86Bild {E Ort Wert : Type} (G : Graph E Ort Wert) (t : X86Tgt Ort Wert) : Prop :=
  ∃ g : E → t.F, Abbildung G t.graph g

/-- **x86-TSO is RC11-faithful**: every TSO-consistent image of a source graph forces the
    source to be RC11-consistent. -/
theorem xLower_rc11Faithful : Rc11FaithfulAussage X86Tgt x86Konsistent x86Bild := by
  intro E Ort Wert G t him htgt
  obtain ⟨g, A⟩ := him
  exact xlower_korrekt E t.F Ort Wert G t.graph g A htgt

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
