/-
  File:      core/Core/Target/RiscV/Treue.lean
  Subject:   The RVWMO instance of the neutral duty `Rc11FaithfulAussage` (Core/Speicher/Treue.lean):
             every RVWMO-consistent target that is the image of an RC11 source under the lowering
             carries RC11 consistency back to the source, via `lowerRiscVKorrekt`.
-/
module

public import Core.Target.RiscV.Lowering.KorrektUnbedingt
public import Core.Speicher.Litmus.Treue

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

/-- **The RVWMO target execution**: the target graph plus its world. -/
def RiscVTgt (F : Type) (_Ort _Wert : Type) (_ : Graph F _Ort _Wert) : Type := Welt F

/-- **RVWMO consistency** of a target execution. -/
def riscVKonsistent {F Ort Wert : Type} {H : Graph F Ort Wert}
    (t : RiscVTgt F Ort Wert H) : Prop :=
  RvwmoKonsistent H t

/-- **The RVWMO lowering image**: the target is the image of the RC11 source `G` when some
    event map carries `G` onto it through the lowering. -/
def riscVBild {E Ort Wert : Type} (G : Graph E Ort Wert) {F : Type}
    {H : Graph F Ort Wert} (t : RiscVTgt F Ort Wert H) : Prop :=
  ∃ ab : E → F, LowerRiscV G H t ab

/-- **RVWMO is RC11-faithful**: every RVWMO-consistent image of a source graph forces the
    source to be RC11-consistent. -/
theorem lowerRiscV_rc11Faithful :
    Rc11FaithfulAussage RiscVTgt riscVKonsistent riscVBild := by
  intro E Ort Wert G F H t him htgt
  obtain ⟨ab, L⟩ := him
  exact lowerRiscVKorrekt G H t ab L htgt

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
