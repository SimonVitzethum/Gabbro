/-
  File:      core/Core/Target/RiscV/Treue.lean
  Subject:   The RVWMO instance of the neutral duty `Rc11FaithfulAussage` (Core/Speicher/Treue.lean):
             every RVWMO-consistent target that is the image of an RC11 source under the lowering
             carries RC11 consistency back to the source, via `lowerRiscVKorrekt`.
-/
module

public import Core.Target.RiscV.Lowering.KorrektUnbedingt
public import Core.Speicher.Treue

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

/-- **The RVWMO target execution** over the given locations and values: an RVWMO graph with its
    world, over any event type. -/
structure RiscVTgt (Ort Wert : Type) where
  F : Type
  graph : Graph F Ort Wert
  welt : Welt F

/-- **RVWMO consistency** of a target execution. -/
def riscVKonsistent {Ort Wert : Type} (t : RiscVTgt Ort Wert) : Prop :=
  RvwmoKonsistent t.graph t.welt

/-- **The RVWMO lowering image**: `t` is the image of the RC11 source `G` when some event map
    carries `G` onto `t` through the lowering. -/
def riscVBild {E Ort Wert : Type} (G : Graph E Ort Wert) (t : RiscVTgt Ort Wert) : Prop :=
  ∃ ab : E → t.F, LowerRiscV G t.graph t.welt ab

/-- **RVWMO is RC11-faithful**: every RVWMO-consistent image of a source graph forces the
    source to be RC11-consistent. -/
theorem lowerRiscV_rc11Faithful :
    Rc11FaithfulAussage RiscVTgt riscVKonsistent riscVBild := by
  intro E Ort Wert G t him htgt
  obtain ⟨ab, L⟩ := him
  exact lowerRiscVKorrekt G t.graph t.welt ab L htgt

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
