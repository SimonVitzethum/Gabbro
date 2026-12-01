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

/-- **The RVWMO target execution**: an RVWMO graph with its world, over any event, location
    and value types. -/
def RiscVTgt : Type := Σ' (F : Type) (T : Type × Type), Graph F T.1 T.2 × Welt F

/-- **RVWMO consistency** of a target execution. -/
def riscVKonsistent (t : RiscVTgt) : Prop := RvwmoKonsistent t.2.2.1 t.2.2.2

/-- **The RVWMO lowering image**: `t` is the image of the RC11 source `G` when both share
    locations and values and some event map carries `G` onto `t` through the lowering. -/
def riscVBild {E Ort Wert : Type} (G : Graph E Ort Wert) (t : RiscVTgt) : Prop :=
  ∃ F' : Type, ∃ Ht : Graph F' Ort Wert, ∃ Wt : Welt F',
    t = ⟨F', ⟨Ort, Wert⟩, Ht, Wt⟩ ∧ ∃ ab : E → F', LowerRiscV G Ht Wt ab

/-- **RVWMO is RC11-faithful**: every RVWMO-consistent image of a source graph forces the
    source to be RC11-consistent. -/
theorem lowerRiscV_rc11Faithful :
    Rc11FaithfulAussage RiscVTgt riscVKonsistent riscVBild := by
  intro E Ort Wert G t him htgt
  obtain ⟨F', Ht, Wt, rfl, ab, L⟩ := him
  exact lowerRiscVKorrekt G Ht Wt ab L htgt

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
