/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Korrekt.lean
  Subject:   ORDERED-BEFORE in the RVWMO target. `rvwmoOb` is the transitive closure of the row's
             model relation `mo | rfe | rb | ppo`; the row's axiom makes it irreflexive. The
             lowering's ordering obligations are proved from the mapping in `Ordnung.lean` and are
             consumed there; this module holds only the target-side vocabulary they are written in.
-/
module

public import Core.Katalog.Rows.RiscV.Lowering.Kohaerenz

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

/-- **Ordered-before in RVWMO:** the transitive closure of `modellSchritt`. The row's model axiom
    says this relation is irreflexive, which is exactly its acyclicity. -/
abbrev rvwmoOb (H : Graph F Ort Wert) (W : Welt F) (a b : F) : Prop :=
  Relation.TransGen (modellSchritt H W) a b

namespace LowerRiscV

/-- `rvwmoOb` is transitive, so a path of `rvwmoOb` paths is itself an `rvwmoOb` path. -/
theorem rvwmoOb_trans {a b c : F} (h1 : rvwmoOb H W a b) (h2 : rvwmoOb H W b c) :
    rvwmoOb H W a c := Relation.TransGen.trans h1 h2

/-- The row's model axiom gives acyclicity of `rvwmoOb`. -/
theorem rvwmoOb_azyklisch (hk : RvwmoKonsistent H W) : Azyklisch (rvwmoOb H W) := by
  intro a ha
  exact hk.2.2.1 a (transGen_von_trans (r := rvwmoOb H W)
    (fun _ _ _ h1 h2 => rvwmoOb_trans (H := H) (W := W) h1 h2) ha)

end LowerRiscV

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
