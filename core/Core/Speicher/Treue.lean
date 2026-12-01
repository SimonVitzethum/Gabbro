/-
  File:      core/Core/Speicher/Treue.lean
  Subject:   RC11 faithfulness: the neutral duty of a target-table row. A hardware memory model
             `Tgt` with its lowering `image` is RC11-faithful when every `tgtConsistent` target
             execution that is the image of a source graph forces the source graph to be
             RC11-consistent (`Graph.Konsistent`). The definition is parametric over the target
             execution type, its consistency predicate and the lowering relation; it names no
             architecture. Each architecture discharges it as an instance in `Core/Target/`.
-/
module

public import Core.Speicher.Konsistent

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **RC11 faithfulness of a hardware memory model with its lowering** (the duty of a
    target-table row): every consistent target execution that is the `image` of a source
    graph `G` carries RC11 consistency back to `G. Nothing about the target -- its event
    type, its extra relations, its fence vocabulary -- enters this statement. -/
def Rc11FaithfulAussage (Tgt : Type) (tgtConsistent : Tgt → Prop)
    (image : ∀ {E Ort Wert : Type}, Graph E Ort Wert → Tgt → Prop) : Prop :=
  ∀ {E Ort Wert : Type} (G : Graph E Ort Wert) (t : Tgt),
    image G t → tgtConsistent t → G.Konsistent

/-- The duty is satisfiable: the empty target (no executions at all) is vacuously faithful,
    since there is no consistent image whose source could fail to be RC11-consistent. -/
theorem rc11Faithful_empty :
    Rc11FaithfulAussage Empty (fun _ => False) (fun _ _ => True) :=
  fun _ _ _ ht => False.elim ht

end Gabbro.Core.Speicher
