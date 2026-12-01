/-
  File:      core/Core/Speicher/Treue.lean
  Subject:   RC11 faithfulness: the neutral duty of a target-table row. A hardware memory model
             `Tgt` with its lowering `image` is RC11-faithful when every `tgtConsistent` target
             execution that is the image of a source graph forces the source graph to be
             RC11-consistent (`Graph.Konsistent`). The definition is parametric over the target
             execution family, its consistency predicate and the lowering relation; it names no
             architecture. Each architecture discharges it as an instance in `Core/Target/`.
-/
module

public import Core.Speicher.Konsistent

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **RC11 faithfulness of a hardware memory model with its lowering** (the duty of a
    target-table row): every consistent target execution that is the `image` of a source
    graph `G` carries RC11 consistency back to `G`. Nothing about the target -- its event
    type, its extra relations, its fence vocabulary -- enters this statement. -/
def Rc11FaithfulAussage (Tgt : (Ort Wert : Type) → Type)
    (tgtConsistent : ∀ {Ort Wert : Type}, Tgt Ort Wert → Prop)
    (image : ∀ {E Ort Wert : Type}, Graph E Ort Wert → Tgt Ort Wert → Prop) : Prop :=
  ∀ {E Ort Wert : Type} (G : Graph E Ort Wert) (t : Tgt Ort Wert),
    image G t → tgtConsistent t → G.Konsistent

/-- The empty target family: no executions at all. -/
def EmptyTgt (_Ort _Wert : Type) : Type := Empty

/-- Nothing is consistent in the empty target. -/
def emptyKonsistent {Ort Wert : Type} (_ : EmptyTgt Ort Wert) : Prop := False

/-- Every source graph trivially maps into the empty target. -/
def emptyBild {E Ort Wert : Type} (_ : Graph E Ort Wert) (_ : EmptyTgt Ort Wert) : Prop :=
  True

/-- The duty is satisfiable: the empty target (no executions at all) is vacuously faithful,
    since there is no consistent image whose source could fail to be RC11-consistent. -/
theorem rc11Faithful_empty :
    Rc11FaithfulAussage EmptyTgt emptyKonsistent emptyBild := by
  intro E Ort Wert G t _ ht
  exact ht.elim

end Gabbro.Core.Speicher
