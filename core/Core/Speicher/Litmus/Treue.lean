/-
  File:      core/Core/Speicher/Litmus/Treue.lean
  Subject:   RC11 faithfulness: the neutral duty of a target-table row. A hardware memory model
             with its lowering is RC11-faithful when every consistent target execution that is
             the image of a source graph forces the source graph to be RC11-consistent
             (`Graph.Konsistent`). The definition is parametric over the target execution family
             `Tgt` (indexed by the target graph), its consistency predicate and the lowering
             relation; it names no architecture. Each architecture discharges it as an instance
             in `Core/Target/`.
-/
module

public import Core.Speicher.Konsistent

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **RC11 faithfulness of a hardware memory model with its lowering** (the duty of a
    target-table row): every consistent target execution that is the `image` of a source
    graph `G` carries RC11 consistency back to `G`. Nothing about the target -- its event
    type, its extra relations, its fence vocabulary -- enters this statement. -/
def Rc11FaithfulAussage (Tgt : ∀ (F Ort Wert : Type), Graph F Ort Wert → Type)
    (tgtConsistent : ∀ {F Ort Wert : Type} {H : Graph F Ort Wert}, Tgt F Ort Wert H → Prop)
    (image : ∀ {E Ort Wert : Type} (G : Graph E Ort Wert) {F : Type} {H : Graph F Ort Wert},
      Tgt F Ort Wert H → Prop) : Prop :=
  ∀ {E Ort Wert : Type} (G : Graph E Ort Wert) {F : Type} {H : Graph F Ort Wert}
    (t : Tgt F Ort Wert H),
    image G t → tgtConsistent t → G.Konsistent

/-- The empty target family: no executions at all. -/
def EmptyTgt (_F _Ort _Wert : Type) (_ : Graph _F _Ort _Wert) : Type := Empty

/-- Nothing is consistent in the empty target. -/
def emptyKonsistent {F Ort Wert : Type} {H : Graph F Ort Wert}
    (_ : EmptyTgt F Ort Wert H) : Prop :=
  False

/-- Every source graph trivially maps into the empty target. -/
def emptyBild {E Ort Wert : Type} (_ : Graph E Ort Wert) {F : Type}
    {H : Graph F Ort Wert} (_ : EmptyTgt F Ort Wert H) : Prop :=
  True

/-- The duty is satisfiable: the empty target (no executions at all) is vacuously faithful,
    since there is no consistent image whose source could fail to be RC11-consistent. -/
theorem rc11Faithful_empty :
    Rc11FaithfulAussage EmptyTgt emptyKonsistent emptyBild := by
  intro E Ort Wert G F H t _ ht
  exact ht.elim

end Gabbro.Core.Speicher
