/-
  File:      core/Core/Speicher/Litmus/Imm/Erfuellbar.lean
  Subject:   NON-VACUITY of the premise bundle of `imm_to_rc11`: a two-event execution (an initial
             write and a read of it in the same context) in which IMM consistency, the translation
             fields and RC11 consistency all hold together. No witness runs a compiler on a source
             text; the graph and its proofs are finite and closed.
 -/
module

public import Core.Speicher.Litmus.Imm.RC11

@[expose] public section

namespace Gabbro.Core.Speicher

/-- The two events: the initial write and a read of it. -/
abbrev ImmErfEv := Fin 2

/-- Location 0 holds the initial value 1; the read sees that value. -/
def immErfLab : ImmErfEv → Etikett (Fin 1) Nat
  | 0 => ⟨.schreiben, 0, .na, 0, 1⟩
  | _ => ⟨.lesen, 0, .na, 1, 0⟩

@[reducible] def immErfPo (a b : ImmErfEv) : Prop := a = 0 ∧ b = 1

@[reducible] def immErfRf (a b : ImmErfEv) : Prop := a = 0 ∧ b = 1

@[reducible] def immErfMo (_a _b : ImmErfEv) : Prop := False

def immErfGraph : Graph ImmErfEv (Fin 1) Nat := ⟨immErfLab, immErfPo, immErfRf, immErfMo⟩

/-- One context, no dependencies, no fences, no strong writes. -/
def immErfZ : immZusatz ImmErfEv where
  gleich := fun _ _ => True
  addr := fun _ _ => False
  data := fun _ _ => False
  ctrl := fun _ _ => False
  casdep := fun _ _ => False
  exklusiv := fun _ => False
  freigabe := fun _ => False
  akquire := fun _ => False
  scFence := fun _ => False
  stark := fun _ => False

theorem immErfWf : immErfGraph.Wohlgeformt := by
  constructor <;> decide

theorem immErfKonsistent : ImmKonsistent immErfGraph immErfZ where
  wf := immErfWf
  rf_vollstaendig := by decide
  hb_irrefl := by decide
  kohaerent := by decide
  atomar := by decide
  liest_vorher := by decide
  ar := by decide

/-- The translation holds: internal reads-from follows program order and every other field is
    vacuous on this graph. -/
theorem immErfUebersetzung : Graph.ImmZuRC11 immErfGraph immErfZ where
  gleich_refl := by decide
  gleich_symm := by decide
  gleich_trans := by decide
  gleich_po := by decide
  rf_intern_po := by decide
  akq := by decide
  frg := by decide
  ctrl := by decide
  scZaun := by decide
  psc_in_ar := by decide

/-- **The premise bundle is jointly satisfiable.** -/
def ImmErfuellbarAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (I : immZusatz E),
    Nonempty E ∧ G.ImmKonsistent I ∧ Graph.ImmZuRC11 G I ∧ G.Konsistent

theorem imm_erfuellbar : ImmErfuellbarAussage := by
  refine ⟨ImmErfEv, Fin 1, Nat, immErfGraph, immErfZ, ⟨0⟩, immErfKonsistent,
    immErfUebersetzung, ?_⟩
  exact Graph.imm_to_rc11 ImmErfEv (Fin 1) Nat immErfGraph immErfZ
    immErfKonsistent immErfUebersetzung

end Gabbro.Core.Speicher
