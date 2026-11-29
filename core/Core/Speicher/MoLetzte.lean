/-
  File:      core/Core/Speicher/MoLetzte.lean
  Subject:   THE LAST WRITE IN MODIFICATION ORDER exists (`mo_letzte_existiert`): in a finite
             consistent graph, a location with a write has a write that every other write of it
             precedes in `mo`. A read that takes it, or a write appended after it, is the sink step
             of `Anhaengen.lean` that every machine of M4 takes for its memory accesses.
-/
module

public import Core.Speicher.Senke
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E Ort Wert : Type}

/-- **A write last in `mo`** at location `x`. -/
def MoLetzte (G : Graph E Ort Wert) (x : Ort) (w : E) : Prop :=
  G.schreibt w ∧ G.ort w = x ∧ ∀ v, G.schreibt v → G.ort v = x → v = w ∨ G.mo v w

/-- **In a finite well-formed graph a location with a write has a write last in `mo`.** -/
theorem mo_letzte_existiert [Finite E] {G : Graph E Ort Wert} (hw : G.Wohlgeformt) {x : Ort}
    (h : ∃ w, G.schreibt w ∧ G.ort w = x) : ∃ w, G.MoLetzte x w := by
  let r : E → E → Prop := fun a b => G.mo b a
  have : IsTrans E r := ⟨fun a b c h1 h2 => hw.mo_trans _ _ _ h2 h1⟩
  have : Std.Irrefl r := ⟨fun a h => hw.mo_irrefl a h⟩
  obtain ⟨w0, hw0⟩ := h
  obtain ⟨w, hwS, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min
    {v | G.schreibt v ∧ G.ort v = x} ⟨w0, hw0⟩
  refine ⟨w, hwS.1, hwS.2, fun v hv hvx => ?_⟩
  by_cases e : v = w
  · exact Or.inl e
  · rcases hw.mo_total v w hv hwS.1 (hvx.trans hwS.2.symm) e with h1 | h1
    · exact Or.inr h1
    · exact absurd h1 (hmin v ⟨hv, hvx⟩)

/-- The write last in `mo` is unique. -/
theorem MoLetzte.eindeutig {G : Graph E Ort Wert} (hw : G.Wohlgeformt) {x : Ort} {w w' : E}
    (h : G.MoLetzte x w) (h' : G.MoLetzte x w') : w = w' := by
  rcases h'.2.2 w h.1 h.2.1 with e | e
  · exact e
  · rcases h.2.2 w' h'.1 h'.2.1 with e' | e'
    · exact e'.symm
    · exact absurd (hw.mo_trans _ _ _ e e') (hw.mo_irrefl w)

open Classical in
/-- The value of the last write in modification order, or the declared
    initial value before any write. Well-formed finite graphs make the
    selection unambiguous. -/
noncomputable def wertInMo (G : Graph E Ort Wert) (initial : Ort → Wert) (x : Ort) : Wert :=
  if present : ∃ w, G.MoLetzte x w then (G.lab present.choose).geschrieben else initial x

theorem wertInMo_vonLetztem {G : Graph E Ort Wert} (wf : G.Wohlgeformt) (initial : Ort → Wert)
    {x : Ort} {w : E} (latest : G.MoLetzte x w) :
    G.wertInMo initial x = (G.lab w).geschrieben := by
  classical
  let present : ∃ i, G.MoLetzte x i := ⟨w, latest⟩
  rw [wertInMo, dif_pos present]
  exact congrArg (fun i => (G.lab i).geschrieben) (MoLetzte.eindeutig wf present.choose_spec latest)

theorem wertInMo_ohneSchreiben {G : Graph E Ort Wert} (initial : Ort → Wert) (x : Ort)
    (empty : ∀ w, G.schreibt w → G.ort w ≠ x) :
    G.wertInMo initial x = initial x := by
  classical
  have absent : ¬ ∃ w, G.MoLetzte x w := fun ⟨w, latest⟩ => empty w latest.1 latest.2.1
  rw [wertInMo, dif_neg absent]

/-- When every other write at a read's cell happens before that read, its
    reads-from source is maximal among the writes other than the read itself.
    Excluding the read matters for a single-event read-modify-write. -/
theorem Konsistent.rf_letzte_von_hb {G : Graph E Ort Wert} (consistent : G.Konsistent) {source read : E}
    (rf : G.rf source read)
    (before : ∀ w, w ≠ read → G.schreibt w → G.ort w = G.ort read → G.hb w read) :
    ∀ w, w ≠ read → G.schreibt w → G.ort w = G.ort read → w = source ∨ G.mo w source := by
  intro w earlier writes sameCell
  by_cases same : w = source
  · exact Or.inl same
  have wf := consistent.wf
  have sourceCell := wf.rf_ort source read rf
  rcases wf.mo_total w source writes (wf.rf_schreibt source read rf)
    (sameCell.trans sourceCell.symm) same with ordered | reversed
  · exact Or.inr ordered
  · exact (consistent.kohaerent w read (before w earlier writes sameCell)
      (G.eco_von_rb ⟨source, rf, reversed, Ne.symm earlier⟩)).elim

/-- A read cannot choose an older source than a write that happens before
    it. Only the latest candidate needs that happens-before edge. -/
theorem Konsistent.rf_von_letztem_vorgaenger {G : Graph E Ort Wert} (consistent : G.Konsistent)
    {source read latest : E} (rf : G.rf source read) (order : source = latest ∨ G.mo source latest)
    (before : G.hb latest read) : source = latest := by
  rcases order with equal | older
  · exact equal
  have distinct : read ≠ latest := by
    intro same
    cases same
    exact consistent.hb_irrefl _ before
  exact (consistent.kohaerent latest read before (G.eco_von_rb ⟨source, rf, older, distinct⟩)).elim

/-- Writes ordered by happens-before at the same cell appear in that order
    in the modification order. -/
theorem Konsistent.mo_von_hb {G : Graph E Ort Wert} (consistent : G.Konsistent) {a b : E}
    (ordered : G.hb a b) (writesA : G.schreibt a) (writesB : G.schreibt b)
    (sameCell : G.ort a = G.ort b) : G.mo a b := by
  have distinct : a ≠ b := fun same => consistent.hb_irrefl b (same ▸ ordered)
  rcases consistent.wf.mo_total a b writesA writesB sameCell distinct with forward | reverse
  · exact forward
  · exact (consistent.kohaerent a b ordered (G.eco_von_mo reverse)).elim

end Graph

end Gabbro.Core.Speicher
