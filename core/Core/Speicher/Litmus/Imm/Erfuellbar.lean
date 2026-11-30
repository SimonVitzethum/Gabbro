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
inductive ImmErfEv where
  | iw
  | r
  deriving DecidableEq, Repr

open ImmErfEv

/-- Location 0 holds the initial value 1; the read sees that value. -/
def immErfLab : ImmErfEv → Etikett (Fin 1) Nat
  | iw => ⟨.schreiben, 0, .na, 0, 1⟩
  | r => ⟨.lesen, 0, .na, 1, 0⟩

/-- A rank that every communication edge of this graph raises. -/
def immErfRang : ImmErfEv → Nat
  | iw => 0
  | r => 1

@[reducible] def immErfPo (a b : ImmErfEv) : Prop := a = iw ∧ b = r

@[reducible] def immErfRf (a b : ImmErfEv) : Prop := a = iw ∧ b = r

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

theorem immErfWf : immErfGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by
    intro a
    cases a <;> decide
  rf_schreibt := by
    intro w r h
    cases w <;> cases r <;> decide
  rf_liest := by
    intro w r h
    cases w <;> cases r <;> decide
  rf_ort := by
    intro w r h
    cases w <;> cases r <;> decide
  rf_wert := by
    intro w r h
    cases w <;> cases r <;> decide
  rf_eindeutig := by
    intro w w' r h h'
    cases w <;> cases w' <;> cases r <;> decide
  mo_schreibt := by
    intro a b h
    cases a <;> cases b <;> decide
  mo_ort := by
    intro a b h
    cases a <;> cases b <;> decide
  mo_trans := by
    intro a b c h h'
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by
    intro a h
    cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    have ha0 : a = 0 := by
      cases a <;> simp only [immErfGraph, immErfLab, Art.schreibt, reduceCtorEq] at ha ⊢ <;>
        assumption
    have hb0 : b = 0 := by
      cases b <;> simp only [immErfGraph, immErfLab, Art.schreibt, reduceCtorEq] at hb ⊢ <;>
        assumption
    exact False.elim (hne (ha0.trans hb0.symm))
  rmw_nicht_na := by
    intro a h
    cases a <;> decide

theorem immErf_rf_voll : ∀ r, immErfGraph.liest r → ∃ w, immErfGraph.rf w r := by
  intro r hl
  cases r
  · simp only [immErfGraph, immErfLab, Art.liest, reduceCtorEq, false_or] at hl
  · exact ⟨iw, rfl⟩

/-- A synchronisation needs a strong write or a fence; this graph has neither. -/
theorem immErf_kein_sw {a b : ImmErfEv} (h : immErfGraph.sw a b) : False := by
  obtain ⟨w, x, r, hkopf, _, _, _, _, _⟩ := h
  rcases hkopf with ⟨_, _, hm⟩ | ⟨hz, _, _⟩
  · cases w <;> simp only [immErfGraph, immErfLab, Modus.stark] at hm
  · cases w <;> simp only [immErfGraph, immErfLab, Graph.istZaun, reduceCtorEq] at hz

/-- Every happens-before step raises the event number. -/
theorem immErf_hbSchritt_rang {a b : ImmErfEv} (h : immErfGraph.hbSchritt a b) : immErfRang a < immErfRang b := by
  rcases h with hp | hs
  · cases a <;> cases b <;> decide
  · exact False.elim (immErf_kein_sw hs)

theorem immErf_hb_rang {a b : ImmErfEv} (h : immErfGraph.hb a b) : immErfRang a < immErfRang b := by
  induction h with
  | single h1 => exact immErf_hbSchritt_rang h1
  | tail _ h2 ih => exact Nat.lt_trans ih (immErf_hbSchritt_rang h2)

/-- Every extended-coherence step raises the event number. -/
theorem immErf_ecoSchritt_rang {a b : ImmErfEv} (h : immErfGraph.ecoSchritt a b) :
    immErfRang a < immErfRang b := by
  rcases h with hr | hm | hrb
  · cases a <;> cases b <;> decide
  · cases a <;> cases b <;> decide
  · obtain ⟨w, _, hmo, _⟩ := hrb
    cases a <;> cases w <;> cases b <;> decide

theorem immErf_eco_rang {a b : ImmErfEv} (h : immErfGraph.eco a b) : immErfRang a < immErfRang b := by
  induction h with
  | single h1 => exact immErf_ecoSchritt_rang h1
  | tail _ h2 ih => exact Nat.lt_trans ih (immErf_ecoSchritt_rang h2)

/-- No `immPpoSchritt` exists: its source reads and its target is reached by a dependency or an
    internal reads-from edge, and this graph has neither. -/
theorem immErf_kein_ppoSchritt {a b : ImmErfEv} (h : immErfGraph.immPpoSchritt immErfZ a b) : False := by
  rcases h with ⟨hl, hdeps | hrfi⟩
  · cases a <;> cases b <;> simp only [immErfGraph, immErfZ, immErfLab, immErfPo,
      Graph.immDepsSchritt, Art.liest, reduceCtorEq, false_or, true_and, false_and] at hdeps hl
  · exact hrfi.2 trivial

/-- No `ar` step exists in this graph. -/
theorem immErf_kein_arSchritt {a b : ImmErfEv} (h : immErfGraph.immAr immErfZ a b) : False := by
  rcases h with hfe | hbob | hppo | hdet | hpsc | hst
  · exact hfe.2 trivial
  · rcases hbob with h | h | h | h | h
    · exact h.2
    · exact h.1
    · cases a <;> cases b <;> simp only [immErfGraph, immErfLab, immErfPo,
        Graph.istZaun, reduceCtorEq] at h
    · cases a <;> cases b <;> simp only [immErfGraph, immErfLab, immErfPo,
        Graph.istZaun, reduceCtorEq] at h
    · exact h.1
  · obtain ⟨hpfad, _⟩ := hppo
    obtain ⟨_, hstep⟩ := transGen_kopf hpfad
    exact immErf_kein_ppoSchritt hstep
  · exact hdet.2.choose_spec.2.2 trivial
  · exact hpsc.1 trivial
  · exact hst.1 trivial

theorem immErfKonsistent : ImmKonsistent immErfGraph immErfZ where
  wf := immErfWf
  rf_vollstaendig := immErf_rf_voll
  hb_irrefl := by
    intro a h
    exact Nat.lt_irrefl (immErfRang a) (immErf_hb_rang h)
  kohaerent := by
    intro a b hh he
    have h1 := immErf_hb_rang hh
    have h2 := immErf_eco_rang he
    omega
  atomar := by
    intro w u w' hrf hu hmo hmo'
    cases w' <;> cases u <;> decide
  liest_vorher := by
    intro w u hrf hu
    cases w <;> cases u <;> decide
  ar := by
    intro a h
    obtain ⟨b, hstep⟩ := transGen_kopf h
    exact immErf_kein_arSchritt hstep

/-- The translation holds: internal reads-from follows program order and every other field is
    vacuous on this graph. -/
theorem immErfUebersetzung : Graph.ImmZuRC11 immErfGraph immErfZ where
  gleich_refl := by decide
  gleich_symm := by decide
  gleich_trans := by decide
  gleich_po := by decide
  rf_intern_po := by
    intro a b hrf hg
    cases a <;> cases b <;> decide
  akq := by decide
  frg := by decide
  ctrl := by decide
  scZaun := by decide
  psc_in_ar := by
    intro a b h
    rcases h with ⟨_, _, _, hl, hr⟩ | ⟨hza, _, _⟩
    · rcases hl with ⟨hsc, _⟩ | ⟨hz, _⟩
      · cases a <;> simp only [immErfGraph, immErfLab, Graph.sc] at hsc
      · exact False.elim (hz.1 trivial)
    · exact False.elim (hza.1 trivial)

/-- **The premise bundle is jointly satisfiable.** -/
def ImmErfuellbarAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (I : immZusatz E),
    Nonempty E ∧ ImmKonsistent G I ∧ Graph.ImmZuRC11 G I ∧ G.Konsistent

theorem imm_erfuellbar : ImmErfuellbarAussage := by
  refine ⟨ImmErfEv, Fin 1, Nat, immErfGraph, immErfZ, ⟨iw⟩, immErfKonsistent,
    immErfUebersetzung, ?_⟩
  exact Graph.imm_to_rc11 ImmErfEv (Fin 1) Nat immErfGraph immErfZ
    immErfKonsistent immErfUebersetzung

end Gabbro.Core.Speicher
