/-
  File:      core/Core/Speicher/Litmus/Imm/Erfuellbar.lean
  Subject:   NON-VACUITY of the premise bundle of `imm_to_rc11`: a one-event execution (a single
             initial write, no communication) in which IMM consistency, the translation fields and
             RC11 consistency all hold together. The witness is minimal but not contradictory:
             the event type is inhabited and every premise is discharged by a proof, not by a
             compiler run.
 -/
module

public import Core.Speicher.Litmus.Imm.RC11

@[expose] public section

namespace Gabbro.Core.Speicher

/-- The single event: an initial write of location 0 with value 1. -/
abbrev ImmErfEv := PUnit

def immErfLab : ImmErfEv → Etikett (Fin 1) Nat := fun _ => ⟨.schreiben, 0, .na, 0, 1⟩

@[reducible] def immErfPo (_a _b : ImmErfEv) : Prop := False
@[reducible] def immErfRf (_a _b : ImmErfEv) : Prop := False
@[reducible] def immErfMo (_a _b : ImmErfEv) : Prop := False

def immErfGraph : Graph ImmErfEv (Fin 1) Nat := ⟨immErfLab, immErfPo, immErfRf, immErfMo⟩

/-- One context per event, no dependencies, no fences, no strong writes. -/
def immErfZ : immZusatz ImmErfEv where
  gleich := fun a b => a = b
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
  po_trans := by intro a b c h; exact False.elim h
  po_irrefl := by intro a h; exact h
  rf_schreibt := by intro w r h; exact False.elim h
  rf_liest := by intro w r h; exact False.elim h
  rf_ort := by intro w r h; exact False.elim h
  rf_wert := by intro w r h; exact False.elim h
  rf_eindeutig := by intro w w' r h h'; exfalso; exact h
  mo_schreibt := by intro a b h; exact False.elim h
  mo_ort := by intro a b h; exact False.elim h
  mo_trans := by intro a b c h; exact False.elim h
  mo_irrefl := by intro a h; exact h
  mo_total := by
    intro a b ha hb ho hne
    exact False.elim (hne (Subsingleton.elim _ _))
  rmw_nicht_na := by
    intro a h
    simp only [immErfGraph, immErfLab, Graph.istRmw] at h
    cases h

theorem immErf_rf_voll : ∀ r, immErfGraph.liest r → ∃ w, immErfGraph.rf w r := by
  intro r hl
  exfalso
  simpa only [immErfGraph, immErfLab, Graph.liest, Art.liest] using hl

theorem immErf_kein_zaun (a : ImmErfEv) : ¬ immErfGraph.istZaun a := by
  intro hz
  simp only [immErfGraph, immErfLab, Graph.istZaun] at hz
  cases hz

/-- Every happens-before step of this graph is impossible. -/
theorem immErf_kein_hbSchritt {a b : ImmErfEv} (h : immErfGraph.hbSchritt a b) : False := by
  rcases h with hp | hs
  · exact hp
  · obtain ⟨_, _, _, hkopf, _, _, _, _, _⟩ := hs
    rcases hkopf with ⟨_, hs, hm⟩ | ⟨hz, _, _⟩
    · exfalso
      simpa only [immErfGraph, immErfLab, Graph.modus, Modus.stark] using hm
    · exact immErf_kein_zaun a hz.1

theorem immErf_kein_ecoSchritt {a b : ImmErfEv} (h : immErfGraph.ecoSchritt a b) : False := by
  rcases h with hr | hm | hrb
  · exact hr
  · exact hm
  · obtain ⟨w, hrf, _, _⟩ := hrb
    exact hrf

/-- Every preserved-program-order step of this graph is impossible. -/
theorem immErf_kein_ppoSchritt {a b : ImmErfEv} (h : immErfGraph.immPpoSchritt immErfZ a b) :
    False := by
  rcases h with ⟨hl, hdeps | hrfi⟩
  · exfalso
    simpa only [immErfGraph, immErfLab, Graph.liest, Art.liest] using hl
  · exact hrfi.1

/-- Every `ar` step of this graph is impossible. -/
theorem immErf_kein_arSchritt {a b : ImmErfEv} (h : immErfGraph.immAr immErfZ a b) : False := by
  rcases h with hfe | hbob | hppo | hdet | hpsc | hst
  · exact hfe.1
  · rcases hbob with h | h | h | h | h
    · exact h.1
    · exact h.1
    · exact immErf_kein_zaun b h.2
    · exact immErf_kein_zaun a h.1
    · exact h.1
  · obtain ⟨hpfad, _⟩ := hppo
    obtain ⟨_, hstep⟩ := transGen_kopf hpfad
    exact immErf_kein_ppoSchritt hstep
  · exact hdet.1
  · exact hpsc.1
  · exact hst.1

theorem immErfKonsistent : ImmKonsistent immErfGraph immErfZ where
  wf := immErfWf
  rf_vollstaendig := immErf_rf_voll
  hb_irrefl := by
    intro a h
    obtain ⟨_, hstep⟩ := transGen_kopf h
    exact immErf_kein_hbSchritt hstep
  kohaerent := by
    intro a b hh he
    obtain ⟨_, hstep⟩ := transGen_kopf hh
    exact immErf_kein_hbSchritt hstep
  atomar := by
    intro w u w' hrf hu hmo hmo'
    exact hrf
  liest_vorher := by
    intro w u hrf hu
    exact hrf
  ar := by
    intro a h
    obtain ⟨_, hstep⟩ := transGen_kopf h
    exact immErf_kein_arSchritt hstep

/-- The translation holds: the internal context is equality and every other field is vacuous. -/
theorem immErfUebersetzung : Graph.ImmZuRC11 immErfGraph immErfZ where
  gleich_refl := by intro a; rfl
  gleich_symm := by intro a b h; exact h.symm
  gleich_trans := by intro a b c h h'; exact h.trans h'
  gleich_po := by intro a b h; exact Or.inl h
  rf_intern_po := by intro a b hrf hg; exact False.elim hrf
  akq := by
    intro a hl hs
    exfalso
    simpa only [immErfGraph, immErfLab, Graph.liest, Art.liest] using hl
  frg := by
    intro a hs hst
    exfalso
    simpa only [immErfGraph, immErfLab, Graph.modus, Modus.stark] using hst
  ctrl := by intro a b hp hl hs hst; exact hp
  scZaun := by intro a hz; exact False.elim (immErf_kein_zaun a hz.1)
  psc_in_ar := by
    intro a b h
    rcases h with ⟨_, _, _, hl, hr⟩ | ⟨hza, _, _⟩
    · rcases hl with ⟨hsc, _⟩ | ⟨hz, _⟩
      · simp only [immErfGraph, immErfLab, Graph.sc, Graph.modus] at hsc
        cases hsc
      · exact False.elim (immErf_kein_zaun a hz.1)
    · exact False.elim (immErf_kein_zaun a hza.1)

/-- **The premise bundle is jointly satisfiable.** -/
def ImmErfuellbarAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (I : immZusatz E),
    Nonempty E ∧ ImmKonsistent G I ∧ Graph.ImmZuRC11 G I ∧ G.Konsistent

theorem imm_erfuellbar : ImmErfuellbarAussage := by
  refine ⟨ImmErfEv, Fin 1, Nat, immErfGraph, immErfZ, ⟨PUnit.unit⟩, immErfKonsistent,
    immErfUebersetzung, ?_⟩
  exact Graph.imm_to_rc11 ImmErfEv (Fin 1) Nat immErfGraph immErfZ
    immErfKonsistent immErfUebersetzung

end Gabbro.Core.Speicher
