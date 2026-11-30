/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Korrekt.lean
  Subject:   Correctness of the RC11-to-x86-TSO lowering. Every field of source consistency is
             proved from the well-formedness of the mapping and x86-TSO consistency alone: the
             happens-before, `po ∪ rf` and partial-SC obligations are discharged in `Pfad.lean`,
             `Azyklisch.lean` and `Psc.lean`. There are no conditional statements and no hidden
             hypotheses.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Psc

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

variable {F E Ort Wert : Type}
variable {H : Graph F Ort Wert} {G : Graph E Ort Wert} {g : F → E}

/-- **Atomicity lifts.** An update of the source is an update of the target (a LOCK'd op), and
    both the "no write in between" and the "source before the update" conditions are the same
    modification-order facts in the two graphs. -/
def XLowerAtomarAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g → G.XtsoKonsistent →
      (∀ w u w', H.rf w u → H.istRmw u → H.mo w w' → ¬ H.mo w' u) ∧
        (∀ w u, H.rf w u → H.istRmw u → H.mo w u)

theorem xlower_atomar : XLowerAtomarAussage := by
  intro F E Ort Wert H G g A hk
  constructor
  · intro w u w' hrf hu hm hm'
    have hn := Abbildung.rmw_nicht_zaun hu
    exact hk.atomar (g w) (g u) (g w') ((A.rf w u).1 hrf) ((A.istRmw hn).1 hu)
      ((A.mo w w').1 hm) ((A.mo w' u).1 hm')
  · intro w u hrf hu
    have hn := Abbildung.rmw_nicht_zaun hu
    exact (A.mo w u).2 (hk.liest_vorher (g w) (g u) ((A.rf w u).1 hrf) ((A.istRmw hn).1 hu))

/-- An extended-coherence step touches only accesses, never a fence. -/
theorem ecoSchritt_nicht_zaun (A : Abbildung H G g) (hw : H.Wohlgeformt) {a b : F}
    (h : H.ecoSchritt a b) : ¬ H.istZaun a ∧ ¬ H.istZaun b := by
  rcases h with hrf | hmo | hrb
  · exact ⟨fun hz => (Abbildung.keinZaunSchreiben A hz) (hw.rf_schreibt _ _ hrf),
      fun hz => (Abbildung.keinZaunLesen A hz) (hw.rf_liest _ _ hrf)⟩
  · have hs := hw.mo_schreibt _ _ hmo
    exact ⟨fun hz => (Abbildung.keinZaunSchreiben A hz) hs.1,
      fun hz => (Abbildung.keinZaunSchreiben A hz) hs.2⟩
  · obtain ⟨w', hrf, hmo, _⟩ := hrb
    exact ⟨fun hz => (Abbildung.keinZaunLesen A hz) (hw.rf_liest _ _ hrf),
      fun hz => (Abbildung.keinZaunSchreiben A hz) (hw.mo_schreibt _ _ hmo).2⟩

/-- One extended-coherence step keeps its location. -/
theorem ecoSchritt_ort (hw : H.Wohlgeformt) {a b : F} (h : H.ecoSchritt a b) : H.ort a = H.ort b := by
  rcases h with hrf | hmo | hrb
  · exact hw.rf_ort _ _ hrf
  · exact hw.mo_ort _ _ hmo
  · exact H.rb_ort hw hrb

/-- Extended coherence keeps its location and stays off fences. -/
theorem eco_ort (A : Abbildung H G g) (hw : H.Wohlgeformt) {a b : F} (h : H.eco a b) :
    H.ort a = H.ort b := by
  induction h with
  | single h =>
      rcases h with hrf | hmo | hrb
      · exact hw.rf_ort _ _ hrf
      · exact hw.mo_ort _ _ hmo
      · exact H.rb_ort hw hrb
  | tail h1 h2 ih => exact ih.trans (ecoSchritt_ort hw h2)

theorem eco_nicht_zaun (A : Abbildung H G g) (hw : H.Wohlgeformt) {a b : F} (h : H.eco a b) :
    ¬ H.istZaun a ∧ ¬ H.istZaun b := by
  induction h with
  | single h => exact ecoSchritt_nicht_zaun A hw h
  | tail h1 h2 ih => exact ⟨ih.1, (ecoSchritt_nicht_zaun A hw h2).2⟩

/-- **Happens-before is irreflexive under the lowering.** A source `hb` loop maps either to a
    target `ghb` loop or to plain program order, and x86-TSO forbids both. -/
def XLowerHbIrreflexivAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g → G.XtsoKonsistent → ∀ a, ¬ H.hb a a

theorem xlower_hb_irreflexiv : XLowerHbIrreflexivAussage := by
  intro F E Ort Wert H G g A hk a ha
  have hw : H.Wohlgeformt := A.wf hk.wf
  have hghb : G.ghb (g a) (g a) :=
    abbildung_hb_ghb A hk hw (Or.inr (Or.inr rfl)) ha
  exact hk.ghb (g a) (.single hghb)

/-- **Coherence under the lowering.** A source `hb ; eco` cycle maps to a target `ghb` cycle; a
    plain same-location program-order prefix is target coherence, which x86-TSO also forbids. -/
def XLowerKohaerenzAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g → G.XtsoKonsistent → ∀ a b, H.hb a b → ¬ H.eco b a

theorem xlower_kohaerenz : XLowerKohaerenzAussage := by
  intro F E Ort Wert H G g A hk a b hab heco
  have hw : H.Wohlgeformt := A.wf hk.wf
  have hn := eco_nicht_zaun A hw heco
  have ho : G.ort (g a) = G.ort (g b) := by
    rw [← A.ort (a := a) hn.2, ← A.ort (a := b) hn.1]
    exact (eco_ort A hw heco).symm
  have hghb₁ : G.ghb (g a) (g b) := abbildung_hb_ghb A hk hw (Or.inr (Or.inr ho)) hab
  have hghb₂ : G.ghb (g b) (g a) := G.xtso_eco_ghb hk (A.eco heco)
  exact hk.ghb (g a) (.single (G.ghb_trans hghb₁ hghb₂))

/-- **No thin air under the lowering.** -/
def XLowerOhneLBAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g → G.XtsoKonsistent → Azyklisch H.porf

theorem xlower_ohne_lb_aussage : XLowerOhneLBAussage := by
  intro F E Ort Wert H G g A hk
  exact xlower_ohne_lb A hk

/-- **SC under the lowering.** -/
def XLowerPscAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g → G.XtsoKonsistent → Azyklisch H.psc

theorem xlower_psc_aussage : XLowerPscAussage := by
  intro F E Ort Wert H G g A hk
  have hw : H.Wohlgeformt := A.wf hk.wf
  exact xlower_psc A hk hw

/-- **The full correctness statement.** Every field of RC11 consistency follows from the mapping
    and x86-TSO consistency; there is no further hypothesis. -/
def XLowerKorrektAussage : Prop :=
  ∀ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g → G.XtsoKonsistent → H.Konsistent

theorem xlower_korrekt : XLowerKorrektAussage := by
  intro F E Ort Wert H G g A hk
  have hw : H.Wohlgeformt := A.wf hk.wf
  have hat := xlower_atomar F E Ort Wert H G g A hk
  refine ⟨hw, ?_, ?_, hat.1, ?_, ?_, hat.2⟩
  · exact xlower_hb_irreflexiv F E Ort Wert H G g A hk
  · exact xlower_kohaerenz F E Ort Wert H G g A hk
  · exact xlower_psc_aussage F E Ort Wert H G g A hk
  · exact xlower_ohne_lb_aussage F E Ort Wert H G g A hk

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
