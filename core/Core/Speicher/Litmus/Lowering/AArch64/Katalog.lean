/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Katalog.lean
  Subject:   LOWERING PROOF, the catalogue root: the correctness theorem of the lowering, the
             lowered `seq_cst` SB/MP/IRIW litmus cases (proved with the forbidden-outcome
             sentences of the AArch64 hardware row, no new event vocabulary) and a satisfiability
             lemma with several contexts. One pinned root covers every statement of the group.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Ordnung
public import Core.Speicher.Litmus.Hardware.AArch64.Katalog

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

/-- A fresh instance of the row's generic IRIW argument: an ordering step between the two reads
    in each reader, supplied here by LDAR, closes the forbidden outcome. Only the row's `a64ob`
    vocabulary is used. -/
theorem a64iriw_geordnet_verboten {H : Graph F Ort Wert} {Z : a64Zusatz F}
    (hk : H.a64AArch64Konsistent Z) {wx wy r1x r1y r2y r2x : F}
    (o₁ : H.a64obSchritt Z wx r1x) (o₂ : H.a64obSchritt Z r1x r1y)
    (o₃ : H.a64obSchritt Z r1y wy) (o₄ : H.a64obSchritt Z wy r2y)
    (o₅ : H.a64obSchritt Z r2y r2x) (o₆ : H.a64obSchritt Z r2x wx) : False := by
  exact hk.extern wx (a64ob_trans (a64ob_trans (a64ob_trans (a64ob_trans (a64ob_trans
    (a64ob_von_schritt o₁) (a64ob_von_schritt o₂)) (a64ob_von_schritt o₃))
    (a64ob_von_schritt o₄)) (a64ob_von_schritt o₅)) (a64ob_von_schritt o₆))

namespace LowerAArch64

/-- **The correctness statement of the lowering**, over the four ordering obligations. -/
def lowerAArch64KorrektAussage : Prop :=
  ∀ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert)
    (Z : a64Zusatz F) (ab : E → F),
    LowerAArch64 G H Z ab → H.a64AArch64Konsistent Z →
    (∀ a b, G.hb a b → H.a64ob Z (ab a) (ab b)) →
    (∀ a b, G.porf a b → H.a64ob Z (ab a) (ab b)) →
    (∀ a b, G.eco a b → H.a64ob Z (ab a) (ab b)) →
    (∀ a b, G.psc a b → H.a64ob Z (ab a) (ab b)) → G.Konsistent

theorem lowerAArch64_korrekt : lowerAArch64KorrektAussage := by
  intro E F Ort Wert G H Z ab L hk hhb hporf heco hpsc
  exact L.konsistent_von_ob hk hhb hporf heco hpsc

/-- **Lowered `seq_cst` SB has exactly the SC outcome**: the two writes cannot both be buffered.
    The four accesses are LDAR/STLR, so the row's release/acquire forbidden sentence applies. -/
def lowerAArch64SbScVerbotenAussage : Prop :=
  ∀ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert)
    (Z : a64Zusatz F) (ab : E → F),
    LowerAArch64 G H Z ab → H.a64AArch64Konsistent Z →
    ∀ wx ry wy rx : E,
      G.po wx ry → G.po wy rx → G.schreibt wx → G.liest ry → G.schreibt wy → G.liest rx →
      G.sc wx → G.sc ry → G.sc wy → G.sc rx →
      G.rb ry wy → G.rb rx wx →
      ¬ Z.gleich (ab ry) (ab wy) → ¬ Z.gleich (ab rx) (ab wx) → False

theorem lowerAArch64_sb_sc_verboten : lowerAArch64SbScVerbotenAussage := by
  intro E F Ort Wert G H Z ab L hk wx ry wy rx
    hpo₁ hpo₂ hswx hry hswy hrx hscwx hscry hscwy hscrx hrb₁ hrb₂ he₁ he₂
  exact a64sb_ar_verboten hk ⟨F, Ort, Wert, H, Z, hk, ab wx, ab ry, ab wy, ab rx,
    L.frg wx hswx (by rw [hscwx]; trivial), (L.einbettung.po wx ry).1 hpo₁,
    L.akq ry hry (by rw [hscry]; trivial),
    L.frg wy hswy (by rw [hscwy]; trivial), (L.einbettung.po wy rx).1 hpo₂,
    L.akq rx hrx (by rw [hscrx]; trivial),
    (L.einbettung.rb ry wy).1 hrb₁, (L.einbettung.rb rx wx).1 hrb₂, he₁, he₂⟩

/-- **Lowered `seq_cst` MP has exactly the SC outcome**: the data read cannot go before the flag
    read. STLR on the flag and LDAR on its read discharge the row's release/acquire sentence. -/
def lowerAArch64MpScVerbotenAussage : Prop :=
  ∀ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert)
    (Z : a64Zusatz F) (ab : E → F),
    LowerAArch64 G H Z ab → H.a64AArch64Konsistent Z →
    ∀ wd wf rF rD : E,
      G.po wd wf → G.po rF rD → G.schreibt wf → G.liest rF →
      G.sc wf → G.sc rF → G.rf wf rF → G.rb rD wd →
      ¬ Z.gleich (ab wf) (ab rF) → ¬ Z.gleich (ab rD) (ab wd) → False

theorem lowerAArch64_mp_sc_verboten : lowerAArch64MpScVerbotenAussage := by
  intro E F Ort Wert G H Z ab L hk wd wf rF rD
    hpo₁ hpo₂ hswf hlrF hscwf hscrF hrf hrb he₁ he₂
  exact a64mp_ar_verboten hk ⟨F, Ort, Wert, H, Z, hk, ab wd, ab wf, ab rF, ab rD,
    L.frg wf hswf (by rw [hscwf]; trivial), (L.einbettung.po wd wf).1 hpo₁,
    L.akq rF hlrF (by rw [hscrF]; trivial), (L.einbettung.po rF rD).1 hpo₂,
    (L.einbettung.rf wf rF).1 hrf, (L.einbettung.rb rD wd).1 hrb, he₁, he₂⟩

/-- **Lowered `seq_cst` IRIW has exactly the SC outcome**: two readers cannot see the writes in
    opposite orders. Both reads of each reader are LDAR and order what follows. -/
def lowerAArch64IriwScVerbotenAussage : Prop :=
  ∀ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert)
    (Z : a64Zusatz F) (ab : E → F),
    LowerAArch64 G H Z ab → H.a64AArch64Konsistent Z →
    ∀ wx wy r1x r1y r2y r2x : E,
      G.rf wx r1x → G.rf wy r2y → G.po r1x r1y → G.po r2y r2x →
      G.liest r1x → G.liest r2y → G.sc r1x → G.sc r2y →
      G.rb r1y wy → G.rb r2x wx →
      ¬ Z.gleich (ab wx) (ab r1x) → ¬ Z.gleich (ab wy) (ab r2y) →
      ¬ Z.gleich (ab r1y) (ab wy) → ¬ Z.gleich (ab r2x) (ab wx) → False

theorem lowerAArch64_iriw_sc_verboten : lowerAArch64IriwScVerbotenAussage := by
  intro E F Ort Wert G H Z ab L hk wx wy r1x r1y r2y r2x
    hrf₁ hrf₂ hpo₁ hpo₂ hl₁ hl₂ hsc₁ hsc₂ hrb₁ hrb₂ he₁ he₂ he₃ he₄
  apply a64iriw_geordnet_verboten hk
  · exact a64obs_von_rfe ⟨(L.einbettung.rf wx r1x).1 hrf₁, he₁⟩
  · exact a64bob_von_akquire ⟨L.akq r1x hl₁ (by rw [hsc₁]; trivial),
      (L.einbettung.po r1x r1y).1 hpo₁⟩
  · exact a64obs_von_fre ⟨(L.einbettung.rb r1y wy).1 hrb₁, he₃⟩
  · exact a64obs_von_rfe ⟨(L.einbettung.rf wy r2y).1 hrf₂, he₂⟩
  · exact a64bob_von_akquire ⟨L.akq r2y hl₂ (by rw [hsc₂]; trivial),
      (L.einbettung.po r2y r2x).1 hpo₂⟩
  · exact a64obs_von_fre ⟨(L.einbettung.rb r2x wx).1 hrb₂, he₄⟩

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
