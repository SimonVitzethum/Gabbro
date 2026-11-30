/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Ordnung.lean
  Subject:   THE ORDERING OBLIGATIONS of the RC11 -> RVWMO lowering, proved from the mapping's
             encodings instead of assumed. Release sequences (including relaxed members and RMW
             heads), acquire/release annotations, the RCsc rule and the no-thin-air control branch
             discharge the obligations of `Korrekt.lean` on the ordered (seq_cst, fence-free)
             fragment. The fragments that the mapping does not force are named in the report.
-/
module

public import Core.Katalog.Rows.RiscV.Lowering.Korrekt
public import Core.Katalog.Rows.RiscV.Beweise

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

namespace LowerRiscV

/-- A modification-order edge is an ordered-before step. -/
theorem obVonMo {a b : F} (h : H.mo a b) : rvwmoOb H W a b :=
  Relation.TransGen.single (Or.inl h)

/-- An external reads-from edge is an ordered-before step. -/
theorem obVonRfe {a b : F} (h : rfe H W a b) : rvwmoOb H W a b :=
  Relation.TransGen.single (Or.inr (Or.inl h))

/-- A from-read edge is an ordered-before step. -/
theorem obVonRb {a b : F} (h : H.rb a b) : rvwmoOb H W a b :=
  Relation.TransGen.single (Or.inr (Or.inr (Or.inl h)))

/-- A preserved-program-order edge is an ordered-before step. -/
theorem obVonPpo {a b : F} (h : ppo H W a b) : rvwmoOb H W a b :=
  Relation.TransGen.single (Or.inr (Or.inr (Or.inr h)))

/-- Every extended-coherence step of an embedded source is a step of the target's internal
    coherence relation: `rf`, `mo` and `rb` are preserved by the embedding, and all three occur
    in `kohaerenzSchritt`. -/
theorem ecoInKoh (L : LowerRiscV G H W ab) {a b : E} (h : G.eco a b) :
    Relation.TransGen (kohaerenzSchritt H W) (ab a) (ab b) := by
  induction h with
  | single hst =>
      rcases hst with hrf | hmo | hrb
      · exact Relation.TransGen.single (Or.inr (Or.inl ((L.einbettung.rf _ _).1 hrf)))
      · exact Relation.TransGen.single (Or.inl ((L.einbettung.mo _ _).1 hmo))
      · exact Relation.TransGen.single (Or.inr (Or.inr (Or.inl (L.einbettung.rb hrb))))
  | tail y hy ih =>
      exact Relation.TransGen.tail ih (by
        rcases hy with hrf | hmo | hrb
        · exact Or.inr (Or.inl ((L.einbettung.rf _ _).1 hrf))
        · exact Or.inl ((L.einbettung.mo _ _).1 hmo)
        · exact Or.inr (Or.inr (Or.inl (L.einbettung.rb hrb))))

/-- Every extended-coherence step of an `seq_cst`, fence-free source whose reads-from edges are
    external or program-order-forward is ordered-before: `mo` and `rb` are steps of the model
    relation, and an `rf` step is external or ordered by rule 7. -/
theorem ecoInOb (L : LowerRiscV G H W ab) (hsc : ∀ e, G.sc e)
    (hrf : ∀ x r, G.rf x r → W.hart (ab x) ≠ W.hart (ab r) ∨ G.po x r)
    {a b : E} (h : G.eco a b) : rvwmoOb H W (ab a) (ab b) := by
  have schritt : ∀ {x y : E}, G.ecoSchritt x y → modellSchritt H W (ab x) (ab y) := by
    intro x y hst
    rcases hst with hrfxy | hmo | hrb
    · rcases hrf x y hrfxy with hne | hpo
      · exact Or.inr (Or.inl ⟨(L.einbettung.rf x y).1 hrfxy, hne⟩)
      · exact Or.inr (Or.inr (Or.inr (ppoVonRcsc (rcscBild L x (hsc x))
          ((L.einbettung.po x y).1 hpo) (rcscBild L y (hsc y)))))
    · exact Or.inl ((L.einbettung.mo x y).1 hmo)
    · exact Or.inr (Or.inr (Or.inl (L.einbettung.rb hrb)))
  exact transGen_mono schritt h

/-- A control dependency into a store is preserved program order (RVWMO rule 11). -/
theorem ppoVonCtrl {a b : F} (ha : mem H W a) (hd : W.ctrlDep a b)
    (hb : schreibe H W b) : ppo H W a b := by
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨ha, hd, hb⟩))))))))))

/-- A source release sequence reaches an equal image or an ordered-before image. A `po` member
    is ordered by rule 1 (both endpoints write at one location), an `rmw` member by modification
    order (the update reads its source). -/
theorem rsObOderGleich (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {w x : E} (h : G.Rs w x) : ab w = ab x ∨ rvwmoOb H W (ab w) (ab x) := by
  induction h with
  | selbst hs hat => exact Or.inl rfl
  | po hsw hpo hsx ho hat =>
      right
      have hmem : mem H W (ab w) := Or.inr ((L.schreibt w).2 hsw)
      have hpol : poLoc H W (ab w) (ab x) := by
        exact ⟨(L.einbettung.po w x).1 hpo, by rw [L.ort w, L.ort x, ← ho]⟩
      have hschr : schreibe H W (ab x) := (L.schreibt x).2 hsx
      have hp1 : ppo1 H W (ab w) (ab x) := ⟨hmem, hpol, hschr⟩
      exact obVonPpo (by
        simp only [ppo]
        exact Or.inl hp1)
  | rmw hrs hrf hu ih =>
      have hmo : G.mo x u := L.liest_vorher hk hrf hu
      rcases ih with heq | hob
      · right
        rw [heq]
        exact obVonMo ((L.einbettung.mo x u).1 hmo)
      · right
        exact rvwmoOb_trans hob (obVonMo ((L.einbettung.mo x u).1 hmo))

/-- A direct synchronisation of a fence-free source is ordered-before: its release sequence is
    ordered (lemma above), and its reads-from edge is external or a program-order edge of an
    `seq_cst` source. -/
theorem swInOb (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    (hsc : ∀ e, G.sc e) (hf : G.OhneZaun)
    (hrf : ∀ x r, G.rf x r → W.hart (ab x) ≠ W.hart (ab r) ∨ G.po x r)
    {a b : E} (h : G.sw a b) : rvwmoOb H W (ab a) (ab b) := by
  obtain ⟨_, _, _, _, x, hrs, hrfxb⟩ := sw_klassisch (hf a) (hf b) h
  have hxob := L.rsObOderGleich hk hrs
  have hxb : rvwmoOb H W (ab x) (ab b) := by
    rcases hrf x b hrfxb with hne | hpo
    · exact obVonRfe ⟨(L.einbettung.rf x b).1 hrfxb, hne⟩
    · exact L.poInOb hsc hpo
  rcases hxob with heq | hob
  · simpa only [heq] using hxb
  · exact rvwmoOb_trans hob hxb

/-- Every program-order edge of an `seq_cst` source is ordered-before by rule 7. -/
theorem poInOb (L : LowerRiscV G H W ab) (hsc : ∀ e, G.sc e)
    {a b : E} (hpo : G.po a b) : rvwmoOb H W (ab a) (ab b) := by
  exact obVonPpo (ppoVonRcsc (rcscBild L a (hsc a))
    ((L.einbettung.po a b).1 hpo) (rcscBild L b (hsc b)))

/-- Happens-before of an `seq_cst`, fence-free source is ordered-before: every step is program
    order or a direct synchronisation, both discharged above. -/
theorem hbInOb (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    (hsc : ∀ e, G.sc e) (hf : G.OhneZaun)
    (hrf : ∀ x r, G.rf x r → W.hart (ab x) ≠ W.hart (ab r) ∨ G.po x r)
    {a b : E} (h : G.hb a b) : rvwmoOb H W (ab a) (ab b) := by
  induction h with
  | single hst =>
      rcases hst with hpo | hsw
      · exact L.poInOb hsc hpo
      · exact L.swInOb hk hsc hf hrf hsw
  | tail _ hst ih =>
      exact rvwmoOb_trans ih (by
        rcases hst with hpo | hsw
        · exact L.poInOb hsc hpo
        · exact L.swInOb hk hsc hf hrf hsw)

/-- No thin air of an `seq_cst`, fence-free source: every `po u rf` step is ordered-before. An
    internal reads-from edge is program order by the hypothesis, and thus ordered by rule 7. -/
theorem porfInOb (L : LowerRiscV G H W ab) (hsc : ∀ e, G.sc e)
    (hrf : ∀ x r, G.rf x r → W.hart (ab x) ≠ W.hart (ab r) ∨ G.po x r)
    {a b : E} (h : G.porf a b) : rvwmoOb H W (ab a) (ab b) := by
  rcases h with hpo | hrfxb
  · exact L.poInOb hsc hpo
  · rcases hrf a b hrfxb with hne | hpo
    · exact obVonRfe ⟨(L.einbettung.rf a b).1 hrfxb, hne⟩
    · exact L.poInOb hsc hpo

/-- The SC base of an `seq_cst`, fence-free source is ordered-before. -/
theorem scbInOb (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    (hsc : ∀ e, G.sc e) (hf : G.OhneZaun)
    (hrf : ∀ x r, G.rf x r → W.hart (ab x) ≠ W.hart (ab r) ∨ G.po x r)
    {a b : E} (h : G.scb a b) : rvwmoOb H W (ab a) (ab b) := by
  rcases h with hpo | ⟨c, d, hac, _, hcd, hdb, _⟩ | ⟨hhb, _⟩ | hmo | hrb
  · exact L.poInOb hsc hpo
  · exact rvwmoOb_trans (L.poInOb hsc hac)
      (rvwmoOb_trans (L.hbInOb hk hsc hf hrf hcd) (L.poInOb hsc hdb))
  · exact L.hbInOb hk hsc hf hrf hhb
  · exact obVonMo ((L.einbettung.mo a b).1 hmo)
  · exact obVonRb (L.einbettung.rb hrb)

/-- The partial SC relation of an `seq_cst`, fence-free source is ordered-before. -/
theorem pscInOb (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    (hsc : ∀ e, G.sc e) (hf : G.OhneZaun)
    (hrf : ∀ x r, G.rf x r → W.hart (ab x) ≠ W.hart (ab r) ∨ G.po x r)
    {a b : E} (h : G.psc a b) : rvwmoOb H W (ab a) (ab b) := by
  rcases h with ⟨c, d, hcd, haEnd, hbEnd⟩ | ⟨hza, _, _⟩
  · have haeq : a = c := by
      rcases haEnd with ⟨_, rfl⟩ | ⟨hz, _⟩
      · rfl
      · exact False.elim (hf a hz.1)
    have hbeq : b = d := by
      rcases hbEnd with ⟨_, rfl⟩ | ⟨hz, _⟩
      · rfl
      · exact False.elim (hf b hz.1)
    subst a
    subst b
    exact L.scbInOb hk hsc hf hrf hcd
  · exact False.elim (hf a hza.1)

/-- **Unconditional correctness of the ordered lowering.** An RVWMO-consistent target of an
    `seq_cst`, fence-free source whose reads-from edges are external or program-order-forward
    gives an RC11-consistent source. The four ordering obligations are proved above from the
    mapping's encodings; no ordering hypothesis remains. -/
theorem konsistentVonOb (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    (hsc : ∀ e, G.sc e) (hf : G.OhneZaun)
    (hrf : ∀ x r, G.rf x r → W.hart (ab x) ≠ W.hart (ab r) ∨ G.po x r) :
    G.Konsistent where
  wf := L.wf hk
  hb_irrefl := by
    intro a ha
    exact rvwmoOb_azyklisch hk (ab a) (L.hbInOb hk hsc hf hrf ha)
  kohaerent := by
    intro a b hh he
    exact hk.2.2.1 (ab a) (rvwmoOb_trans (L.hbInOb hk hsc hf hrf hh)
      (L.ecoInOb hsc hrf he))
  atomar := by
    intro w u w' hrfu hu hmo1 hmo2
    exact L.atomar hk hrfu hu hmo1 hmo2
  psc := by
    intro a ha
    exact rvwmoOb_azyklisch hk (ab a) (transGen_abbild ab
      (fun x y hxy => L.pscInOb hk hsc hf hrf hxy) ha)
  ohneLB := by
    intro a ha
    exact rvwmoOb_azyklisch hk (ab a) (transGen_abbild ab
      (fun x y hxy => L.porfInOb hsc hrf hxy) ha)
  liest_vorher := by
    intro w u hrfu hu
    exact L.liest_vorher hk hrfu hu

end LowerRiscV

/-- **The lowering correctness statement with proved obligations.** An RVWMO-consistent target of
    an `seq_cst`, fence-free source whose reads-from edges are external or program-order-forward
    gives an RC11-consistent source. The four ordering obligations are discharged by the mapping's
    encodings; no ordering hypothesis remains. -/
def LowerRiscVKorrektAussage : Prop :=
  ∀ {E F Ort Wert : Type} (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscV G H W ab → RvwmoKonsistent H W →
      (∀ e, G.sc e) → G.OhneZaun →
      (∀ x r, G.rf x r → W.hart (ab x) ≠ W.hart (ab r) ∨ G.po x r) →
      G.Konsistent

/-- The correctness statement is proved by the four obligation lemmas above. -/
theorem lowerRiscVKorrekt : LowerRiscVKorrektAussage := by
  intro E F Ort Wert G H W ab L hk hsc hf hrf
  exact L.konsistentVonOb hk hsc hf hrf

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
