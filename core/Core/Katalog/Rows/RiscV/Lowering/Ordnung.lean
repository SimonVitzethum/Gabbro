/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Ordnung.lean
  Subject:   THE ORDERING OBLIGATIONS of the RC11 -> RVWMO lowering, proved from the mapping's
             encodings instead of assumed. Release sequences (including relaxed members and RMW
             heads), acquire/release annotations, the RCsc rule and the no-thin-air control branch
             discharge the obligations of `Korrekt.lean`. Hart identity is a mapping field: an
             internal reads-from edge is program order, so no reads-from edge can be misdeclared
             internal and thereby lose its external-ordering step.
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

/-- Hart identity of the mapping: a reads-from edge is external or program order. -/
theorem rfExternOderPo (L : LowerRiscV G H W ab) {x r : E} (h : G.rf x r) :
    W.hart (ab x) ≠ W.hart (ab r) ∨ G.po x r := by
  by_cases hn : W.hart (ab x) = W.hart (ab r)
  · exact Or.inr (L.rfInternPo x r h hn)
  · exact Or.inl hn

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

/-- A control dependency into a store is preserved program order (RVWMO rule 11). -/
theorem ppoVonCtrl {a b : F} (ha : mem H W a) (hd : W.ctrlDep a b)
    (hb : schreibe H W b) : ppo H W a b := by
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨ha, hd, hb⟩))))))))))

/-- Every program-order edge of an embedded source is ordered-before. The order is DERIVED from
    the compiler data in `poSicherung`: rule 5 for an acquire annotation, rule 6 for a release
    annotation, rule 7 for two RCsc annotations, rule 4 for an inserted or source fence, rule 11
    for the control dependency after a relaxed load. No order is assumed. -/
theorem poInOb (L : LowerRiscV G H W ab) {a b : E} (hpo : G.po a b)
    (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b) :
    rvwmoOb H W (ab a) (ab b) := by
  have hma : mem H W (ab a) := (L.memBild a).2 ha
  have hmb : mem H W (ab b) := (L.memBild b).2 hb
  have hpo' : H.po (ab a) (ab b) := (L.einbettung.po a b).1 hpo
  rcases L.poSicherung a b hpo ha hb with hs | hs | hs | hs | hs | hs
  · exact obVonPpo (ppoVonErwerb (L.erwerbBild a hs.1 hs.2.1) hpo' hmb)
  · exact obVonPpo (ppoVonFreigabe hma hpo' (L.freigabeBild b hs.2.1 hs.2.2))
  · exact obVonPpo (ppoVonRcsc (L.rcscBild a hs.1) hpo' (L.rcscBild b hs.2))
  · exact obVonPpo (fence_ppo_rwrw hs hma hmb)
  · exact obVonPpo (ppoVonCtrl hma hs.2.2.2 ((L.schreibt b).2 hs.2.1))
  · rcases hs with ⟨f, _, hfa, hfb, hst⟩
    have hf : W.fence (ab f) = .rwrw := by
      rcases hst with hst | hst
      · exact L.syncZaun f hst
      · exact L.scZaun f hst
    exact obVonPpo (fence_ppo_rwrw
      (⟨ab f, (L.einbettung.po a f).1 hfa, hf, (L.einbettung.po f b).1 hfb⟩) hma hmb)


/-- A source release sequence reaches an equal image or an ordered-before image. A `po` member
    is ordered by rule 1 (both endpoints write at one location), an `rmw` member by modification
    order (the update reads its source). -/
theorem rsObOderGleich (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {w x : E} (h : G.Rs w x) : ab w = ab x ∨ rvwmoOb H W (ab w) (ab x) := by
  induction h with
  | selbst hs hat => exact Or.inl rfl
  | po hsw hpo hsx ho hat =>
      rename_i x₁
      right
      have hmem : mem H W (ab w) := Or.inr ((L.schreibt w).2 hsw)
      have hpol : poLoc H W (ab w) (ab x₁) := by
        exact ⟨(L.einbettung.po w x₁).1 hpo, by rw [L.ort w, L.ort x₁, ← ho]⟩
      have hschr : schreibe H W (ab x₁) := (L.schreibt x₁).2 hsx
      have hp1 : ppo1 H W (ab w) (ab x₁) := ⟨hmem, hpol, hschr⟩
      exact obVonPpo (by
        simp only [ppo]
        exact Or.inl hp1)
  | rmw hrs hrf hu ih =>
      right
      have hmo := L.liest_vorher hk hrf hu
      rcases ih with heq | hob
      · rw [heq]
        exact obVonMo ((L.einbettung.mo _ _).1 hmo)
      · exact rvwmoOb_trans hob (obVonMo ((L.einbettung.mo _ _).1 hmo))

/-- A memory access is not a fence. -/
theorem memNichtZaun {a : E} (h : G.liest a ∨ G.schreibt a) : ¬ G.istZaun a := by
  intro hz
  unfold Graph.istZaun at hz
  cases hl : (G.lab a).art <;>
    simp only [Graph.liest, Graph.schreibt, Art.liest, Art.schreibt, hl, reduceCtorEq,
      true_or, false_or] at h hz

/-- A synchronisation whose endpoints are memory accesses has the classic shape even when the
    source contains fences elsewhere: a fence head would make the left endpoint a fence, a fence
    tail would make the right endpoint one. The `OhneZaun` premise is therefore not needed here. -/
theorem swAcc (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {a b : E} (h : G.sw a b) (ha : G.liest a ∨ G.schreibt a)
    (hb : G.liest b ∨ G.schreibt b) : rvwmoOb H W (ab a) (ab b) := by
  obtain ⟨_, _, _, _, x, hrs, hrfxb⟩ := sw_klassisch (memNichtZaun ha) (memNichtZaun hb) h
  have hxob := L.rsObOderGleich hk hrs
  have hxschr : G.schreibt x := by
    induction hrs with
    | selbst hs _ => exact hs
    | po _ _ hs _ _ => exact hs
    | rmw _ _ hu _ =>
        unfold Graph.schreibt
        unfold Graph.istRmw at hu
        rw [hu]
        trivial
  have hxb : rvwmoOb H W (ab x) (ab b) := by
    rcases L.rfExternOderPo hrfxb with hne | hpo
    · exact obVonRfe ⟨(L.einbettung.rf x b).1 hrfxb, hne⟩
    · exact L.poInOb hpo (Or.inr hxschr) (Or.inl ((L.wf hk).rf_liest x b hrfxb))
  rcases hxob with heq | hob
  · simpa only [heq] using hxb
  · exact rvwmoOb_trans hob hxb

/-- An access before a source fence and an access after it are ordered by rule 4: `po` is
    transitive, so the source fence itself need not be a node of the proof relation. -/
theorem poUeberZaun (L : LowerRiscV G H W ab) (hwf : G.Wohlgeformt) {a f b : E}
    (hf : G.istZaun f) (h₁ : G.po a f) (h₂ : G.po f b)
    (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b) :
    rvwmoOb H W (ab a) (ab b) := by
  exact L.poInOb (hwf.po_trans a f b h₁ h₂) ha hb

end LowerRiscV

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
