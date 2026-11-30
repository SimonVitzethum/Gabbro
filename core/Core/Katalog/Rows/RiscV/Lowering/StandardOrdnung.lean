/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/StandardOrdnung.lean
  Subject:   ORDERING FACTS of the cheap lowering, derived from the compiler data the standard
             mapping actually carries. A program-order edge after an acquire, before a release,
             between two RCsc accesses, from a load into a store, or across a synchronising fence is
             ordered-before in the target. Reads-from is ordered-before or plain program order, and
             extended coherence stays inside the target's coherence relation.
 -/
module

public import Core.Katalog.Rows.RiscV.Lowering.Standard
public import Core.Katalog.Rows.RiscV.Lowering.Ordnung

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

namespace LowerRiscVStandard

/-- The program-order shapes the standard mapping secures. A relaxed-relaxed edge without a load
    into a store is deliberately absent: that is the freedom RVWMO needs for the performance goal. -/
def StandardMuster (G : Graph E Ort Wert) (a b : E) : Prop :=
  (G.liest a ∧ (G.modus a).stark) ∨
  (G.schreibt b ∧ (G.modus b).stark) ∨
  (G.sc a ∧ G.sc b) ∨
  (G.liest a ∧ G.schreibt b) ∨
  (∃ f : E, G.istZaun f ∧ G.po a f ∧ G.po f b ∧
    (G.istSyncZaun f ∨ G.istSCZaun f))

/-- The cheap mapping carries compiler data for every edge of standard shape. -/
theorem musterGesichert (L : LowerRiscVStandard G H W ab) {a b : E}
    (hpo : G.po a b) (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b)
    (hm : StandardMuster G a b) : poGesichertStandard G H W ab a b := by
  rcases hm with hm | hm | hm | hm | hm
  · exact Or.inl ⟨hm.1, hm.2, hb⟩
  · exact Or.inr (Or.inl ⟨ha, hm.1, hm.2⟩)
  · exact Or.inr (Or.inr (Or.inl hm))
  · by_cases hst : (G.modus a).stark
    · exact Or.inl ⟨hm.1, hst, Or.inr hm.2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm.1, hm.2, hst, L.ctrl a b hpo hm.1 hm.2 hst⟩)))
  · rcases hm with ⟨f, hfz, hfa, hfb, hst⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f, hfz, hfa, hfb, hst⟩)))

/-- Every program-order edge whose source is an acquire annotation is ordered-before. -/
theorem poNachErwerbInOb (L : LowerRiscVStandard G H W ab) {a b : E}
    (hpo : G.po a b) (hl : G.liest a) (hs : (G.modus a).stark)
    (hb : G.liest b ∨ G.schreibt b) : rvwmoOb H W (ab a) (ab b) := by
  have hpo' : H.po (ab a) (ab b) := (L.einbettung.po a b).1 hpo
  exact LowerRiscV.obVonPpo (ppoVonErwerb (L.erwerbBild a hl hs) hpo'
    ((L.memBild b).2 hb))

/-- Every program-order edge whose target is a release annotation is ordered-before. -/
theorem poVorFreigabeInOb (L : LowerRiscVStandard G H W ab) {a b : E}
    (hpo : G.po a b) (ha : G.liest a ∨ G.schreibt a) (hs : G.schreibt b)
    (hst : (G.modus b).stark) : rvwmoOb H W (ab a) (ab b) := by
  have hpo' : H.po (ab a) (ab b) := (L.einbettung.po a b).1 hpo
  exact LowerRiscV.obVonPpo (ppoVonFreigabe ((L.memBild a).2 ha) hpo'
    (L.freigabeBild b hs hst))

/-- Two RCsc annotations stay ordered by rule 7. -/
theorem poScInOb (L : LowerRiscVStandard G H W ab) {a b : E}
    (hpo : G.po a b) (ha : G.sc a) (hb : G.sc b) : rvwmoOb H W (ab a) (ab b) := by
  have hpo' : H.po (ab a) (ab b) := (L.einbettung.po a b).1 hpo
  exact LowerRiscV.obVonPpo (ppoVonRcsc (L.rcscBild a ha) hpo' (L.rcscBild b hb))

/-- **No thin air on one edge:** a program-order edge from a load into a store is ordered-before,
    whether the load is acquire (rule 5) or relaxed (the inserted control dependency, rule 11). -/
theorem poLesenSchreibenInOb (L : LowerRiscVStandard G H W ab) {a b : E}
    (hpo : G.po a b) (hl : G.liest a) (hs : G.schreibt b) :
    rvwmoOb H W (ab a) (ab b) := by
  by_cases hst : (G.modus a).stark
  · exact L.poNachErwerbInOb hpo hl hst (Or.inr hs)
  · have hd : W.ctrlDep (ab a) (ab b) := L.ctrl a b hpo hl hs hst
    exact LowerRiscV.obVonPpo (LowerRiscV.ppoVonCtrl ((L.memBild a).2 (Or.inl hl)) hd
      ((L.schreibt b).2 hs))

/-- A synchronising or seq_cst fence between two accesses orders them by rule 4. -/
theorem poZaunInOb (L : LowerRiscVStandard G H W ab) {a f b : E}
    (hf : G.istSyncZaun f ∨ G.istSCZaun f) (h₁ : G.po a f) (h₂ : G.po f b)
    (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b) :
    rvwmoOb H W (ab a) (ab b) := by
  have hf' : W.fence (ab f) = .rwrw := by
    rcases hf with hf | hf
    · exact L.syncZaun f hf
    · exact L.scZaun f hf
  have hzw : fenceBetween H W .rwrw (ab a) (ab b) :=
    ⟨ab f, (L.einbettung.po a f).1 h₁, hf', (L.einbettung.po f b).1 h₂⟩
  exact LowerRiscV.obVonPpo (fence_ppo_rwrw hzw ((L.memBild a).2 ha) ((L.memBild b).2 hb))

/-- Every edge the cheap mapping secures is ordered-before. -/
theorem standardGesichertInOb (L : LowerRiscVStandard G H W ab) {a b : E}
    (hpo : G.po a b) (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b)
    (hg : poGesichertStandard G H W ab a b) : rvwmoOb H W (ab a) (ab b) := by
  rcases hg with hg | hg | hg | hg | hg
  · exact L.poNachErwerbInOb hpo hg.1 hg.2.1 hb
  · exact L.poVorFreigabeInOb hpo ha hg.2.1 hg.2.2
  · exact L.poScInOb hpo hg.1 hg.2
  · exact L.poLesenSchreibenInOb hpo hg.1 hg.2.1
  · rcases hg with ⟨f, _, hfa, hfb, hst⟩
    exact L.poZaunInOb hst hfa hfb ha hb

/-- A reads-from edge is external (ordered-before) or internal (plain program order). -/
theorem rfInObOderPo (L : LowerRiscVStandard G H W ab) {a b : E} (h : G.rf a b) :
    rvwmoOb H W (ab a) (ab b) ∨ G.po a b := by
  by_cases hn : W.hart (ab a) = W.hart (ab b)
  · exact Or.inr (L.rfInternPo a b h hn)
  · exact Or.inl (LowerRiscV.obVonRfe ⟨(L.einbettung.rf a b).1 h, hn⟩)

/-- Extended coherence of the source stays inside the target's coherence relation. -/
theorem ecoInKoh (L : LowerRiscVStandard G H W ab) {a b : E} (h : G.eco a b) :
    Relation.TransGen (kohaerenzSchritt H W) (ab a) (ab b) := by
  induction h with
  | single hst => exact Relation.TransGen.single (by
      rcases hst with hrf | hmo | hrb
      · exact Or.inr (Or.inl ((L.einbettung.rf _ _).1 hrf))
      · exact Or.inl ((L.einbettung.mo _ _).1 hmo)
      · exact Or.inr (Or.inr (Or.inl (L.einbettung.rb hrb))))
  | tail y hy ih => exact Relation.TransGen.tail ih (by
      rcases hy with hrf | hmo | hrb
      · exact Or.inr (Or.inl ((L.einbettung.rf _ _).1 hrf))
      · exact Or.inl ((L.einbettung.mo _ _).1 hmo)
      · exact Or.inr (Or.inr (Or.inl (L.einbettung.rb hrb))))

end LowerRiscVStandard

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
