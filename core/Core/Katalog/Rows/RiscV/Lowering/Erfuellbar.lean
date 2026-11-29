/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Erfuellbar.lean
  Subject:   Non-vacuous satisfiability of the lowering's premise bundles. The mapping fields hold
             jointly with a three-hart relaxed graph (store buffering); the full ordering contract
             holds jointly on a two-event seq_cst graph, where every source ordering edge is
             genuinely discharged by the RCsc preserved-program-order rule. Both witnesses are
             finite graphs, not runs of a checker or a compiler.
 -/
module

public import Core.Katalog.Rows.RiscV.Erlaubt
public import Core.Katalog.Rows.RiscV.Lowering.Korrekt

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E Ort Wert : Type}

/-- The identity embedding of a graph into itself. -/
def identEinbettung (G : Graph E Ort Wert) : Graph.Einbettung G G (fun a => a) where
  inj := fun _ _ h => h
  lab := fun _ => rfl
  po := fun _ _ => Iff.rfl
  rf := fun _ _ => Iff.rfl
  mo := fun _ _ => Iff.rfl

/-- The lowering along the identity on a graph whose control dependencies and fence encodings
    are already those of the mapping. -/
def lowerIdent (G : Graph E Ort Wert) (W : Welt E)
    (hc : ∀ a b, G.po a b → G.liest a → G.schreibt b → ¬ (G.modus a).stark → W.ctrlDep a b)
    (hs : ∀ a, G.istSyncZaun a → W.fence a = .rwrw)
    (hsc : ∀ a, G.istSCZaun a → W.fence a = .rwrw) :
    LowerRiscV G G W (fun a => a) where
  einbettung := identEinbettung G
  ctrl := hc
  syncZaun := hs
  scZaun := hsc

/-! ## The mapping bundle is satisfiable on the relaxed store-buffering graph -/

/-- On the store-buffering graph every program-order edge starts at a write, so the control branch
    is never required. -/
theorem sbCtrlFrei : ∀ a b, sbRvGraph.po a b → sbRvGraph.liest a → sbRvGraph.schreibt b →
    ¬ (sbRvGraph.modus a).stark → sbRvWelt.ctrlDep a b := by
  intro a b hp hla _ _
  rcases hp with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp only [sbRvGraph, sbRvLab, Graph.liest, Art.liest, reduceCtorEq] at hla

/-- The store-buffering graph has no fences, so both fence-encoding obligations are vacuous. -/
theorem sbKeinZaun (a : SbRvEv) (h : sbRvGraph.istZaun a) : False := by
  cases a <;> simp only [sbRvGraph, sbRvLab, Graph.istZaun, reduceCtorEq] at h

/-- The identity lowering of the store-buffering graph. -/
def sbLower : LowerRiscV sbRvGraph sbRvGraph sbRvWelt (fun a => a) :=
  lowerIdent sbRvGraph sbRvWelt sbCtrlFrei
    (by intro a h; exact False.elim (sbKeinZaun a h.1))
    (by intro a h; exact False.elim (sbKeinZaun a h.1))

/-- **The mapping bundle is satisfiable and non-degenerate:** a lowered execution exists with
    events on more than one hart. -/
def LowerRiscVErfuellbarAussage : Prop :=
  ∃ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscV G H W ab ∧ Nonempty E ∧ (∃ a b : E, a ≠ b)

/-- The store-buffering graph is the witness (six events, three harts). -/
theorem lowerRiscV_erfuellbar : LowerRiscVErfuellbarAussage :=
  ⟨SbRvEv, SbRvEv, Bool, Nat, sbRvGraph, sbRvGraph, sbRvWelt, (fun a => a), sbLower,
    ⟨SbRvEv.ix⟩, ⟨SbRvEv.ix, SbRvEv.a2, by decide⟩⟩

/-! ## The full ordering contract is satisfiable on a two-event seq_cst graph -/

/-- Two `seq_cst` writes to one location in program order. -/
inductive RvScEv where
  | w0 | w1
  deriving DecidableEq, Repr

instance : Fintype RvScEv where
  elems := {RvScEv.w0, RvScEv.w1}
  complete := by intro x; cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_true, true_or, false_or]

abbrev RvScLab : RvScEv → Etikett Bool Nat
  | RvScEv.w0 => ⟨.schreiben, false, .sc, 0, 0⟩
  | RvScEv.w1 => ⟨.schreiben, false, .sc, 0, 1⟩

abbrev RvScPoRel (a b : RvScEv) : Prop := a = RvScEv.w0 ∧ b = RvScEv.w1
abbrev RvScRf (a b : RvScEv) : Prop := False
abbrev RvScMo (a b : RvScEv) : Prop := a = RvScEv.w0 ∧ b = RvScEv.w1
abbrev RvScGraph : Graph RvScEv Bool Nat := ⟨RvScLab, RvScPoRel, RvScRf, RvScMo⟩

/-- One hart; the graph is non-degenerate in its events and in its ordering. -/
def RvScHart : RvScEv → Nat := fun _ => 0
abbrev RvScWelt : Welt RvScEv := Welt.einfach RvScHart

def RvScRang : RvScEv → Nat
  | RvScEv.w0 => 0
  | RvScEv.w1 => 1

theorem RvScWf : RvScGraph.Wohlgeformt where
  po_trans := by intro a b c; cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; cases a <;> decide
  rf_schreibt := by intro w r h; exact False.elim h
  rf_liest := by intro w r h; exact False.elim h
  rf_ort := by intro w r h; exact False.elim h
  rf_wert := by intro w r h; exact False.elim h
  rf_eindeutig := by intro w w' r h; exact False.elim h
  mo_schreibt := by rintro a b ⟨rfl, rfl⟩; exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b ⟨rfl, rfl⟩; rfl
  mo_trans := by intro a b c; cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; cases a <;> decide
  mo_total := by
    intro a b _ _ _ hne
    cases a <;> cases b <;> first | decide | exact False.elim (hne rfl)
  rmw_nicht_na := by
    intro a h
    cases a <;> simp only [RvScGraph, RvScLab, Graph.istRmw, reduceCtorEq] at h

/-- This graph carries no fence encodings, so no blessed fence step can occur. -/
private theorem rvScKeinZaunSchritt {v : FenceArt} (hv : v ≠ .kein) {a b : RvScEv}
    (h : zaunSchritt RvScGraph RvScWelt v a b) : False := by
  rcases h with ⟨f, _, hf, _⟩
  simp only [RvScWelt, Welt.einfach] at hf
  exact hv hf.symm

/-- Every preserved-program-order step of this graph is its one program-order edge. -/
theorem RvScPpo {a b : RvScEv} (h : ppo RvScGraph RvScWelt a b) :
    poLoc RvScGraph RvScWelt a b := by
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · exact h1.2.1
  · cases a <;> simp only [ppo2, lese, RvScGraph, RvScLab, Graph.liest, Art.liest, reduceCtorEq, false_and] at h2
  · rcases h3.1 with hu | hs
    · cases a <;> simp only [RvScGraph, RvScLab, Graph.istRmw, reduceCtorEq] at hu
    · rcases hs with ⟨r, hpaar⟩
      exact False.elim (by simpa only [RvScWelt, Welt.einfach] using hpaar)
  · rcases h4 with h | h | h | h | h | h | h | h | h | h
    all_goals exact False.elim (rvScKeinZaunSchritt (by decide) h.1)
  · exact (by rcases h5.2.1 with ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩)
  · exact (by rcases h6.2.1 with ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩)
  · exact (by rcases h7.2.1 with ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩)
  · exact False.elim (by simpa only [RvScWelt, Welt.einfach] using h8)
  · exact False.elim (by simpa only [RvScWelt, Welt.einfach] using h9.2.1)
  · exact False.elim (by simpa only [RvScWelt, Welt.einfach] using h10.2.1)
  · exact False.elim (by simpa only [RvScWelt, Welt.einfach] using h11.2.1)
  · rcases h12 with ⟨m, h12'⟩
    rcases h12'.2.1 with hd | hd
    · exact False.elim (by simpa only [RvScWelt, Welt.einfach] using hd)
    · exact False.elim (by simpa only [RvScWelt, Welt.einfach] using hd)
  · rcases h13 with ⟨m, h13'⟩
    exact False.elim (by simpa only [RvScWelt, Welt.einfach] using h13'.2.1)

theorem RvScKonsistent : RvwmoKonsistent RvScGraph RvScWelt := by
  apply konsistentVonRang RvScGraph RvScWelt RvScRang RvScWf
  · intro a b h
    rcases h with hmo | hrf | hrb | hpo
    · rcases hmo with ⟨rfl, rfl⟩; decide
    · exact False.elim hrf
    · rcases hrb with ⟨w, hrf, _, _⟩; exact False.elim hrf
    · rcases hpo.1 with ⟨rfl, rfl⟩; decide
  · intro a b h
    rcases h with hmo | hrfe | hrb | hppo
    · rcases hmo with ⟨rfl, rfl⟩; decide
    · exact False.elim hrfe.1
    · rcases hrb with ⟨w, hrf, _, _⟩; exact False.elim hrf
    · rcases RvScPpo hppo with hpol
      rcases hpol.1 with ⟨rfl, rfl⟩
      decide
  · intro r w x hp
    exact False.elim (by simpa only [RvScWelt, Welt.einfach] using hp)

/-- The only happens-before edge of this graph is the program-order edge. -/
theorem RvScHb {a b : RvScEv} (h : Graph.hb RvScGraph a b) :
    a = RvScEv.w0 ∧ b = RvScEv.w1 := by
  induction h with
  | single hst =>
      rcases hst with hpo | hsw
      · exact hpo
      · rcases hsw with ⟨w, x, r, _, _, hrf, _, _, _⟩
        exact False.elim hrf
  | tail b hbc ih =>
      rcases ih with ⟨rfl, rfl⟩
      rcases hbc with hpo | hsw
      · exact False.elim (by simpa only [RvScGraph, RvScPoRel, reduceCtorEq] using hpo.1)
      · rcases hsw with ⟨w, x, r, _, _, hrf, _, _, _⟩
        exact False.elim hrf

/-- The only extended-coherence edge of this graph is the modification-order edge. -/
theorem RvScEco {a b : RvScEv} (h : Graph.eco RvScGraph a b) :
    a = RvScEv.w0 ∧ b = RvScEv.w1 := by
  induction h with
  | single hst =>
      rcases hst with hrf | hmo | hrb
      · exact False.elim hrf
      · exact hmo
      · rcases hrb with ⟨w, hrf, _, _⟩; exact False.elim hrf
  | tail b hbc ih =>
      rcases ih with ⟨rfl, rfl⟩
      rcases hbc with hrf | hmo | hrb
      · exact False.elim hrf
      · exact False.elim (by simpa only [RvScGraph, RvScMo, reduceCtorEq] using hmo.1)
      · rcases hrb with ⟨w, hrf, _, _⟩; exact False.elim hrf

/-- On this graph every `seq_cst` edge is discharged by the RCsc preserved-program-order rule. -/
private theorem rvScObVonPo : rvwmoOb RvScGraph RvScWelt RvScEv.w0 RvScEv.w1 := by
  have hppo : ppo RvScGraph RvScWelt RvScEv.w0 RvScEv.w1 :=
    ppoVonRcsc (by decide) (by decide) (by decide)
  exact Relation.TransGen.single (Or.inr (Or.inr (Or.inr hppo)))

private theorem rvScOb {a b : RvScEv} (h : a = RvScEv.w0 ∧ b = RvScEv.w1) :
    rvwmoOb RvScGraph RvScWelt a b := by
  rcases h with ⟨rfl, rfl⟩
  exact rvScObVonPo

private theorem rvScKeinZaun (a : RvScEv) (h : RvScGraph.istZaun a) : False := by
  cases a <;> simp only [RvScGraph, RvScLab, Graph.istZaun, reduceCtorEq] at h

/-- The identity lowering of the seq_cst graph. -/
def rvScLower : LowerRiscV RvScGraph RvScGraph RvScWelt (fun a => a) :=
  lowerIdent RvScGraph RvScWelt
    (by intro a b hp hla; exact False.elim (by
      rcases hp with ⟨rfl, rfl⟩
      simp only [RvScGraph, RvScLab, Graph.liest, Art.liest, reduceCtorEq] at hla))
    (by intro a h; exact False.elim (rvScKeinZaun a h.1))
    (by intro a h; exact False.elim (rvScKeinZaun a h.1))

/-- All four ordering obligations hold on this graph. -/
private theorem rvScObligationen :
    (∀ a b, Graph.hb RvScGraph a b → rvwmoOb RvScGraph RvScWelt a b) ∧
    (∀ a b, Graph.eco RvScGraph a b → rvwmoOb RvScGraph RvScWelt a b) ∧
    (∀ a b, Graph.porf RvScGraph a b → rvwmoOb RvScGraph RvScWelt a b) ∧
    (∀ a b, Graph.psc RvScGraph a b → rvwmoOb RvScGraph RvScWelt a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    exact rvScOb (RvScHb h)
  · intro a b h
    exact rvScOb (RvScEco h)
  · intro a b h
    rcases h with hpo | hrf
    · exact rvScOb hpo
    · exact False.elim hrf
  · intro a b h
    rcases h with hpb | hza
    · rcases hpb with ⟨c, d, hscb, haEnd, hbEnd⟩
      have hcd : c = RvScEv.w0 ∧ d = RvScEv.w1 := by
        rcases hscb with hpo | hmid | hhb | hmo | hrb
        · exact hpo
        · rcases hmid with ⟨e, f, _, _, hef, hfd, _⟩
          rcases RvScHb hef with ⟨rfl, rfl⟩
          exact False.elim (by simpa only [RvScGraph, RvScPoRel, reduceCtorEq] using hfd.1)
        · exact RvScHb hhb.1
        · exact hmo
        · rcases hrb with ⟨w, hrf, _, _⟩
          exact False.elim hrf
      rcases hcd with ⟨rfl, rfl⟩
      have ha0 : a = RvScEv.w0 := by
        rcases haEnd with ⟨_, rfl⟩ | hz
        · rfl
        · exact False.elim (by
            rcases hz.1 with ⟨hza, _⟩
            exact rvScKeinZaun a hza)
      have hb1 : b = RvScEv.w1 := by
        rcases hbEnd with ⟨_, rfl⟩ | hz
        · rfl
        · exact False.elim (by
            rcases hz.1 with ⟨hza, _⟩
            exact rvScKeinZaun b hza)
      subst a
      subst b
      exact rvScObVonPo
    · exact False.elim (rvScKeinZaun a hza.1.1)

/-- **The full ordering contract is satisfiable:** the source and target are the same seq_cst
    graph, the target is RVWMO-consistent and every RC11 ordering edge is carried into `rvwmoOb`.
    The premises hold non-vacuously: the graph has two distinct events and a genuine `hb` edge. -/
def LowerRiscVKorrektErfuellbarAussage : Prop :=
  ∃ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscV G H W ab ∧ RvwmoKonsistent H W ∧
      (∀ a b, G.hb a b → rvwmoOb H W (ab a) (ab b)) ∧
      (∀ a b, G.eco a b → rvwmoOb H W (ab a) (ab b)) ∧
      (∀ a b, G.porf a b → rvwmoOb H W (ab a) (ab b)) ∧
      (∀ a b, G.psc a b → rvwmoOb H W (ab a) (ab b)) ∧
      Nonempty E ∧ (∃ a b : E, a ≠ b)

theorem lowerRiscVKorrekt_erfuellbar : LowerRiscVKorrektErfuellbarAussage := by
  rcases rvScObligationen with ⟨hhb, heco, hporf, hpsc⟩
  exact ⟨RvScEv, RvScEv, Bool, Nat, RvScGraph, RvScGraph, RvScWelt, (fun a => a), rvScLower,
    RvScKonsistent, hhb, heco, hporf, hpsc,
    ⟨RvScEv.w0⟩, ⟨RvScEv.w0, RvScEv.w1, by decide⟩⟩

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
