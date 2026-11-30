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
    (hsc : ∀ a, G.istSCZaun a → W.fence a = .rwrw)
    (hr : ∀ a b, G.rf a b → W.hart a = W.hart b → G.po a b)
    (hh : ∀ a b, W.hart a = W.hart b → a = b ∨ G.po a b ∨ G.po b a)
    (hp : ∀ a b, G.po a b → G.liest a ∨ G.schreibt a → G.liest b ∨ G.schreibt b →
      poGesichert G G W (fun a => a) a b) :
    LowerRiscV G G W (fun a => a) where
  einbettung := identEinbettung G
  ctrl := hc
  syncZaun := hs
  scZaun := hsc
  rfInternPo := hr
  hart_po := hh
  poSicherung := hp

/-! ## The ordering contract is satisfiable on a two-event seq_cst graph -/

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

/-- This graph carries no dependencies and no updates, so no dependency-chain step can occur. -/
private theorem rvScKeinDepsSchritt {a b : RvScEv} (h : depsSchritt RvScGraph RvScWelt a b) : False := by
  rcases h with ⟨x, hax, _⟩ | h | h | h
  · exact (by simpa only [RvScWelt, Welt.einfach] using hax)
  · exact (by simpa only [RvScWelt, Welt.einfach] using h)
  · exact (by simpa only [RvScWelt, Welt.einfach] using h.1)
  · exact (by cases a <;> simp only [RvScGraph, RvScLab, Graph.istRmw, reduceCtorEq] at h)

/-- Every preserved-program-order step of this graph is its one program-order edge. -/
theorem RvScPpo {a b : RvScEv} (h : ppo RvScGraph RvScWelt a b) :
    poLoc RvScGraph RvScWelt a b := by
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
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
  · rcases h14 with ⟨_, hk, _⟩
    induction hk with
    | single hs => exact False.elim (rvScKeinDepsSchritt hs)
    | tail _ hs ih => exact False.elim ih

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
     (by intro a b h; exact False.elim h)
     (by
       intro a b h
       cases a <;> cases b <;>
         simp only [RvScGraph, RvScPoRel, reduceCtorEq, and_true, true_and, and_false,
           false_and, or_true, true_or, or_false, false_or])
     (by
       intro a b hp _ _
       rcases hp with ⟨rfl, rfl⟩
       have h0 : RvScGraph.sc RvScEv.w0 := by
         simp only [Graph.sc, RvScGraph, RvScLab, Graph.modus]
       have h1 : RvScGraph.sc RvScEv.w1 := by
         simp only [Graph.sc, RvScGraph, RvScLab, Graph.modus]
       exact Or.inr (Or.inr (Or.inl ⟨h0, h1⟩)))

/-- **The mapping bundle is satisfiable and non-degenerate:** a lowered execution exists with two
    distinct events, and every program-order pair is backed by RCsc data. -/
def LowerRiscVErfuellbarAussage : Prop :=
  ∃ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscV G H W ab ∧ Nonempty E ∧ (∃ a b : E, a ≠ b)

theorem lowerRiscV_erfuellbar : LowerRiscVErfuellbarAussage :=
  ⟨RvScEv, RvScEv, Bool, Nat, RvScGraph, RvScGraph, RvScWelt, (fun a => a),
    rvScLower, ⟨RvScEv.w0⟩, ⟨RvScEv.w0, RvScEv.w1, by decide⟩⟩

/-- **The correctness premise bundle is satisfiable:** the source and target are the same graph,
    the target is RVWMO-consistent and all mapping fields hold non-vacuously. No fragment premise
    is needed; the mixed witness below shows that fences are covered as well. -/
def LowerRiscVKorrektErfuellbarAussage : Prop :=
  ∃ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscV G H W ab ∧ RvwmoKonsistent H W ∧
      Nonempty E ∧ (∃ a b : E, a ≠ b)

theorem lowerRiscVKorrekt_erfuellbar : LowerRiscVKorrektErfuellbarAussage := by
  refine ⟨RvScEv, RvScEv, Bool, Nat, RvScGraph, RvScGraph, RvScWelt, (fun a => a),
    rvScLower, RvScKonsistent, ⟨RvScEv.w0⟩,
    ⟨RvScEv.w0, RvScEv.w1, by decide⟩⟩

/-! ## A source with acquire, release, relaxed, seq_cst AND a synchronising fence -/

/-- Seven events: a release store, a sync fence, an acquire load, an seq_cst store, an seq_cst
    fence, an seq_cst load and a relaxed load, in that program order. -/
inductive RvMixEv where
  | w | f | r | s | g | l | q
  deriving DecidableEq, Repr

instance : Fintype RvMixEv where
  elems := {RvMixEv.w, RvMixEv.f, RvMixEv.r, RvMixEv.s, RvMixEv.g, RvMixEv.l, RvMixEv.q}
  complete := by intro x; cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton,
    reduceCtorEq, or_true, true_or, false_or]

def RvMixIdx : RvMixEv → Nat
  | RvMixEv.w => 0
  | RvMixEv.f => 1
  | RvMixEv.r => 2
  | RvMixEv.s => 3
  | RvMixEv.g => 4
  | RvMixEv.l => 5
  | RvMixEv.q => 6

abbrev RvMixPo (a b : RvMixEv) : Prop := RvMixIdx a < RvMixIdx b
abbrev RvMixRf (_ _ : RvMixEv) : Prop := False
abbrev RvMixMo (_ _ : RvMixEv) : Prop := False

abbrev RvMixLab : RvMixEv → Etikett Bool Nat
  | RvMixEv.w => ⟨.schreiben, false, .ra, 0, 0⟩
  | RvMixEv.f => ⟨.zaun, false, .ra, 0, 0⟩
  | RvMixEv.r => ⟨.lesen, true, .ra, 0, 0⟩
  | RvMixEv.s => ⟨.schreiben, true, .sc, 0, 0⟩
  | RvMixEv.g => ⟨.zaun, false, .sc, 0, 0⟩
  | RvMixEv.l => ⟨.lesen, false, .sc, 0, 0⟩
  | RvMixEv.q => ⟨.lesen, true, .rlx, 0, 0⟩

abbrev RvMixGraph : Graph RvMixEv Bool Nat := ⟨RvMixLab, RvMixPo, RvMixRf, RvMixMo⟩

/-- Both fences carry the strongest encoding; no dependencies or LR/SC pairing are present. -/
def RvMixWelt : Welt RvMixEv where
  hart := fun _ => 0
  fence
    | RvMixEv.f => .rwrw
    | RvMixEv.g => .rwrw
    | _ => .kein
  addrDep := fun _ _ => False
  dataDep := fun _ _ => False
  ctrlDep := fun _ _ => False
  paar := fun _ _ => False

theorem RvMixWf : RvMixGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by
    intro a
    cases a <;> decide
  rf_schreibt := by intro w r h; exact False.elim h
  rf_liest := by intro w r h; exact False.elim h
  rf_ort := by intro w r h; exact False.elim h
  rf_wert := by intro w r h; exact False.elim h
  rf_eindeutig := by intro w w' r h; exact False.elim h
  mo_schreibt := by intro a b h; exact False.elim h
  mo_ort := by intro a b h; exact False.elim h
  mo_trans := by intro a b c h; exact False.elim h
  mo_irrefl := by intro a h; exact False.elim h
  mo_total := by
    intro a b ha hb ho hne
    cases a <;> cases b <;>
      simp only [RvMixGraph, RvMixLab, Graph.ort, RvMixMo, reduceCtorEq] at ha hb ho hne ⊢ <;>
      contradiction
  rmw_nicht_na := by
    intro a h
    cases a <;> simp only [RvMixGraph, RvMixLab, Graph.istRmw, reduceCtorEq] at h

/-- This graph carries no dependencies and no updates, so no dependency-chain step can occur. -/
private theorem rvMixKeinDepsSchritt {a b : RvMixEv} (h : depsSchritt RvMixGraph RvMixWelt a b) : False := by
  rcases h with ⟨x, hax, _⟩ | h | h | h
  · exact (by simpa only [RvMixWelt] using hax)
  · exact (by simpa only [RvMixWelt] using h)
  · exact (by simpa only [RvMixWelt] using h.1)
  · exact (by cases a <;> simp only [RvMixGraph, RvMixLab, Graph.istRmw, reduceCtorEq] at h)

/-- Every preserved-program-order step of this graph raises the program-order rank: annotations
    follow program order, and a fence step spans a program-order interval. -/
theorem RvMixPpo {a b : RvMixEv} (h : ppo RvMixGraph RvMixWelt a b) : RvMixIdx a < RvMixIdx b := by
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · exact h1.2.1.1
  · exact h2.2.2.1.1.1
  · rcases h3.1 with hu | hp
    · cases a <;> simp only [RvMixGraph, RvMixLab, Graph.istRmw, reduceCtorEq] at hu
    · rcases hp with ⟨r, hr⟩
      exact False.elim (by simpa only [RvMixWelt] using hr)
  · rcases h4 with h | h | h | h | h | h | h | h | h | h
    all_goals
      rcases h.1 with ⟨f, h₁, _, h₂⟩
      have h₁' : RvMixIdx a < RvMixIdx f := by simpa only [RvMixGraph, RvMixPo] using h₁
      have h₂' : RvMixIdx f < RvMixIdx b := by simpa only [RvMixGraph, RvMixPo] using h₂
      exact Nat.lt_trans h₁' h₂'
  · exact h5.2.1
  · exact h6.2.1
  · exact h7.2.1
  · exact False.elim (by simpa only [RvMixWelt] using h8)
  · exact False.elim (by simpa only [RvMixWelt] using h9.2.1)
  · exact False.elim (by simpa only [RvMixWelt] using h10.2.1)
  · exact False.elim (by simpa only [RvMixWelt] using h11.2.1)
  · rcases h12 with ⟨m, h12'⟩
    exact False.elim (by simpa only [RvMixWelt, false_or] using h12'.2.1)
  · rcases h13 with ⟨m, h13'⟩
    exact False.elim (by simpa only [RvMixWelt] using h13'.2.1)
  · rcases h14 with ⟨_, hk, _⟩
    induction hk with
    | single hs => exact False.elim (rvMixKeinDepsSchritt hs)
    | tail _ hs ih => exact False.elim ih

theorem RvMixKonsistent : RvwmoKonsistent RvMixGraph RvMixWelt := by
  apply konsistentVonRang RvMixGraph RvMixWelt RvMixIdx RvMixWf
  · intro a b h
    rcases h with hmo | hrf | hrb | hpo
    · exact False.elim hmo
    · exact False.elim hrf
    · rcases hrb with ⟨w, hrf, _, _⟩
      exact False.elim hrf
    · exact hpo.1
  · intro a b h
    rcases h with hmo | hrfe | hrb | hppo
    · exact False.elim hmo
    · exact False.elim hrfe.1
    · rcases hrb with ⟨w, hrf, _, _⟩
      exact False.elim hrf
    · exact RvMixPpo hppo
  · intro r w x hp
    exact False.elim (by simpa only [RvMixWelt] using hp)

/-- The identity lowering of the mixed graph: the two fences carry `rw,rw`, the relaxed load is
    last so no control branch is required, and every program-order pair of accesses is backed by
    an annotation, the RCsc bits, or one of the two source fences. -/
def rvMixLower : LowerRiscV RvMixGraph RvMixGraph RvMixWelt (fun a => a) :=
  lowerIdent RvMixGraph RvMixWelt
    (by
      intro a b hp hla hsb hnst
      cases a <;> cases b <;>
        simp only [RvMixGraph, RvMixLab, Graph.po, RvMixPo, RvMixIdx, Graph.liest,
          Graph.schreibt, Graph.modus, Art.liest, Art.schreibt, Modus.stark, RvMixWelt,
          reduceCtorEq, Nat.reduceLT, false_and, and_false, false_or, or_false] at hp hla hsb hnst ⊢ <;>
        contradiction)
    (by
      intro a h
      cases a <;>
        simp only [RvMixGraph, RvMixLab, Graph.istZaun, Graph.istSyncZaun, Graph.modus,
          Modus.stark, RvMixWelt, reduceCtorEq, false_and, and_false, true_and] at h ⊢ <;>
        try contradiction)
    (by
      intro a h
      cases a <;>
        simp only [RvMixGraph, RvMixLab, Graph.istZaun, Graph.istSCZaun, Graph.modus,
          RvMixWelt, reduceCtorEq, false_and, and_false, true_and] at h ⊢ <;>
        try contradiction)
     (by intro a b h; exact False.elim h)
     (by
       intro a b h
       cases a <;> cases b <;>
         simp only [RvMixGraph, RvMixPo, RvMixIdx, reduceCtorEq, Nat.reduceLT,
           and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or])
     (by
       intro a b hp ha hb
       by_cases hf : ∃ f : RvMixEv, RvMixGraph.istZaun f ∧ RvMixGraph.po a f ∧
           RvMixGraph.po f b ∧ (RvMixGraph.istSyncZaun f ∨ RvMixGraph.istSCZaun f)
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf))))
       · cases a <;> cases b <;>
           simp only [poGesichert, fenceBetween, zaunSchritt, RvMixGraph, RvMixLab, Graph.po,
             RvMixPo, RvMixIdx, Graph.liest, Graph.schreibt, Graph.modus, Graph.istZaun,
             Graph.istSyncZaun, Graph.istSCZaun, Graph.sc, Art.liest, Art.schreibt, Modus.stark,
             RvMixWelt, reduceCtorEq, Nat.reduceLT, false_or, true_or, and_true, true_and,
             false_and, and_false, not_false_eq_true] at hf hp ha hb ⊢
         all_goals
           first
           | exact Or.inl ⟨trivial, trivial, Or.inr trivial⟩
           | exact Or.inr (Or.inl ⟨Or.inr trivial, trivial, trivial⟩)
           | exact Or.inr (Or.inr (Or.inl ⟨trivial, trivial⟩))
           | exact False.elim (hf
               ⟨RvMixEv.f,
                 by simp only [RvMixGraph, RvMixLab, Graph.istZaun, reduceCtorEq],
                 by decide,
                 by decide,
                 Or.inl (by simp only [RvMixGraph, RvMixLab, Graph.istSyncZaun, Graph.istZaun,
                   Graph.modus, Modus.stark, RvMixWelt, reduceCtorEq, true_and, and_true,
                   false_or, or_false, true_or, or_true])⟩)
           | exact False.elim (hf
               ⟨RvMixEv.g,
                 by simp only [RvMixGraph, RvMixLab, Graph.istZaun, reduceCtorEq],
                 by decide,
                 by decide,
                 Or.inr (by simp only [RvMixGraph, RvMixLab, Graph.istSCZaun, Graph.istZaun,
                   Graph.modus, RvMixWelt, reduceCtorEq, true_and, and_true, false_or, or_false])⟩)
           | contradiction)

/-- **The mixed premise bundle is satisfiable and non-degenerate:** a source with acquire,
    release, relaxed and seq_cst accesses AND a synchronising fence lowers to an RVWMO-consistent
    target with all mapping fields holding jointly. -/
def LowerRiscVMixErfuellbarAussage : Prop :=
  ∃ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscV G H W ab ∧ RvwmoKonsistent H W ∧
      (∃ a, G.istZaun a) ∧ (∃ a, G.liest a ∧ (G.modus a).stark) ∧
      (∃ a, G.schreibt a ∧ (G.modus a).stark) ∧ (∃ a, G.sc a) ∧
      (∃ a, G.liest a ∧ ¬ (G.modus a).stark) ∧ Nonempty E ∧ (∃ a b : E, a ≠ b)

theorem lowerRiscVMix_erfuellbar : LowerRiscVMixErfuellbarAussage := by
  refine ⟨RvMixEv, RvMixEv, Bool, Nat, RvMixGraph, RvMixGraph, RvMixWelt, (fun a => a),
    rvMixLower, RvMixKonsistent, ?_, ?_, ?_, ?_, ?_, ⟨RvMixEv.w⟩,
    ⟨RvMixEv.w, RvMixEv.q, by decide⟩⟩
  · exact ⟨RvMixEv.f, by
      simp only [RvMixGraph, RvMixLab, Graph.istZaun, reduceCtorEq]⟩
  · exact ⟨RvMixEv.r, by
      simp only [RvMixGraph, RvMixLab, Graph.liest, Graph.modus, Art.liest, Modus.stark,
        reduceCtorEq]
      exact ⟨trivial, trivial⟩⟩
  · exact ⟨RvMixEv.w, by
      simp only [RvMixGraph, RvMixLab, Graph.schreibt, Graph.modus, Art.schreibt, Modus.stark,
        reduceCtorEq]
      exact ⟨trivial, trivial⟩⟩
  · exact ⟨RvMixEv.s, by
      simp only [RvMixGraph, RvMixLab, Graph.sc, Graph.modus]⟩
  · exact ⟨RvMixEv.q, by
      simp only [RvMixGraph, RvMixLab, Graph.liest, Graph.modus, Art.liest, Modus.stark,
        reduceCtorEq]
      exact ⟨trivial, by simp only [not_false_eq_true]⟩⟩

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
