/-
  File:      core/Core/Speicher/Litmus/Imm/Relationen.lean
  Subject:   THE INTERMEDIATE MEMORY MODEL (IMM), part 2: the derived relations of Podkopaev,
             Lahav and Vafeiadis (POPL 2019), sections 3.2-3.4: `deps`, `ppo`, `bob`, `detour`,
             `psc`, the acyclicity relation `ar = rfe ∪ bob ∪ ppo ∪ detour ∪ psc ∪ strong;po;W`,
             and IMM consistency.

  Sources (arXiv:1807.07892v3): `deps` and `ppo` are defined in section 3.2 before Example 3.5,
  `bob` in section 3.3, `detour` just before Example 3.7, `psc` in section 3.3 (Example 3.8), the
  strong-RMW clause before Example 3.10, and consistency in Definition 3.11.

  Definition 3.11, read relation by relation: (1) `rf`-completeness (`rf_vollstaendig`; `co`-totality
  is `Wohlgeformt.mo_total`); (2) COHERENCE `irreflexive(hb ; eco?)`, equivalently
  `acyclic(hb|loc ∪ rf ∪ co ∪ fr)` (`hb_irrefl` and `kohaerent`); (3) ATOMICITY
  `rmw ∩ (fre ; coe) = ∅` (`atomar` and `liest_vorher`); (4) GLOBAL `acyclic(ar)` (`ar`). Section 3.1
  introduces `acyclic(po|loc ∪ rf ∪ co ∪ fr)` explicitly as the HARDWARE form of coherence and says
  language models strengthen it by replacing `po` with `hb`; IMM takes the strengthened form. So the
  two coherence fields are the paper's axiom, not an import from RC11 that the proof smuggles in.

  Deviations, documented: (i) the paper's `psc` is `[F sc];hb;eco;hb;[F sc]`; we also put the
  `hb`-only branch `[F sc];hb;[F sc]` into `immPsc`, which is RC11's `pscZaun` first branch and is
  needed for the source-side theorem over RC11 graphs. (ii) The paper's single `hb;eco?`
  coherence axiom is stored as its equivalent two clauses (`hb_irrefl` and `hb;eco` disjointness).
  (iii) The paper's RMW atomicity clause `rmw ∩ (fre;coe) = ∅` is vacuous for the single-event
  update of Core.Speicher, so the equivalent no-write-between and source-before-update clauses
  are carried directly. (iv) `casdep` and `[R_ex];po` are fields/instances of the single event.
  (v) The claim that the paper's coherence is `acyclic(po|loc ∪ rf ∪ co ∪ fr)` is refuted in
  `Imm/PaperAxiome.lean`: that weaker axiom does not yield RC11 coherence (proved counterexample).
  -/
module

public import Core.Speicher.Litmus.Imm.Basis

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert) (I : immZusatz E)

/-- **Syntactic dependencies** `deps = data ∪ ctrl ∪ addr;po? ∪ casdep ∪ [R_ex];po` of the paper,
    section 3.2. The last clause is instantiated on the single RMW event (see file header). -/
def immDepsSchritt (a b : E) : Prop :=
  I.data a b ∨ I.ctrl a b ∨ (∃ x, I.addr a x ∧ (x = b ∨ G.po x b)) ∨
    I.casdep a b ∨ (I.exklusiv a ∧ G.po a b)

/-- One step of preserved program order: the paper's `[R];(deps ∪ rfi)+;[W]`. Each step starts
    at a read, which is the paper's shape constraint on `deps` and `rfi`. -/
def immPpoSchritt (a b : E) : Prop :=
  G.liest a ∧ (G.immDepsSchritt I a b ∨ G.immRfi I a b)

/-- **Preserved program order** `[R];(deps ∪ rfi)+;[W]`. -/
def immPpo (a b : E) : Prop := Relation.TransGen (G.immPpoSchritt I) a b ∧ G.schreibt b

/-- **Barrier order** `bob = po;[Wrel] ∪ [Racq];po ∪ po;[F] ∪ [F];po ∪ [Wrel];po|loc;[W]` of the
    paper, section 3.3. -/
def immBob (a b : E) : Prop :=
  (G.po a b ∧ I.freigabe b) ∨
    (I.akquire a ∧ G.po a b) ∨
    (G.po a b ∧ G.istZaun b) ∨
    (G.istZaun a ∧ G.po a b) ∨
    (I.freigabe a ∧ G.immPoLoc a b ∧ G.schreibt b)

/-- **Detour** `(coe;rfe) ∩ po` of the paper, section 3.3. -/
def immDetour (a b : E) : Prop :=
  G.po a b ∧ ∃ w, G.immCoe I a w ∧ G.immRfe I w b

/-- **Partial SC fence order** of section 3.3: `[F sc];hb;eco;hb;[F sc]`, extended by the
    `hb`-only branch of RC11's `pscZaun` (deviation (i) in the file header). -/
def immPsc (a b : E) : Prop :=
  I.scFence a ∧ I.scFence b ∧
    (G.hb a b ∨ ∃ c d : E, G.hb a c ∧ G.eco c d ∧ G.hb d b)

/-- **The acyclicity relation** `ar` of Definition 3.11, including the strong-RMW clause of
    Example 3.10. -/
def immAr (a b : E) : Prop :=
  G.immRfe I a b ∨ G.immBob I a b ∨ G.immPpo I a b ∨ G.immDetour I a b ∨
    G.immPsc I a b ∨ (I.stark a ∧ G.po a b ∧ G.schreibt b)

variable {G I}

/-- An external reads-from step is an `ar` step. -/
theorem immAr_von_rfe {a b : E} (h : G.immRfe I a b) : G.immAr I a b := Or.inl h

/-- A barrier-ordered step is an `ar` step. -/
theorem immAr_von_bob {a b : E} (h : G.immBob I a b) : G.immAr I a b := Or.inr (Or.inl h)

/-- A preserved-program-order step is an `ar` step. -/
theorem immAr_von_ppo {a b : E} (h : G.immPpo I a b) : G.immAr I a b :=
  Or.inr (Or.inr (Or.inl h))

/-- A detour is an `ar` step. -/
theorem immAr_von_detour {a b : E} (h : G.immDetour I a b) : G.immAr I a b :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- An SC fence path is an `ar` step. -/
theorem immAr_von_psc {a b : E} (h : G.immPsc I a b) : G.immAr I a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- A strong write before a later write is an `ar` step. -/
theorem immAr_von_stark {a b : E} (h : I.stark a ∧ G.po a b ∧ G.schreibt b) :
    G.immAr I a b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- A control dependency is a syntactic dependency: `ctrl ⊆ deps`. -/
theorem immDeps_von_ctrl {a b : E} (h : I.ctrl a b) : G.immDepsSchritt I a b :=
  Or.inr (Or.inl h)

/-- A control dependency into a later store is preserved program order: `ctrl ⊆ ppo`. -/
theorem immPpo_von_ctrl {a b : E} (hl : G.liest a) (hs : G.schreibt b)
    (hctrl : I.ctrl a b) : G.immPpo I a b := by
  refine ⟨?_, hs⟩
  exact Relation.TransGen.single ⟨hl, Or.inl (immDeps_von_ctrl hctrl)⟩

/-- An internal reads-from step from a read to a write is preserved program order. -/
theorem immPpo_von_rfi {a b : E} (hl : G.liest a) (hs : G.schreibt b)
    (h : G.immRfi I a b) : G.immPpo I a b := by
  refine ⟨?_, hs⟩
  exact Relation.TransGen.single ⟨hl, Or.inr h⟩

/-- A release write orders everything program-ordered before it. -/
theorem immBob_von_frg {a b : E} (hpo : G.po a b) (hf : I.freigabe b) : G.immBob I a b :=
  Or.inl ⟨hpo, hf⟩

/-- An acquire read orders everything program-ordered after it. -/
theorem immBob_von_akq {a b : E} (ha : I.akquire a) (hpo : G.po a b) : G.immBob I a b :=
  Or.inr (Or.inl ⟨ha, hpo⟩)

/-- A fence orders what follows it. -/
theorem immBob_von_zaun_nach {a b : E} (hz : G.istZaun a) (hpo : G.po a b) :
    G.immBob I a b := Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, hpo⟩)))

/-- A fence orders what precedes it. -/
theorem immBob_von_zaun_vor {a b : E} (hpo : G.po a b) (hz : G.istZaun b) :
    G.immBob I a b := Or.inr (Or.inr (Or.inl ⟨hpo, hz⟩))

/-- A release write is ordered before a following write at the same location. -/
theorem immBob_von_frg_po_loc {a b : E} (hf : I.freigabe a) (h : G.immPoLoc a b)
    (hs : G.schreibt b) : G.immBob I a b :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, h, hs⟩)))

/-- One `ar` step is an `ar` path. -/
theorem immAr_pfad_von_schritt {a b : E} (h : G.immAr I a b) :
    Relation.TransGen (G.immAr I) a b := .single h

/-- Two `ar` paths compose to an `ar` path. -/
theorem immAr_pfad_trans {a b c : E} (h1 : Relation.TransGen (G.immAr I) a b)
    (h2 : Relation.TransGen (G.immAr I) b c) : Relation.TransGen (G.immAr I) a c :=
  Relation.TransGen.trans h1 h2

end Graph

/-- **IMM consistency**, Definition 3.11 of the paper, with the deviations recorded in the file
    header. `co`-totality is a clause of `Wohlgeformt`; `rf`-completeness is not, so it is stated
    explicitly. The fields `hb_irrefl` and `kohaerent` are the paper's coherence axiom (the paper
    writes it as `irreflexive(hb ; eco?)`), not an imported RC11 premise. -/
structure ImmKonsistent {E Ort Wert : Type} (G : Graph E Ort Wert) (I : immZusatz E) : Prop where
  wf : G.Wohlgeformt
  rf_vollstaendig : ∀ r, G.liest r → ∃ w, G.rf w r
  hb_irrefl : ∀ a, ¬ G.hb a a
  kohaerent : ∀ a b, G.hb a b → ¬ G.eco b a
  atomar : ∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u
  liest_vorher : ∀ w u, G.rf w u → G.istRmw u → G.mo w u
  ar : Azyklisch (G.immAr I)

end Gabbro.Core.Speicher
