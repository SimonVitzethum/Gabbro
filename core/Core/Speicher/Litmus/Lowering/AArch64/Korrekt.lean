/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Korrekt.lean
  Subject:   LOWERING PROOF, PARTS (b) and (c): the ordering obligations. If every RC11 ordering
             edge (`hb`, `eco`, `po ∪ rf`, `psc`) between source events is ordered by `a64ob` of
             the target, then the AArch64 axioms give every RC11 axiom: `hb` and `psc` cannot be
             cyclic and `hb ; eco?` and `po ∪ rf` cannot be cyclic. The mapping's fields (acquire,
             release, the no-thin-air branch, the DMB fences) discharge these obligations for the
             ordered fragment in Ordnung.lean; the obligations themselves are the compiler's
             ordering contract and are stated in the row's vocabulary only.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Kohaerenz

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

namespace LowerAArch64

/-- `a64ob` is transitive, so a path of `a64ob` paths is itself an `a64ob` path; the row's
    irreflexivity therefore makes `a64ob` acyclic in the sense of the relation algebra. -/
theorem a64ob_azyklisch (hk : H.a64AArch64Konsistent Z) : Azyklisch (H.a64ob Z) := by
  intro a ha
  exact hk.extern a (transGen_von_trans (r := H.a64ob Z)
    (fun _ _ _ h1 h2 => a64ob_trans h1 h2) ha)

/-- **Part (b), happens-before is irreflexive.** A source `hb` cycle is an `a64ob` cycle in the
    target, which the row forbids. -/
theorem hb_irrefl_von_ob (hk : H.a64AArch64Konsistent Z)
    (hhb : ∀ a b, G.hb a b → H.a64ob Z (ab a) (ab b)) : ∀ a, ¬ G.hb a a := by
  intro a ha
  exact hk.extern (ab a) (hhb a a ha)

/-- **Part (b), coherence.** `hb ; eco?` is irreflexive: with `hb` and `eco` both carried into
    `a64ob`, an `hb`-edge and an `eco`-edge back form an `a64ob` cycle. The identity case is
    `hb_irrefl_von_ob`. -/
theorem kohaerent_von_ob (hk : H.a64AArch64Konsistent Z)
    (hhb : ∀ a b, G.hb a b → H.a64ob Z (ab a) (ab b))
    (heco : ∀ a b, G.eco a b → H.a64ob Z (ab a) (ab b)) :
    ∀ a b, G.hb a b → ¬ G.eco b a := by
  intro a b hh he
  exact hk.extern (ab a) (a64ob_trans (hhb a b hh) (heco b a he))

/-- A program-order path from a read to a write is ordered: an acquire read orders what follows,
    a relaxed read controls the later write. This is the compressed segment of a `po ∪ rf` cycle. -/
theorem po_pfad_in_ob (L : LowerAArch64 G H Z ab) (hw : G.Wohlgeformt) {a b : E}
    (h : Relation.TransGen G.po a b) (hl : G.liest a) (hs : G.schreibt b) :
    H.a64ob Z (ab a) (ab b) := by
  have hpo : G.po a b := transGen_von_trans hw.po_trans h
  by_cases hst : (G.modus a).stark
  · exact a64ob_von_schritt (a64bob_von_akquire ⟨L.akq a hl hst, (L.einbettung.po a b).1 hpo⟩)
  · exact a64ob_von_schritt (Or.inr (Or.inl (Or.inr (Or.inr
      (Or.inl ⟨L.ctrl a b hpo hl hs hst, (L.schreibt b).2 hs⟩)))))

/-- A `po ∪ rf` step is either a target-observed step or program order. -/
theorem porf_schritt_in_ob_oder_po (L : LowerAArch64 G H Z ab) {a b : E} (h : G.porf a b) :
    H.a64ob Z (ab a) (ab b) ∨ G.po a b := by
  rcases h with hpo | hrf
  · exact Or.inr hpo
  · rcases L.rf_intern_oder_extern hrf with hpo | hne
    · exact Or.inr hpo
    · exact Or.inl (a64ob_von_schritt (a64obs_von_rfe ⟨(L.einbettung.rf a b).1 hrf, hne⟩))

/-- **Part (b), no thin air.** `po ∪ rf` is acyclic: each step is carried into `a64ob`. -/
theorem ohneLB_von_ob (hk : H.a64AArch64Konsistent Z)
    (hporf : ∀ a b, G.porf a b → H.a64ob Z (ab a) (ab b)) : Azyklisch G.porf :=
  azyklisch_abbild ab (fun _ _ h => hporf _ _ h) (a64ob_azyklisch hk)

/-- **Part (c), the SC condition.** `psc` is acyclic: each step is carried into `a64ob`. -/
theorem psc_von_ob (hk : H.a64AArch64Konsistent Z)
    (hpsc : ∀ a b, G.psc a b → H.a64ob Z (ab a) (ab b)) : Azyklisch G.psc :=
  azyklisch_abbild ab (fun _ _ h => hpsc _ _ h) (a64ob_azyklisch hk)

/-- Every extended-coherence order step is an internal-visibility step of the target: `rf`, `mo`
    and `rb` are all clauses of `a64internSchritt` (the latter two through `a64ca`). -/
theorem eco_schritt_intern (L : LowerAArch64 G H Z ab) {a b : E} (h : G.ecoSchritt a b) :
    H.a64internSchritt (ab a) (ab b) := by
  rcases h with hrf | hmo | hrb
  · exact Or.inr (Or.inr ((L.einbettung.rf a b).1 hrf))
  · exact Or.inr (Or.inl (Or.inr ((L.einbettung.mo a b).1 hmo)))
  · exact Or.inr (Or.inl (Or.inl (L.rb_vorwaerts hrb)))

/-- Every `eco` path is an internal-visibility path of the target. -/
theorem eco_intern (L : LowerAArch64 G H Z ab) {a b : E} (h : G.eco a b) :
    Relation.TransGen H.a64internSchritt (ab a) (ab b) :=
  transGen_abbild ab (fun _ _ hstep => L.eco_schritt_intern hstep) h

/-- A transitive path of transitive paths is a transitive path: `TransGen (TransGen r)` collapses
     to `TransGen r`. -/
theorem transGen_vereinfacht {r : E → E → Prop} {a b : E}
    (h : Relation.TransGen (Relation.TransGen r) a b) : Relation.TransGen r a b := by
  induction h with
  | single h1 => exact h1
  | tail _ h2 ih => exact Relation.TransGen.trans ih h2

/-- **Extended coherence order is acyclic**, without any ordering hypothesis: it is carried into
    the internal-visibility order, which the row makes acyclic. -/
theorem eco_azyklisch (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z) : Azyklisch G.eco := by
  intro a ha
  exact hk.intern (ab a) (transGen_abbild ab (fun _ _ hstep => L.eco_schritt_intern hstep)
    (transGen_vereinfacht ha))

/-- An extended-coherence step stays at one location. -/
theorem ecoSchritt_ort (hw : G.Wohlgeformt) {a b : E} (h : G.ecoSchritt a b) : G.ort a = G.ort b := by
  rcases h with hrf | hmo | hrb
  · exact hw.rf_ort _ _ hrf
  · exact hw.mo_ort _ _ hmo
  · exact rb_ort (G := G) hw hrb

/-- Extended coherence stays at one location. -/
theorem eco_ort (hw : G.Wohlgeformt) {a b : E} (h : G.eco a b) : G.ort a = G.ort b := by
  induction h with
  | single h => exact ecoSchritt_ort hw h
  | tail _ h2 ih => exact ih.trans (ecoSchritt_ort hw h2)

/-- An `hb` path with at least one synchronisation step. -/
inductive HbMitSw (G : Graph E Ort Wert) : E → E → Prop where
  | sw {a b : E} (h : G.sw a b) : HbMitSw G a b
  | po_link {a b c : E} (hpo : G.po a b) (h : HbMitSw G b c) : HbMitSw G a c
  | step {a b c : E} (h : HbMitSw G a b) (hs : G.hbSchritt b c) : HbMitSw G a c

/-- Every `hb` path either is a program-order path or carries a synchronisation step. -/
theorem hb_oder_po_oder_sw (hw : G.Wohlgeformt) {a b : E} (h : G.hb a b) :
    G.po a b ∨ HbMitSw G a b := by
  induction h with
  | single hstep =>
      rcases hstep with hpo | hsw
      · exact Or.inl hpo
      · exact Or.inr (HbMitSw.sw hsw)
  | tail _ hstep ih =>
      rcases ih with hpo | hms
      · rcases hstep with hpo' | hsw
        · exact Or.inl (hw.po_trans _ _ _ hpo hpo')
        · exact Or.inr (HbMitSw.po_link hpo (HbMitSw.sw hsw))
      · exact Or.inr (HbMitSw.step hms hstep)

/-- **Coherence for a program-order `hb` edge**, without any ordering hypothesis: `po` between
    two events of one location is `po-loc`, and `eco` is internal; together they would close an
    internal-visibility cycle, which the row forbids. -/
theorem kohaerent_von_po (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hw : G.Wohlgeformt) {a b : E} (hpo : G.po a b) (heco : G.eco b a) : False := by
  have hiol : H.a64poLoc (ab a) (ab b) := by
    refine ⟨(L.einbettung.po a b).1 hpo, ?_⟩
    rw [L.ort a, L.ort b]
    exact (eco_ort hw heco).symm
  have hintern : Relation.TransGen H.a64internSchritt (ab b) (ab a) := L.eco_intern heco
  have ha_zu_b : H.a64internSchritt (ab a) (ab b) := Or.inl hiol
  exact hk.intern (ab b) (Relation.TransGen.tail hintern ha_zu_b)

/-- **The correctness theorem.** An AArch64-consistent target satisfying the four ordering
    obligations has an RC11-consistent source: no behaviour of the target is outside the source.
    Shape and atomicity come from Part (a), the four orderings from Parts (b) and (c). -/
theorem konsistent_von_ob (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hhb : ∀ a b, G.hb a b → H.a64ob Z (ab a) (ab b))
    (hporf : ∀ a b, G.porf a b → H.a64ob Z (ab a) (ab b))
    (heco : ∀ a b, G.eco a b → H.a64ob Z (ab a) (ab b))
    (hpsc : ∀ a b, G.psc a b → H.a64ob Z (ab a) (ab b)) : G.Konsistent where
  wf := L.wf hk
  hb_irrefl := hb_irrefl_von_ob hk hhb
  kohaerent := kohaerent_von_ob hk hhb heco
  atomar := L.atomar hk
  psc := psc_von_ob hk hpsc
  ohneLB := ohneLB_von_ob hk hporf
  liest_vorher := L.liest_vorher hk

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
