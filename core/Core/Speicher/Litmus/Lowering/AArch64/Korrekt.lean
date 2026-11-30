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

/-- A `po ∪ rf` path that starts at a read and ends at a write is observed-by the target. An
    external reads-from step is observed-by; an internal one is program order, so the whole path
    collapses to a program-order segment from a read to a write, ordered by LDAR or the branch. -/
theorem porf_pfad_ob_bis_schreiber (L : LowerAArch64 G H Z ab) (hw : G.Wohlgeformt)
    {a b : E} (h : Relation.TransGen G.porf a b) (hl : G.liest a) :
    ∀ c, G.schreibt c → (c = b ∨ G.po b c) → H.a64ob Z (ab a) (ab c) := by
  induction h with
  | single hstep =>
      rename_i b'
      intro c hsc hc
      rcases hstep with hpo | hrf
      · have hpoac : G.po a c := by
          rcases hc with rfl | hbc
          · exact hpo
          · exact hw.po_trans _ _ _ hpo hbc
        exact L.po_pfad_in_ob hw (.single hpoac) hl hsc
      · by_cases hgl : Z.gleich (ab a) (ab b')
        · have hpoab : G.po a b' := L.rf_intern_po hrf hgl
          rcases hc with rfl | hbc
          · exact L.po_pfad_in_ob hw (.single hpoab) hl hsc
          · exact L.po_pfad_in_ob hw (.single (hw.po_trans _ _ _ hpoab hbc)) hl hsc
        · have hobab : H.a64ob Z (ab a) (ab b') :=
            a64ob_von_schritt (a64obs_von_rfe ⟨(L.einbettung.rf a b').1 hrf, hgl⟩)
          rcases hc with rfl | hbc
          · exact hobab
          · exact a64ob_trans hobab (L.po_pfad_in_ob hw (.single hbc) (hw.rf_liest _ _ hrf) hsc)
  | tail hprev hstep ih =>
      rename_i m b'
      intro c hsc hc
      rcases hstep with hpo' | hrf'
      · have hmc : c = m ∨ G.po m c := by
          rcases hc with rfl | hbc
          · exact Or.inr hpo'
          · exact Or.inr (hw.po_trans _ _ _ hpo' hbc)
        exact ih c hsc hmc
      · by_cases hgl : Z.gleich (ab m) (ab b')
        · have hpomb : G.po m b' := L.rf_intern_po hrf' hgl
          have hmc : c = m ∨ G.po m c := by
            rcases hc with rfl | hbc
            · exact Or.inr hpomb
            · exact Or.inr (hw.po_trans _ _ _ hpomb hbc)
          exact ih c hsc hmc
        · have hobmb : H.a64ob Z (ab m) (ab b') :=
            a64ob_von_schritt (a64obs_von_rfe ⟨(L.einbettung.rf m b').1 hrf', hgl⟩)
          have hobam : H.a64ob Z (ab a) (ab m) := ih m (hw.rf_schreibt _ _ hrf') (Or.inl rfl)
          have hobab : H.a64ob Z (ab a) (ab b') := a64ob_trans hobam hobmb
          rcases hc with rfl | hbc
          · exact hobab
          · exact a64ob_trans hobab (L.po_pfad_in_ob hw (.single hbc) (hw.rf_liest _ _ hrf') hsc)

/-- Every `po ∪ rf` path either contains an external reads-from step with the surrounding paths,
    or is a program-order path. -/
theorem pfad_extern_rf_oder_po (L : LowerAArch64 G H Z ab) {a b : E}
    (h : Relation.TransGen G.porf a b) :
    (∃ u v, G.rf u v ∧ ¬ Z.gleich (ab u) (ab v) ∧
      (u = a ∨ Relation.TransGen G.porf a u) ∧ (v = b ∨ Relation.TransGen G.porf v b)) ∨
      Relation.TransGen G.po a b := by
  induction h with
  | single hstep =>
      rename_i b'
      rcases hstep with hpo | hrf
      · exact Or.inr (.single hpo)
      · by_cases hgl : Z.gleich (ab a) (ab b')
        · exact Or.inr (.single (L.rf_intern_po hrf hgl))
        · exact Or.inl ⟨a, b', hrf, hgl, Or.inl rfl, Or.inl rfl⟩
  | tail hprev hstep ih =>
      rename_i m b'
      rcases ih with ⟨u, v, hrf, hne, hprä, hsuf⟩ | hpo
      · refine Or.inl ⟨u, v, hrf, hne, hprä, ?_⟩
        rcases hsuf with rfl | hsuf
        · exact Or.inr (.single hstep)
        · exact Or.inr (Relation.TransGen.trans hsuf (.single hstep))
      · rcases hstep with hpo' | hrf'
        · exact Or.inr (Relation.TransGen.trans hpo (.single hpo'))
        · by_cases hgl : Z.gleich (ab m) (ab b')
          · exact Or.inr (Relation.TransGen.trans hpo (.single (L.rf_intern_po hrf' hgl)))
          · exact Or.inl ⟨m, b', hrf', hgl, Or.inr (transGen_mono (r := G.po) (s := G.porf) (fun _ _ h => Or.inl h) hpo), Or.inl rfl⟩

/-- An external reads-from edge whose target can reach its source closes an observed-by cycle. -/
theorem extern_rf_zyklus_falsch (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hw : G.Wohlgeformt) {x y : E} (hrf : G.rf x y) (hne : ¬ Z.gleich (ab x) (ab y))
    (hzyklus : Relation.TransGen G.porf y x) : False := by
  have hobxy : H.a64ob Z (ab x) (ab y) :=
    a64ob_von_schritt (a64obs_von_rfe ⟨(L.einbettung.rf x y).1 hrf, hne⟩)
  have hobyx : H.a64ob Z (ab y) (ab x) :=
    L.porf_pfad_ob_bis_schreiber hw hzyklus (hw.rf_liest _ _ hrf) x (hw.rf_schreibt _ _ hrf) (Or.inl rfl)
  exact hk.extern (ab x) (a64ob_trans hobxy hobyx)

/-- **Part (b), no thin air, from the mapping alone.** `po ∪ rf` is acyclic. -/
theorem ohneLB_aus_abbildung (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z) :
    Azyklisch G.porf := by
  have hw : G.Wohlgeformt := L.wf hk
  intro a hcyc
  have hhatrf : (∃ x y, G.rf x y ∧ Relation.TransGen G.porf y x) ∨ Relation.TransGen G.po a a := by
    rcases L.pfad_extern_rf_oder_po hcyc with ⟨u, v, hrf, hne, hprä, hsuf⟩ | hpo
    · refine Or.inl ⟨u, v, hrf, ?_⟩
      rcases hsuf with rfl | hsuf
      · rcases hprä with rfl | hprä
        · exact hcyc
        · exact hprä
      · rcases hprä with rfl | hprä
        · exact hsuf
        · exact Relation.TransGen.trans hsuf hprä
    · exact Or.inr hpo
  rcases hhatrf with ⟨x, y, hrf, hyx⟩ | hpo
  · by_cases hgl : Z.gleich (ab x) (ab y)
    · have hpoxy : G.po x y := L.rf_intern_po hrf hgl
      rcases L.pfad_extern_rf_oder_po hyx with ⟨u, v, hrf', hne, hprä, hsuf⟩ | hpo'
      · have hpfad_v_u : Relation.TransGen G.porf v u := by
          rcases hsuf with rfl | hsuf
          · rcases hprä with rfl | hprä
            · exact .single (Or.inl hpoxy)
            · exact Relation.TransGen.trans (.single (Or.inl hpoxy)) hprä
          · rcases hprä with rfl | hprä
            · exact Relation.TransGen.trans hsuf (.single (Or.inl hpoxy))
            · exact Relation.TransGen.trans hsuf (Relation.TransGen.trans (.single (Or.inl hpoxy)) hprä)
        exact L.extern_rf_zyklus_falsch hk hw hrf' hne hpfad_v_u
      · exact hw.po_irrefl x (transGen_von_trans hw.po_trans
          (Relation.TransGen.trans (.single hpoxy) hpo'))
    · exact L.extern_rf_zyklus_falsch hk hw hrf hgl hyx
  · exact hw.po_irrefl a (transGen_von_trans hw.po_trans hpo)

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

/-- A write is not a fence. -/
theorem schreibt_nicht_zaun {a : E} (h : G.schreibt a) : ¬ G.istZaun a := by
  cases hlab : (G.lab a).art <;>
    simp only [Graph.schreibt, Graph.istZaun, Art.schreibt, hlab,
      reduceCtorEq, not_false_eq_true] at h ⊢

/-- A read is not a fence. -/
theorem liest_nicht_zaun {a : E} (h : G.liest a) : ¬ G.istZaun a := by
  cases hlab : (G.lab a).art <;>
    simp only [Graph.liest, Graph.istZaun, Art.liest, hlab, reduceCtorEq,
      not_false_eq_true] at h ⊢

/-- An access is not a fence. -/
theorem zugriff_nicht_zaun {a : E} (h : G.liest a ∨ G.schreibt a) : ¬ G.istZaun a := by
  rcases h with hl | hs
  · exact liest_nicht_zaun hl
  · exact schreibt_nicht_zaun hs

/-- A fence neither reads nor writes. -/
theorem zaun_nicht_schreibt {a : E} (h : G.istZaun a) : ¬ G.schreibt a := by
  intro hs
  exact schreibt_nicht_zaun hs h

/-- An extended-coherence step touches only accesses. -/
theorem ecoSchritt_zugriff (hw : G.Wohlgeformt) {a b : E} (h : G.ecoSchritt a b) :
    (G.liest a ∨ G.schreibt a) ∧ (G.liest b ∨ G.schreibt b) := by
  rcases h with hrf | hmo | hrb
  · exact ⟨Or.inr (hw.rf_schreibt _ _ hrf), Or.inl (hw.rf_liest _ _ hrf)⟩
  · exact ⟨Or.inr (hw.mo_schreibt _ _ hmo).1, Or.inr (hw.mo_schreibt _ _ hmo).2⟩
  · exact ⟨Or.inl (hw.rf_liest _ _ hrb.choose_spec.1), Or.inr (rb_schreibt hw hrb)⟩

/-- An extended-coherence path touches only accesses. -/
theorem eco_zugriff (hw : G.Wohlgeformt) {a b : E} (h : G.eco a b) :
    (G.liest a ∨ G.schreibt a) ∧ (G.liest b ∨ G.schreibt b) := by
  induction h with
  | single hstep => exact ecoSchritt_zugriff hw hstep
  | tail _ hstep ih => exact ⟨ih.1, (ecoSchritt_zugriff hw hstep).2⟩

/-- A release sequence is an internal-visibility path (possibly of length zero). -/
theorem Rs_intern (L : LowerAArch64 G H Z ab) (hw : G.Wohlgeformt) {w x : E} (h : G.Rs w x) :
    Relation.ReflTransGen H.a64internSchritt (ab w) (ab x) := by
  induction h with
  | selbst _ _ => exact Relation.ReflTransGen.refl
  | po _ hpo _ ho _ =>
      exact Relation.ReflTransGen.single (Or.inl ⟨(L.einbettung.po _ _).1 hpo, by
        rw [L.ort, L.ort]
        exact ho.symm⟩)
  | rmw _ hrf _ ih =>
      exact Relation.ReflTransGen.tail ih (Or.inr (Or.inr ((L.einbettung.rf _ _).1 hrf)))

/-- **Coherence for a synchronisation whose endpoints are accesses.** The release sequence and the
    reads-from edge are internal-visibility steps; with the coherence path back they close an
    internal-visibility cycle. -/
theorem kohaerent_von_sw_direkt (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hw : G.Wohlgeformt) {a b : E} (hsw : G.sw a b) (heco : G.eco b a) : False := by
  have hnza : ¬ G.istZaun a := zugriff_nicht_zaun (eco_zugriff hw heco).2
  have hnzb : ¬ G.istZaun b := zugriff_nicht_zaun (eco_zugriff hw heco).1
  obtain ⟨w, x, r, hkopf, hrs, hrf, _, _, hschwanz⟩ := hsw
  have hwa : a = w := by
    rcases hkopf with ⟨h, _, _⟩ | ⟨hzaun, _, _⟩
    · exact h
    · exact False.elim (hnza hzaun.1)
  have hrb : r = b := by
    rcases hschwanz with ⟨h, _, _⟩ | ⟨_, _, _, hzaun⟩
    · exact h
    · exact False.elim (hnzb hzaun.1)
  subst w
  subst r
  have hrsint : Relation.ReflTransGen H.a64internSchritt (ab a) (ab x) := L.Rs_intern hw hrs
  have hrfint : H.a64internSchritt (ab x) (ab b) := Or.inr (Or.inr ((L.einbettung.rf x b).1 hrf))
  have hab : Relation.TransGen H.a64internSchritt (ab a) (ab b) := by
    rcases Relation.ReflTransGen.cases_head hrsint with heq | ⟨y, hy, hrest⟩
    · rw [← heq] at hrfint
      exact Relation.TransGen.single hrfint
    · exact Relation.TransGen.head' hy (hrest.tail hrfint)
  exact hk.intern (ab a) (Relation.TransGen.trans hab (L.eco_intern heco))

/-- A program-order cycle is impossible. -/
theorem hb_po_zyklus_falsch (hw : G.Wohlgeformt) {a : E} (h : Relation.TransGen G.po a a) : False :=
  hw.po_irrefl a (transGen_von_trans hw.po_trans h)

/-- A synchronisation cannot connect an access to itself: its release sequence and its reads-from
    edge would form an internal-visibility cycle. -/
theorem sw_zugriff_irrefl (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    {a : E} (hza : G.liest a ∨ G.schreibt a) (hsw : G.sw a a) : False := by
  have hnza : ¬ G.istZaun a := zugriff_nicht_zaun hza
  obtain ⟨w, x, r, hkopf, hrs, hrf, _, _, hschwanz⟩ := hsw
  have hwa : a = w := by
    rcases hkopf with ⟨h, _, _⟩ | ⟨hzaun, _, _⟩
    · exact h
    · exact False.elim (hnza hzaun.1)
  have hra : r = a := by
    rcases hschwanz with ⟨h, _, _⟩ | ⟨_, _, _, hzaun⟩
    · exact h
    · exact False.elim (hnza hzaun.1)
  subst w
  subst r
  have hrsint : Relation.ReflTransGen H.a64internSchritt (ab a) (ab x) :=
    L.Rs_intern (L.wf hk) hrs
  have hrfint : H.a64internSchritt (ab x) (ab a) := Or.inr (Or.inr ((L.einbettung.rf x a).1 hrf))
  have hab : Relation.TransGen H.a64internSchritt (ab a) (ab a) := by
    rcases Relation.ReflTransGen.cases_head hrsint with heq | ⟨y, hy, hrest⟩
    · rw [← heq] at hrfint
      exact Relation.TransGen.single hrfint
    · exact Relation.TransGen.head' hy (hrest.tail hrfint)
  exact hk.intern (ab a) hab

/-- An `seq_cst` event has at least release/acquire strength. -/
theorem sc_stark {a : E} (h : G.sc a) : (G.modus a).stark := by
  unfold Graph.sc at h
  rw [h]
  trivial

/-- Program order between two `seq_cst` accesses is observed-by: the earlier one is an LDAR or
    the later one is an STLR, and both clauses of `a64bob` apply. -/
theorem po_sc_in_ob (L : LowerAArch64 G H Z ab) {a b : E} (ha : G.sc a) (hb : G.sc b)
    (hla : G.liest a ∨ G.schreibt a) (hlb : G.liest b ∨ G.schreibt b) (hpo : G.po a b) :
    H.a64ob Z (ab a) (ab b) := by
  rcases hla with hla | hsa
  · exact a64ob_von_schritt (a64bob_von_akquire ⟨L.akq a hla (sc_stark ha),
      (L.einbettung.po a b).1 hpo⟩)
  · rcases hlb with hlb | hsb
    · exact a64ob_von_schritt (a64bob_von_ar ⟨L.frg a hsa (sc_stark ha),
        (L.einbettung.po a b).1 hpo, L.akq b hlb (sc_stark hb)⟩)
    · exact a64ob_von_schritt (a64bob_von_freigabe ⟨(L.einbettung.po a b).1 hpo,
        L.frg b hsb (sc_stark hb)⟩)

/-- **The correctness theorem.** An AArch64-consistent target satisfying the remaining ordering
    obligations has an RC11-consistent source: no behaviour of the target is outside the source.
    No-thin-air is already carried by the mapping alone. -/
theorem konsistent_von_ob (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hhb : ∀ a b, G.hb a b → H.a64ob Z (ab a) (ab b))
    (heco : ∀ a b, G.eco a b → H.a64ob Z (ab a) (ab b))
    (hpsc : ∀ a b, G.psc a b → H.a64ob Z (ab a) (ab b)) : G.Konsistent where
  wf := L.wf hk
  hb_irrefl := hb_irrefl_von_ob hk hhb
  kohaerent := kohaerent_von_ob hk hhb heco
  atomar := L.atomar hk
  psc := psc_von_ob hk hpsc
  ohneLB := L.ohneLB_aus_abbildung hk
  liest_vorher := L.liest_vorher hk

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
