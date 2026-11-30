/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Ob.lean
  Subject:   INTERNAL-VISIBILITY CARRIAGE of source synchronisation. Every synchronisation whose
             two endpoints are memory accesses has the classic shape, and its release sequence and
             reads-from edge are internal-visibility steps of the target. Hence a chain whose steps
             are coherence steps, same-location program order and such synchronisations is an
             internal-visibility path; one closing with a coherence path back gives RC11 coherence.
             The case of a cross-location program-order segment is the remaining step for the
             unconditional theorem and is named at the end of this file.
  -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Hb

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

namespace LowerAArch64

/-- A synchronisation between two memory accesses is the classic release/acquire shape: a fence
    head would make the left endpoint a fence, a fence tail the right endpoint one. -/
theorem sw_klassisch_zugriff {a b : E} (ha : G.liest a ∨ G.schreibt a)
    (hb : G.liest b ∨ G.schreibt b) (h : G.sw a b) :
    G.schreibt a ∧ (G.modus a).stark ∧ G.liest b ∧ (G.modus b).stark ∧
      ∃ x, G.Rs a x ∧ G.rf x b := by
  exact sw_klassisch (zugriff_nicht_zaun ha) (zugriff_nicht_zaun hb) h

/-- A synchronisation between two memory accesses is an internal-visibility path: its release
    sequence and its reads-from edge are both internal steps. -/
theorem sw_intern_zugriff (L : LowerAArch64 G H Z ab) (hw : G.Wohlgeformt) {a b : E}
    (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b) (h : G.sw a b) :
    Relation.TransGen H.a64internSchritt (ab a) (ab b) := by
  obtain ⟨_, _, _, _, x, hrs, hrf⟩ := sw_klassisch_zugriff ha hb h
  have hrsint : Relation.ReflTransGen H.a64internSchritt (ab a) (ab x) := L.Rs_intern hw hrs
  have hrfint : H.a64internSchritt (ab x) (ab b) := Or.inr (Or.inr ((L.einbettung.rf x b).1 hrf))
  rcases Relation.ReflTransGen.cases_head hrsint with heq | ⟨y, hy, hrest⟩
  · rw [← heq] at hrfint
    exact Relation.TransGen.single hrfint
  · exact Relation.TransGen.head' hy (hrest.tail hrfint)

/-- A chain whose steps are coherence steps, same-location program order and synchronisations
    between memory accesses. -/
inductive InternKette (G : Graph E Ort Wert) : E → E → Prop where
  | eco {a b : E} (h : G.ecoSchritt a b) : InternKette G a b
  | poloc {a b : E} (h : G.po a b) (ho : G.ort a = G.ort b) : InternKette G a b
  | sw {a b : E} (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b)
      (h : G.sw a b) : InternKette G a b

/-- Every `InternKette` path is an internal-visibility path of the target. -/
theorem internKette_intern (L : LowerAArch64 G H Z ab) (hw : G.Wohlgeformt) {a b : E}
    (h : InternKette G a b) : Relation.TransGen H.a64internSchritt (ab a) (ab b) := by
  induction h with
  | eco hst => exact Relation.TransGen.single (L.eco_schritt_intern hst)
  | poloc hpo ho =>
      exact Relation.TransGen.single (Or.inl ⟨(L.einbettung.po _ _).1 hpo, by
        rw [L.ort, L.ort, ho]⟩)
  | sw ha hb hsw => exact L.sw_intern_zugriff hw ha hb hsw

/-- Coherence for an internal-visibility path: the path back through `eco` closes an
    internal-visibility cycle, which the row forbids. -/
theorem kohaerent_von_intern (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    {a b : E} (hintern : Relation.TransGen H.a64internSchritt (ab a) (ab b))
    (heco : G.eco b a) : False := by
  exact hk.intern (ab b) (Relation.TransGen.trans (L.eco_intern heco) hintern)

/-- Every `InternKette` path of positive length is an internal-visibility path. -/
theorem internKette_pfad (L : LowerAArch64 G H Z ab) (hw : G.Wohlgeformt) {a b : E}
    (h : Relation.TransGen (InternKette G) a b) :
    Relation.TransGen H.a64internSchritt (ab a) (ab b) := by
  induction h with
  | single hst => exact L.internKette_intern hw hst
  | tail _ hst ih => exact Relation.TransGen.trans ih (L.internKette_intern hw hst)

/-- **Coherence for a chain of coherence steps, same-location program order and synchronisations.**
    The chain is internal and the coherence path back closes an internal-visibility cycle. -/
theorem kohaerent_von_intern_kette (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hw : G.Wohlgeformt) {a b : E} (h : Relation.TransGen (InternKette G) a b)
    (heco : G.eco b a) : False := by
  exact L.kohaerent_von_intern hk (L.internKette_pfad hw h) heco

end LowerAArch64

end Graph

end Gabbro.Core.Speicher

/-
  OPEN STEP (unconditional coherence, needed for `lowerAArch64_korrekt`): show

    theorem kohaerent_von_sw (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
      (hw : G.Wohlgeformt) {a b : E} (h : G.hb a b) (heco : G.eco b a) : False

  `hb_oder_po_oder_sw` reduces the case `po a b` to `kohaerent_von_po` and an `InternKette`
  path to `kohaerent_von_intern_kette`. What is missing is a `hb` step whose `po` segment crosses
  two different locations. Such a segment is not an internal-visibility step; it must be carried
  into `a64ob` using the mapping's release/acquire/fence/branch clauses, and the resulting mixed
  `ob`/internal cycle must be contracted at the internal segments. The contraction lemma to prove
  is: for a same-location program-order segment `u po v` between two `a64ob` segments, either the
  segment is itself ordered by `a64bob` (when it begins at an acquire or ends at a release), or the
  two endpoints are plain accesses of one location and the rest of the cycle closes in
  `a64internSchritt`. A counterexample to the mapping has not been found: every `sw` between
  memory accesses is internal (lemma above), so the only non-internal edges are cross-location
  program-order segments.
-/
