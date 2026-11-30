/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/KohaerenzRest.lean
  Subject:   REMAINING COHERENCE CASES of the RC11-to-AArch64 lowering without ordering hypotheses.
             The context clause of the mapping closes the case where the two endpoints of the
             coherence cycle share a declared context: the endpoints are then program-ordered, so
             the cycle is either a program-order/coherence cycle (the row's internal axiom) or an
             happens-before loop (no-thin-air, already carried by the fake control dependency).
             The cross-context case is named precisely at the end of the file.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Ob

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

namespace LowerAArch64

/-- **Coherence when the endpoints share a context.** The mapping's `gleich_po` clause leaves three
    possibilities. An equal pair closes an internal-visibility loop through `eco`; a program-order
    pair closes one through `po|loc` and `eco`; the opposite program-order pair closes an
    `hb` loop, which the mapping's no-thin-air clause already forbids. -/
theorem kohaerent_intern_kontext (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    {a b : E} (hg : Z.gleich (ab a) (ab b)) (hh : G.hb a b) (he : G.eco b a) : False := by
  have hw : G.Wohlgeformt := L.wf hk
  rcases L.gleich_po a b hg with heq | hpo | hpo
  · subst b
    exact hk.intern (ab a) (L.eco_intern he)
  · exact L.kohaerent_von_po hk hw hpo he
  · have hhb : G.hb b a := G.hb_von_po hpo
    exact (L.hb_irrefl_aus_abbildung hk a) (G.hb_trans hh hhb)

/-- **The same-context coherence statement**, with no ordering hypothesis. -/
def lowerAArch64KohaerenzInternAussage : Prop :=
  ∀ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert)
    (Z : a64Zusatz F) (ab : E → F),
    LowerAArch64 G H Z ab → H.a64AArch64Konsistent Z →
    ∀ a b, Z.gleich (ab a) (ab b) → G.hb a b → ¬ G.eco b a

theorem lowerAArch64_kohaerenz_intern : lowerAArch64KohaerenzInternAussage := by
  intro E F Ort Wert G H Z ab L hk a b hg hh he
  exact L.kohaerent_intern_kontext hk hg hh he

end LowerAArch64

end Graph

end Gabbro.Core.Speicher

/-
  OPEN STEP (cross-context coherence, needed for `lowerAArch64_korrekt` without its `hhb`/`heco`
  premises). With `¬ Z.gleich (ab a) (ab b)` the endpoints of the cycle lie in different contexts,
  so the `hb` path contains a synchronisation. For a fence-free source each maximal `po` segment of
  that path runs into a release head (`po ; [L]`) or out of an acquire tail (`[A] ; po`), and a
  synchronisation between accesses is either `rfe` (external) or `po ; [L] ; [A]` (internal); hence
  every step of `hb` is `a64ob`, while `eco` is an `a64internSchritt` path. The missing lemma is the
  contraction of the resulting mixed cycle:

    theorem kohaerent_kontext_quer (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
      (hf : G.OhneZaun) {a b : E} (hne : ¬ Z.gleich (ab a) (ab b))
      (hh : G.hb a b) (he : G.eco b a) : False

  Case split to prove it: carry `hb` into `a64ob` by grouping consecutive `po` steps into their
  maximal segment (a segment into a release closes by `a64bob_von_freigabe`, one out of an acquire
  by `a64bob_von_akquire`); carry each `eco` step into `a64internSchritt`. Then, for a same-location
  `po` step between two `a64ob` segments of the cycle, either its source is acquire or its target is
  release, so the segment itself is `a64ob` and the cycle closes in `a64ob`; or both endpoints are
  plain accesses of one location, in which case the neighbouring `a64ob` segments are observed-by
  steps (hence internal-visibility steps as well), the whole cycle is `a64internSchritt`, and the
  row's `intern` axiom closes it. No counterexample to the cheap mapping (standard instructions
  plus the fake relaxed-load/control dependency) has been found.
 -/
