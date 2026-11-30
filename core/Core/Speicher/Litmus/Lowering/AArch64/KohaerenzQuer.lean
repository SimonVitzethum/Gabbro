/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/KohaerenzQuer.lean
  Subject:   CROSS-CONTEXT COHERENCE of the RC11-to-AArch64 lowering: the contraction of the
             mixed ordered-before / internal-visibility cycle. Foundational steps: observed-by
             steps are internal; program order between two writes of one location is
             modification order; a release sequence carries a release head to an ordered-before
             endpoint; a fence-free synchronisation is ordered-before or internal.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Ob

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

namespace LowerAArch64

/-- Every observed-by step is an internal-visibility step of the target. -/
theorem obs_intern {x y : F} (h : H.a64obs Z x y) : H.a64internSchritt x y := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h.1)
  · exact Or.inr (Or.inl (Or.inl h.1))
  · exact Or.inr (Or.inl (Or.inr h.1))

/-- Program order between two writes of one location is modification order: the opposite
    modification order would close an internal-visibility cycle with the same-location program
    order. -/
theorem po_mo (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    {a b : E} (hpo : G.po a b) (hwa : G.schreibt a) (hwb : G.schreibt b)
    (ho : G.ort a = G.ort b) : G.mo a b := by
  have hw : G.Wohlgeformt := L.wf hk
  have hne : a ≠ b := by
    intro he
    subst b
    exact hw.po_irrefl a hpo
  rcases hw.mo_total a b hwa hwb ho hne with h | h
  · exact h
  · exfalso
    have hpoloc : H.a64poLoc (ab a) (ab b) := by
      refine ⟨(L.einbettung.po a b).1 hpo, ?_⟩
      rw [L.ort, L.ort, ho]
    have hca : H.a64ca (ab b) (ab a) := Or.inr ((L.einbettung.mo b a).1 h)
    exact hk.intern (ab a) (Relation.TransGen.trans
      (.single (Or.inl hpoloc)) (.single (Or.inr (Or.inl hca))))

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
