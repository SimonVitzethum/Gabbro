/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Kohaerenz.lean
  Subject:   LOWERING PROOF, PART (a): the shape of the source graph and the two atomicity clauses
             of RC11 are carried back from an AArch64-consistent target. These three obligations
             of `Konsistent` need only that `rf` and `mo` are unchanged and that an update stays
             an update; no ordering relation is involved.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Abbildung

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

namespace LowerAArch64

/-- The shape of the source graph is the shape of the target restricted to source events. -/
theorem wf (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z) : G.Wohlgeformt :=
  L.einbettung.wf hk.wf

/-- No write sits strictly between the write an update reads and the update: the target clause
    is the same clause pulled back along the embedding. -/
theorem atomar (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z) :
    ∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u := by
  intro w u w' hrf hu hmo hmo'
  exact hk.atomar ((L.einbettung.rf w u).1 hrf) ((L.einbettung.istRmw u).1 hu)
    ((L.einbettung.mo w w').1 hmo) ((L.einbettung.mo w' u).1 hmo')

/-- The write an update reads precedes the update in modification order. -/
theorem liest_vorher (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z) :
    ∀ w u, G.rf w u → G.istRmw u → G.mo w u := by
  intro w u hrf hu
  have h := hk.liest_vorher ((L.einbettung.rf w u).1 hrf) ((L.einbettung.istRmw u).1 hu)
  exact (L.einbettung.mo w u).2 h

/-- Completeness survives the lowering: a source read has a source write in the target, and the
    embedding reflects it back to the source. -/
theorem vollstaendig (L : LowerAArch64 G H Z ab) (hv : H.Vollstaendig) : G.Vollstaendig := by
  intro r hr
  obtain ⟨w, hw⟩ := hv (ab r) ((L.liest r).2 hr)
  exact ⟨w, (L.einbettung.rf w r).2 hw⟩

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
