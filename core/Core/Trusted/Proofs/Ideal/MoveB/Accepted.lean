module

public import Core.Trusted.Proofs.Ideal.MoveB.Rearranged

/-
  The rearranged ideal run over B for accepted texts, out of the legs that give the guarantees and the rows every
  accepted text selects.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.IdealRun Gabbro.Core.Axiomatic

/-- **The rearranged ideal run of an accepted text over B.** Every execution of it within its declared envelope and
    without a memory fault, on hardware whose devices are coherent or whose words persist whole, has a rearrangement
    in which every unit stands in one piece and which is an execution of the text again, but for time. -/
theorem rearrangedB_accepted {M : CodeModel} (h7 : ∀ p, M.accepts p → 7 ∈ M.rowsOf p)
    (h24 : ∀ p, M.accepts p → 24 ∈ M.rowsOf p) (h30 : ∀ p, M.accepts p → 30 ∈ M.rowsOf p)
    (hf : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
      ∀ t0 (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 → ∀ x, M.execsBFrom p h t0 img ua0 x →
        WithinEnvelopeB (M.decl p) x → M.BGuaranteesOf p ((M.decl p).recoverFrom img) h x) :
    ∀ p h, M.accepts p → M.rowsHold p h → (h.dmaCoherent = true ∨ h.persistAtomic8 = true) →
      ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 → ∀ x, M.execsBFrom p h t0 img ua0 x →
        WithinEnvelopeB (M.decl p) x → (∀ i l v, x.event i ≠ some (.fault l v)) →
        ∃ (z : Execution) (L : List (Unit × Option Nat)), Placed x z L ∧
          ExecutionButTime (M.code p) h (M.decl p).outside (M.decl p).device (M.decl p).clearance (M.initDom p) t0 img
            z ∧
          Contiguous (placesB x (M.decl p).outside (durableOfText p)) L.reverse ∧
          L.filter (fun q => (placesB x (M.decl p).outside (durableOfText p)).visible q.2) =
            x.places.filter (fun q => (placesB x (M.decl p).outside (durableOfText p)).visible q.2) ∧
          ∀ c, L.filter (fun q => (placesB x (M.decl p).outside (durableOfText p)).actor q.2 == some c) =
            x.places.filter fun q => (placesB x (M.decl p).outside (durableOfText p)).actor q.2 == some c := by
  intro p h ha hh hrow t0 img ua0 ht x hx he hq
  have hc : h.cpuFaults = false := hh.1 7 (h7 p ha)
  have hu : h.noUndeclaredAccess = true := hh.1 24 (h24 p ha)
  have hr : h.noPartialReset = true := hh.1 30 (h30 p ha)
  obtain ⟨h1, -, -, -, -, h2, -, -, h4, -, -, -, h3, -⟩ := hf p h ha hh hc t0 img ua0 ht x hx he
  exact hx.1.rearranged (hx.1.ruled hu (fun i l v => h4.2.2.2.2.2.2.1 i l v) hr
    h1.temporal h1.disjoint h1.spatial h1.confined h2) h3 hq
    (fun d r => ((ht d).2.1 r).2.2.2.2.1) hrow (durableOfText p)

end Gabbro.Core.Goal
