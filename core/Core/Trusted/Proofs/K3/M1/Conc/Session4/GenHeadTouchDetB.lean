module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenHeadTickTouchB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  Determinacy of the touch event at the coupling bound for the generalised
  session body over B (`thread_head_touch_det_sessGen`, the touch case of
  `head_det` in `F1/FamB3`): two coupled threads whose next events are both
  touches produce the same touch, since the ins, touches and timing states
  agree whenever their phases are related.
-/

/-- Two coupled threads producing touches at the bound produce the same
    touch. -/
theorem thread_head_touch_det_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {hw : Hw} (hc : hw.cpuFaults = false)
    {z z' : Execution} {N : Nat}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) (hDom' : ∀ i d, z'.DomainAt 0 i d → d = 0)
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    (hNoRecv' : ∀ j c m, z'.event j ≠ some (.recv c m))
    (hEv : ∀ i, i < N → z.event i = z'.event i)
    {t t2 : TCtl} {eh eh' : List (Nat × Ev)} {cell cell' w w' : Nat}
    (h1 : Thread z (M.code txt) hw 0 t eh) (h2 : Thread z' (M.code txt) hw 0 t2 eh')
    (ht : SessGenBInvD outFirst hw t) (ht2 : SessGenBInvD outFirst hw t2)
    (hrel : SessGenBRel t t2)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1))
    (hpair' : eh'.Pairwise (fun p q => p.1 < q.1))
    (hmin : ∀ p ∈ eh, N ≤ p.1) (hmin' : ∀ p ∈ eh', N ≤ p.1)
    (hmem : (N, .touch 0 cell w) ∈ eh) (hmem' : (N, .touch 0 cell' w') ∈ eh') :
    cell = cell' ∧ w = w' := by
  have hf1 := thread_head_touch_sessGen F hc hDom hNoRecv h1 ht hpair hmin hmem
  have hf2 := thread_head_touch_sessGen F hc hDom' hNoRecv' h2 ht2 hpair' hmin' hmem'
  rcases hf1 with ⟨hcell1, hw1, hph1, hf1⟩ | ⟨hcell1, hw1, hph1⟩ | ⟨hcell1, hw1, hph1⟩ |
    ⟨hcell1, hw1, hph1, hf1⟩ | ⟨hcell1, hw1, hph1⟩ | ⟨hcell1, hw1, hph1⟩
  · rcases hf2 with ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩ | ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩
    · exact ⟨by rw [hcell1, hcell2],
        by rw [hw1, hw2, uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]⟩
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · rw [hf1] at hf2
      cases hf2
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
  · rcases hf2 with ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩ | ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · exact ⟨by rw [hcell1, hcell2],
        by rw [hw1, hw2, uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]⟩
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
  · rcases hf2 with ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩ | ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · exact ⟨by rw [hcell1, hcell2],
        by rw [hw1, hw2, uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]⟩
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
  · rcases hf2 with ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩ | ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩
    · rw [hf1] at hf2
      cases hf2
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · exact ⟨by rw [hcell1, hcell2],
        by rw [hw1, hw2, uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]⟩
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
  · rcases hf2 with ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩ | ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · exact ⟨by rw [hcell1, hcell2],
        by rw [hw1, hw2, uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]⟩
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
  · rcases hf2 with ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩ | ⟨hcell2, hw2, hph2, hf2⟩ | ⟨hcell2, hw2, hph2⟩ |
      ⟨hcell2, hw2, hph2⟩
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · exact ⟨by rw [hcell1, hcell2],
        by rw [hw1, hw2, uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]⟩

end Gabbro.Core.Goal.M1.Session4
