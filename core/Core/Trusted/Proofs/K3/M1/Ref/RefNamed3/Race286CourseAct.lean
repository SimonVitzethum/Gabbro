module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286CourseActB

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The input agreement of the two race traces of `r286race` (NV:286): no event of
  either trace is an input, so their input views are blank and agree under the
  identity renaming.
-/

/-- The two race traces agree on their (empty) inputs under the identity renaming. -/
theorem r286raceAct_inputsAgree {M : CodeModel} :
    InputsAgree (M.decl r286race).outside (r286raceRunXA (M := M))
      (r286raceRunXB (M := M)) 0 id := by
  refine ⟨Function.injective_id, ?_⟩
  intro c vs vs' hv hv'
  obtain ⟨k, rfl⟩ := inputView_replicate r286raceActA_not_input c 0 vs hv
  obtain ⟨k', rfl⟩ := inputView_replicate r286raceActB_not_input c 0 vs' hv'
  rw [map_replicate_none]
  rcases le_total k k' with h | h
  · exact Or.inl (replicate_prefix h)
  · exact Or.inr (replicate_prefix h)

end Gabbro.Core.Goal.M1.RefNamed
