/-
  File:      Core/Trusted/Proofs/K3/M1/Prob/ProbA/Priv/PrivHist2Base.lean
  Subject:   Address facts at the stop instruction of `p_priv`, used by `PrivHist2.lean`.
-/
module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHist

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-- The address after the stop instruction at `p_priv` is `35` only there. -/
theorem priv_pc_eq_29_of_stop {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i) (his : i = .stop) :
    (u.ctl 0).pc = pPrivD.length + 25 := by
  have hi2 : (elaborateText p_priv).instr (u.ctl 0).pc = some .stop := by
    rw [← his]
    exact hi
  have hc := priv_instr_cases _ _ hi2
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | exact h1 | cases h2

/-- At every address below `35` the instruction at `p_priv` is not the stop. -/
theorem priv_stop_of_pc29 {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i)
    (hpc : (u.ctl 0).pc = pPrivD.length + 25) : i = .stop := by
  have hc := priv_instr_cases _ _ hi
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | exact h2 | omega

end Gabbro.Core.Goal.M1
