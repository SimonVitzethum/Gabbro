module

public import Core.Trusted.Proofs.K3.SRe.Forward
public import Core.Trusted.Proofs.K3.SRe.Backward

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `SRealises` for the test model `M0` (assignment K3-SRE): the only accepted program is
  `p0`, its image on S has no atomic store and no annotation, its runs on S are explained
  by runs of A (`forward_p0`) and its runs of A answered only where asked are done on S
  under the concrete host (`backward_p0`).
-/

/-- Program `p` runs on S as it is meant to, for the model `M0`: every accepted program
    (only `p0`) realises on S. -/
theorem k3_sRealises : ∀ p, M0.accepts p = true → M0.SRealises p := by
  intro p hp
  have hp0 : p = p0 := (m0_accepts_iff p).mp hp
  subst hp0
  refine ⟨?_, ?_, ?_⟩
  · intro os hw tr s hos hhw hrun hkeep
    exact forward_p0 hos hhw hrun hkeep
  · intro h es u hrows hreach hAns _ _ _ hw hhw _ _ _ hcrash hfaults hcpuW _
    exact backward_p0 hrows hreach hAns hhw hcrash hfaults hcpuW
  · intro _ os hw tr s _ _ _ i st k rip o r _ hcode hann
    rcases p0_simage_code_cases rip (.store o r) hcode with
      (⟨-, hc⟩ | ⟨-, hc⟩ | ⟨-, hc⟩ | ⟨-, hc⟩ | ⟨-, hc⟩ | ⟨-, hc⟩ | ⟨-, hc⟩ |
      ⟨-, hc⟩) <;> cases hc

end Gabbro.Core.Goal
