module

public import Core.Trusted.Proofs.AB.Agree.Labels

/-
  A and B agree on the shrinking of rights: a handle a context of A protects is one it holds, as B reads
  holding, with the rights shrinking.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Every protect of the reading of a run of A protects a handle its context holds there, shrinking its
    rights. -/
theorem agree_rightsShrink {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    RightsShrink (readX dom dR run) := by
  intro i c h r he
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have hs := allSteps_at hR.guar.memorySafe hk
  have hrs := allSteps_at hR.guar.rightsOnlyShrink hk
  have ho := allSteps_at hR.origin hk
  generalize hr : run[i] = st at hstep hs hrs ho
  cases st with
  | protect c' via rights =>
    cases hstep
    have hend : ((State.empty dom dR).after (run.take i)).ended c = false := by
      rcases ho with ⟨c0, _, hend, _, hc, _⟩ | ho | ⟨hT, _⟩
      · have : c = c0 := hc
        rw [this]
        exact hend
      · exact ho.elim
      · cases hT
    obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom i (Nat.le_of_lt hk) c via hs.1 hend
    exact ⟨toHandle via, holds_of_given hR.sw (Nat.le_refl i) he (Or.inl ⟨rfl, rfl⟩)
      (fun l _ h1 h2 _ => absurd h2 (by omega)) hg hgive hnone, rfl, rfl, hrs⟩
  | _ => cases hstep

end Gabbro.Core.AB
