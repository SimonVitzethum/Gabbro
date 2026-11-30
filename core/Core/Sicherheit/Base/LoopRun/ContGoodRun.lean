module

public import Core.Sicherheit.Base.LoopRun.ContGoodStep

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Run-level preservation from the continuation-indexed invariant. The step-level obligation is
    stated as `BaseStepGoodAussage` and remains open: the loop-body, block-statement and call cases
    need the structural loop-body verification condition to be supplied by the checked bundle. -/

/-- Every deterministic step preserves the continuation-indexed invariant. -/
def BaseStepGoodAussage : Prop :=
  ∀ (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction) {c target : BaseConfig},
    ConfigGood invs functions c → BaseStep c target → ConfigGood invs functions target

/-- Run-level preservation of the active-loop invariant from a good start configuration. -/
def ActiveLoopsInvRunAussage : Prop :=
  ∀ (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction) {c target : BaseConfig},
    BaseStepGoodAussage invs functions →
    ConfigGood invs functions c → BaseSteps c target → ActiveLoopsInv invs target

theorem activeLoopsInv_run : ActiveLoopsInvRunAussage := by
  intro invs functions hstep hgood run
  induction run with
  | refl => exact activeLoopsInv_of_configGood hgood
  | tail step rest ih =>
      exact ih (hstep (hgood) step)

end Gabbro.Core.Base.Impl

end
