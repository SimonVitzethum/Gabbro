module

public import Core.Sicherheit.Base.Impl.Reachable
public import Core.Sicherheit.Base.Impl.Run

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Local step only. This module records the single-step shape of `ActiveLoopsInv`; it is not the
    run-level preservation guarantee. Its last premise is the invariant of every loop frame the
    successor exposes at the head, which in the body-exit case is the very assertion to be proved.
    `ActiveLoopsRun` replaces that premise with the written `LoopVC` induction step over a body run
    and names the remaining bridge. -/

/-- Local step obligation only, not a standalone preservation theorem: the last premise is the
    invariant of any loop frame the successor exposes at its head. A loop frame is exposed at the
    head by popping the braced frame of its body; there that premise is the claim itself, so this
    obligation does not establish preservation on its own. -/
def ActiveLoopsInvStepAussage : Prop :=
  ∀ (invs : (l : LoopSite) → LoopInv l) {c next : BaseConfig},
    BaseStep c next →
    ActiveLoopsInv invs c →
    (∀ {result : Option (Ty .value)} (condition : Expr next.scope .bool)
        (measure : Measure next.scope) (body : BBraced result next.scope) (remaining : Nat)
        (outer : BCont next.scope),
      next.rest = BCont.cons (BFrame.loop condition measure body remaining) outer →
      invs (.while condition measure body) next.env) →
    ActiveLoopsInv invs next

theorem activeLoopsInv_step : ActiveLoopsInvStepAussage := by
  intro invs c next _step _hinv exposed
  cases hrest : next.rest with
  | nil =>
      simp only [ActiveLoopsInv, hrest]
  | cons frame outer =>
      cases frame with
      | loop condition measure body remaining =>
          simp only [ActiveLoopsInv, hrest]
          exact ⟨trivial, by
            simpa only [transportEnv] using
              exposed (result := _) condition measure body remaining outer hrest⟩
      | forLoop binding rlo rhi start stop currentValue typeEq startLower stopUpper fromStart body =>
          simp only [ActiveLoopsInv, hrest]
      | foreverLoop body =>
          simp only [ActiveLoopsInv, hrest]
      | breakMark label loopEnv =>
          simp only [ActiveLoopsInv, hrest]
      | callReturnVoid callerEnv callerRest =>
          simp only [ActiveLoopsInv, hrest]
      | callReturnBind callerEnv binding rest outerRest =>
          simp only [ActiveLoopsInv, hrest]
      | block currentBlock =>
          simp only [ActiveLoopsInv, hrest]
      | braced bindings identity =>
          simp only [ActiveLoopsInv, hrest]

end Gabbro.Core.Base.Impl

end
