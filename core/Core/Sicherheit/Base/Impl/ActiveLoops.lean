module

public import Core.Sicherheit.Base.Impl.Reachable
public import Core.Sicherheit.Base.Impl.Run

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! A step preserves the written invariant of a loop frame it exposes at the head. The invariant of
    a frame already at the head is carried by the step; the locally discharged cases are loop entry,
    iteration and the exposure after a labelled break or an exit. Popping the braced body of a loop
    exposes its frame again; the invariant at that point is the induction step of the written loop
    condition over a full iteration and is supplied as a named premise. -/

/-- The step preservation obligation for the written invariant of active loops. The last premise is
    the invariant of any loop frame the successor exposes at its head; for a frame reached by entry
    it is discharged by `InvEntry`, for a frame reached by iteration by the induction step of
    `LoopVC`, and for a frame reached by a labelled break or an exit by the invariant recorded at
    the corresponding mark. -/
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
