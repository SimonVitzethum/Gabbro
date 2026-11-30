module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A continuation carries no break mark at any label. This is the premise a `broke` outcome needs
    when the target normalises it to an overflow error: below such a continuation the machine's
    break search cannot find a mark and therefore halts. -/
def frameIsBreakMark {outer inner : Scope} : BFrame outer inner → Bool
  | .breakMark _ _ => true
  | _ => false

inductive HasNoBreakMark : {scope : Scope} → BCont scope → Prop where
  | nil : HasNoBreakMark BCont.nil
  | skip {outer inner : Scope} (frame : BFrame outer inner)
      (notMark : frameIsBreakMark frame = false)
      {rest : BCont outer} (tail : HasNoBreakMark rest) :
      HasNoBreakMark (BCont.cons frame rest)

/-- A continuation without break marks has no mark for any particular label. -/
theorem seekBreak_eq_none_of_hasNoBreakMark {scope : Scope} (label : Identifier)
    (functions : List BFunction) {rest : BCont scope} (noMark : HasNoBreakMark rest) :
    seekBreak label functions rest = none := by
  induction noMark with
  | nil => rfl
  | skip frame notMark tail ih =>
      cases frame with
      | breakMark found loopEnv =>
          simp only [frameIsBreakMark] at notMark
          cases notMark
      | block current => simpa only [seekBreak] using ih
      | braced bindings identity => simpa only [seekBreak] using ih
      | loop condition measure body remaining => simpa only [seekBreak] using ih
      | forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
          simpa only [seekBreak] using ih
      | foreverLoop body => simpa only [seekBreak] using ih
      | callReturnVoid callerEnv callerRest => simpa only [seekBreak] using ih
      | callReturnBind callerEnv binding restBlock outerRest => simpa only [seekBreak] using ih

end Gabbro.Core.Base.Den

end
