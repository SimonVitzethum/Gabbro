module

public import Core.Sicherheit.Base.Den.Outcome

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The selected tag and payload of a variant expression. This is pure expression evaluation; it
    mentions no configuration and no step. -/
def denVariantSelection {scope : Scope} {name : List Char} {labels : List Identifier}
    {payloads : List (Option (Ty .value))} (env : Umgebung scope)
    (value : Expr scope (variantValueType name labels payloads)) : Nat × Option DenValue :=
  let packed : Wert (variantLayout (variantCasesOf value)) := by
    simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env)
  variantCase (variantCasesOf value) packed

/-- The fixed data of a range loop: its body binding, its index type bounds, its endpoints and the
    proofs that keep the running index inside that type. -/
structure RangeBounds where
  binding : Binding
  rlo : Int
  rhi : Int
  start : Int
  stop : Int
  typeEq : binding.type = .int rlo rhi
  startLower : rlo ≤ start
  stopUpper : stop ≤ rhi

/-- Compute the range data of one loop entry from its endpoint expressions. -/
def denRangeBounds (name : Identifier) {scope : Scope} (env : Umgebung scope)
    (lo : Expr scope (.int low lowHi)) (hi : Expr scope (.int highLo high)) : RangeBounds :=
  let loTy := exprType lo
  let hiTy := exprType hi
  let a := min (intLo loTy) (intHi hiTy)
  let b := max (intHi hiTy) (intLo loTy)
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact le_trans (min_le_right _ _) (le_max_left _ _)
  { binding := rangeBinding name a b
    rlo := a
    rhi := b
    start := (lo.wert env).wert
    stop := (hi.wert env).wert
    typeEq := by
      dsimp only [rangeBinding, rangeType]
      rw [min_eq_left hab, max_eq_right hab]
    startLower := by
      dsimp only [a]
      exact le_trans (min_le_left _ _) (by simpa only [loTy, exprType, intLo] using (lo.wert env).unten)
    stopUpper := by
      dsimp only [b]
      exact le_trans (by simpa only [hiTy, exprType, intHi] using (hi.wert env).oben) (le_max_left _ _) }

/-- Whether an abrupt outcome is a break matching the label of an enclosing unbounded loop. -/
def denBreakMatches (label : Option Identifier) {result : Option (Ty .value)} {scope : Scope} :
    Outcome result scope → Bool
  | .broke found _ => match label with
      | some written => found.val == written.val
      | none => false
  | _ => false

/-- The value of a void call result: a callee that returns a value discards it and resumes the
    caller, an abrupt result unwinds through the call. -/
inductive VoidCallResult {calleeResult callerResult : Option (Ty .value)} {scope callee : Scope}
    (callerEnv : Umgebung scope) : Outcome calleeResult callee → Outcome callerResult scope → Prop where
  | normal (envCallee : Umgebung callee) : VoidCallResult callerEnv (.normal envCallee) (.normal callerEnv)
  | returned (value : Option DenValue) : VoidCallResult callerEnv (.returned value) (.normal callerEnv)
  | broke (label : Identifier) (pack : EnvPack) : VoidCallResult callerEnv (.broke label pack) (.broke label pack)
  | error (kind : Abschluss) : VoidCallResult callerEnv (.error kind) (.error kind)

/-- The value of a binding call: a fitting returned value is installed in the caller, a missing or
    ill-typed value is an error, and an abrupt result unwinds through the call. -/
inductive BindCallResult {calleeResult callerResult : Option (Ty .value)} {scope callee : Scope}
    (callerEnv : Umgebung scope) (binding : Binding) :
    Outcome calleeResult callee → Outcome callerResult (binding :: scope) → Prop where
  | returned (value : DenValue) (eq : value.1 = binding.type) :
      BindCallResult callerEnv binding (.returned (some value))
        (.normal (Umgebung.erweitere callerEnv binding (cast (congrArg Wert eq) value.2)))
  | returnedNone : BindCallResult callerEnv binding (.returned none) (.error .ungueltigerWert)
  | returnedWrong (value : DenValue) (eq : value.1 ≠ binding.type) :
      BindCallResult callerEnv binding (.returned (some value)) (.error .ungueltigerWert)
  | fellThrough (envCallee : Umgebung callee) :
      BindCallResult callerEnv binding (.normal envCallee) (.error .ungueltigerWert)
  | broke (label : Identifier) (pack : EnvPack) :
      BindCallResult callerEnv binding (.broke label pack) (.broke label pack)
  | error (kind : Abschluss) : BindCallResult callerEnv binding (.error kind) (.error kind)


end Gabbro.Core.Base.Den

end
