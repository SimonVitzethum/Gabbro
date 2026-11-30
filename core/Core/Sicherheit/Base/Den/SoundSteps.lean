module

public import Core.Sicherheit.Base.Den.Start

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A return search skips a block frame. -/
theorem seekReturn_block {cScope after inner : Scope} {result : Option (Ty .value)} (slot : Option Slot)
    (env : Umgebung cScope) (functions : List BFunction)
    (block : BBlock result inner after) (rest : BCont after) {target : BaseConfig}
    (found : seekReturn slot env functions (BCont.cons (BFrame.block block) rest) = some target) :
    seekReturn slot env functions rest = some target := by
  simpa only [seekReturn] using found

/-- A break search skips a block frame. -/
theorem seekBreak_block {scope after : Scope} {result : Option (Ty .value)} (label : Identifier)
    (functions : List BFunction) (block : BBlock result after scope) (rest : BCont scope) {target : BaseConfig}
    (found : seekBreak label functions (BCont.cons (BFrame.block block) rest) = some target) :
    seekBreak label functions rest = some target := by
  simpa only [seekBreak] using found

/-- A return search skips a braced scope-exit frame. -/
theorem seekReturn_braced {cScope outer inner : Scope} (slot : Option Slot)
    (env : Umgebung cScope) (functions : List BFunction)
    (bindings : List Binding) (identity : inner = bindings ++ outer) (rest : BCont outer)
    {target : BaseConfig}
    (found : seekReturn slot env functions (BCont.cons (BFrame.braced bindings identity) rest) = some target) :
    seekReturn slot env functions rest = some target := by
  simpa only [seekReturn] using found

/-- A break search skips a braced scope-exit frame. -/
theorem seekBreak_braced {scope outer inner : Scope} (label : Identifier) (functions : List BFunction)
    (bindings : List Binding) (identity : inner = bindings ++ outer) (rest : BCont outer)
    {target : BaseConfig}
    (found : seekBreak label functions (BCont.cons (BFrame.braced bindings identity) rest) = some target) :
    seekBreak label functions rest = some target := by
  simpa only [seekBreak] using found

/-- Every return search finds a configuration, whatever continuation it is given. A call-return
     frame resumes the caller, a missing frame finishes the run, and every other frame is skipped. -/
theorem seekReturn_some {cScope rScope : Scope} (slot : Option Slot) (env : Umgebung cScope)
    (functions : List BFunction) (cont : BCont rScope) : ∃ c, seekReturn slot env functions cont = some c := by
  match cont with
  | .nil => exact ⟨mk env .nil (.done slot) functions, rfl⟩
  | .cons frame outer =>
      match frame with
      | .callReturnVoid callerEnv callerRest => exact ⟨mk callerEnv callerRest .running functions, rfl⟩
      | .callReturnBind callerEnv binding restBlock outerRest =>
          match slot with
          | none => exact ⟨halt callerEnv .nil functions .ungueltigerWert, rfl⟩
          | some value =>
              by_cases h : value.1 = binding.type
              · exact ⟨advance (Umgebung.erweitere callerEnv binding
                  (cast (congrArg Wert h) value.2)) restBlock outerRest .running functions, rfl⟩
              · exact ⟨halt callerEnv .nil functions .ungueltigerWert, rfl⟩
      | .block current => exact seekReturn_some slot env functions outer
      | .braced bindings identity => exact seekReturn_some slot env functions outer
      | .loop condition measure body remaining => exact seekReturn_some slot env functions outer
      | .forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
          exact seekReturn_some slot env functions outer
      | .foreverLoop body => exact seekReturn_some slot env functions outer
      | .breakMark label loopEnv => exact seekReturn_some slot env functions outer
termination_by cont

/-- The default of a successful return search does not affect its result. -/
theorem seekReturn_getD_eq {cScope rScope : Scope} (slot : Option Slot) (env : Umgebung cScope)
    (functions : List BFunction) (cont : BCont rScope) (default₁ default₂ : BaseConfig)
    (h : seekReturn slot env functions cont = some c) :
    (seekReturn slot env functions cont).getD default₁ = c := by
  rw [h]
  rfl

end Gabbro.Core.Base.Den

end
