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

end Gabbro.Core.Base.Den

end
