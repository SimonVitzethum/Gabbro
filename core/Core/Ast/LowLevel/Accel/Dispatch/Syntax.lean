module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelDispatch

open Gabbro.Core.Text

/-- Inventory L19.9: a kernel code value `accel_code<K>` and a typed argument
    record `kernel_args<K>` submitted on an accelerator queue, with its fence
    completion. The driver writes the packet; the compiler neither generates a
    launch path nor pairs a code value with arguments of another kernel. -/
inductive AccelDispatchForm where
  | launch
  deriving DecidableEq

/-- All six names are resolved by the arrival scope. The fence target is a
    checked number; `else` is mandatory, since a completion is a device answer
    that can be withheld within the row's budget. -/
inductive AccelDispatchTree : AccelDispatchForm → Type where
  | launch (device code args fence : Identifier) (target : Nat)
      (elseHandler : Identifier) : AccelDispatchTree .launch

def AccelDispatchTree.printPieces : AccelDispatchTree form → List PrintedToken
  | .launch device code args fence target elseHandler =>
      [lowWord 'l' "aunch", device.print, lowWord 'c' "ode", code.print,
        lowWord 'a' "rgs", args.print, lowWord 'f' "ence", fence.print,
        lowWord 'a' "t", printInteger target, lowWord 'e' "lse",
        elseHandler.print, printSemicolon]

def AccelDispatchTree.production : AccelDispatchTree form → List Token → Prop
  | .launch device code args fence target elseHandler => fun tokens =>
      tokens = [keyword "launch", .word device.val, keyword "code", .word code.val,
        keyword "args", .word args.val, keyword "fence", .word fence.val,
        keyword "at", .natural target, keyword "else", .word elseHandler.val, semicolon]

def AccelDispatchParse (text : RawText) (tree : AccelDispatchTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : AccelDispatchTree form) => tree.production tokens))
    text tree

def AccelDispatchTree.print (tree : AccelDispatchTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem accelDispatch_production_print (tree : AccelDispatchTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree <;> rfl

end Gabbro.Core.Ast.LowLevel.AccelDispatch
