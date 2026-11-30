module

public import Core.Ast.Aggregate.Carrier.DevicePart.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.DevicePart

open Gabbro.Core.Text Katalog

/-- The device layout visible at the declaration: the named parts bound by the
    selected device row. Names are raw text; resolution is a position lookup. -/
structure DevicePartScope where
  parts : List RawText := []

def DevicePartScope.part (scope : DevicePartScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val scope.parts

/-- The checked duty of a device-layout declaration. It records only positions
    in the device layout, never a machine address. -/
inductive DevicePartDuty where
  | copy (source destination : Nat)
  | reg (name address : Nat)
  | bank (name base : Nat)
  | trans (name target : Nat)
  | walk (name descriptor : Nat)
  deriving DecidableEq

/-- The independent specification of a correct duty for a written declaration.
    It reads the tree and the scope directly and does not mention resolution. -/
def DevicePartDuty.correct (tree : DevicePartTree form) (scope : DevicePartScope)
    (duty : DevicePartDuty) : Prop :=
  match tree, duty with
  | .copy source destination, .copy i j =>
      scope.part source = some i ∧ scope.part destination = some j
  | .reg name address, .reg i j => scope.part name = some i ∧ scope.part address = some j
  | .bank name base, .bank i j => scope.part name = some i ∧ scope.part base = some j
  | .trans name target, .trans i j => scope.part name = some i ∧ scope.part target = some j
  | .walk name descriptor, .walk i j =>
      scope.part name = some i ∧ scope.part descriptor = some j
  | _, _ => False

end Gabbro.Core.Ast.DevicePart
