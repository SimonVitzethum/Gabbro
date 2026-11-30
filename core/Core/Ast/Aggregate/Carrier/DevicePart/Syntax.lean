module

public import Core.Ast.LowLevel.Syntax
public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.DevicePart

open Gabbro.Core.Text Katalog Gabbro.Core.Ast.LowLevel

/-- The device-layout declaration forms of the source inventory, in inventory
    order. Each form is a checked declaration duty; none is a premise of
    acceptance. -/
inductive DevicePartForm where
  | copy
  | reg
  | bank
  | trans
  | walk
  deriving DecidableEq

/-- One written occurrence of a device-layout form. Every form names a declared
    part and a second place in the device layout: the copy source and its
    destination, a register and its address, a bank and its base, a transition
    and its target, or a walk and its descriptor. -/
inductive DevicePartTree : DevicePartForm → Type where
  | copy (source destination : Identifier) : DevicePartTree .copy
  | reg (name address : Identifier) : DevicePartTree .reg
  | bank (name base : Identifier) : DevicePartTree .bank
  | trans (name target : Identifier) : DevicePartTree .trans
  | walk (name descriptor : Identifier) : DevicePartTree .walk

def devicePartWord : DevicePartForm → PrintedToken
  | .copy => lowWord 'c' "opy"
  | .reg => lowWord 'r' "eg"
  | .bank => lowWord 'b' "ank"
  | .trans => lowWord 't' "rans"
  | .walk => lowWord 'w' "alk"

def DevicePartTree.printPieces : DevicePartTree form → List PrintedToken
  | .copy source destination => [devicePartWord .copy, source.print, destination.print]
  | .reg name address => [devicePartWord .reg, name.print, address.print]
  | .bank name base => [devicePartWord .bank, name.print, base.print]
  | .trans name target => [devicePartWord .trans, name.print, target.print]
  | .walk name descriptor => [devicePartWord .walk, name.print, descriptor.print]

def DevicePartTree.production : DevicePartTree form → List Token → Prop
  | .copy source destination =>
      fun tokens => tokens = [(devicePartWord .copy).value, .word source.val, .word destination.val]
  | .reg name address =>
      fun tokens => tokens = [(devicePartWord .reg).value, .word name.val, .word address.val]
  | .bank name base =>
      fun tokens => tokens = [(devicePartWord .bank).value, .word name.val, .word base.val]
  | .trans name target =>
      fun tokens => tokens = [(devicePartWord .trans).value, .word name.val, .word target.val]
  | .walk name descriptor =>
      fun tokens => tokens = [(devicePartWord .walk).value, .word name.val, .word descriptor.val]

def DevicePartParse (text : RawText) (form : DevicePartForm) (tree : DevicePartTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : DevicePartTree form) => tree.production tokens))
    text tree

def DevicePartTree.print (tree : DevicePartTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem devicePart_production_print (tree : DevicePartTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree <;> rfl

end Gabbro.Core.Ast.DevicePart
