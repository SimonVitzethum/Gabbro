module

public import Core.Base.Registry
public import Core.Ast.Tree.Root
public import Core.Ast.LowLevel.AddressSpace
public import Core.Sicherheit.Ref.Machine

@[expose] public section

namespace Gabbro.Core.Base

open Gabbro.Core.Ast

/-- The device access shapes of `LowLevel.DeviceSyntax.Source`: a plane read, a fallible read
    with an else channel, a write, a phase transition and an answer consumption. Plain reads
    have no else channel and are refused at elaboration. -/
inductive BDeviceForm where
  | read
  | fallibleRead
  | write
  | transition
  | consume
  | plainRead
  deriving DecidableEq, Repr

/-- The durability steps of `Katalog.Dauerhaft.PersistEreignis`: a write, a flushed range, a
    durable write, a discarded write, a drain fence and a crash. -/
inductive BDurabilityStep where
  | write
  | flush
  | durable
  | discard
  | fence
  | crash
  deriving DecidableEq, Repr

/-- The privilege of an execution state or entry, corresponding to `ExecPrivilege`. -/
inductive BPrivilege where
  | machine
  | hypervisor
  | kernel
  | user
  deriving DecidableEq, Repr

/-- A checked protection right of a mapped space, corresponding to `Speicherdienst`. -/
inductive BRight where
  | read
  | write
  | execute
  deriving DecidableEq, Repr

/-- The special-unit cell kinds of the accelerator inventory: matrix, ray tracing, grid, group
    and lane cells. -/
inductive BSpecialCell where
  | matrix
  | rayTracing
  | grid
  | group
  | lane
  deriving DecidableEq, Repr

/-- The structured outside, device, isolation, execution-state, durability and accelerator
    constructs. Every outside answer and every fallible read carries a structured else branch;
    a failed check always continues there and never ends the program. -/
inductive BExternal (Body : Option (Ty .value) → Scope → Type)
    (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- Ask an outside party a question and bind its answer at a written type, with a mandatory
      else branch (`Aussenfrageform.frage`). -/
  | ask (channel : Nat) (question : Expr scope ty) (name : Identifier)
      (ordinary : ordinaryLocal name) (written : WrittenType) (valid : written.valid scope)
      (elseBranch : Body result scope) :
      BExternal Body result scope (written.binding name false false :: scope)
  /-- Consume an outside answer at the point where it arrives (`Aussenfrageform.verbrauche`). -/
  | consumeAnswer (answer : Local scope ty) (visible : answer.visible) :
      BExternal Body result scope scope
  /-- Send a value on a declared output channel (`Stmt.emit`, `Befehl.emit`). -/
  | emit (channel : Nat) (value : Expr scope (.int lo hi)) : BExternal Body result scope scope
  /-- Declare a release of a value at a written label (`Stmt.release`, `Befehl.release`). -/
  | release (channel : Nat) (value : Expr scope (.int lo hi)) (secret : Bool)
      (lower upper : Int) (ordered : lower ≤ upper) : BExternal Body result scope scope
  /-- Read a device register binding its value (`DeviceSyntax.Source.read`). -/
  | deviceRead (device : Local scope ty) (visible : device.visible)
      (offset : Expr scope (.int lo hi)) (name : Identifier) (ordinary : ordinaryLocal name)
      (written : WrittenType) (valid : written.valid scope) :
      BExternal Body result scope (written.binding name false false :: scope)
  /-- Write a device register (`DeviceSyntax.Source.write`). -/
  | deviceWrite (device : Local scope ty) (visible : device.visible)
      (offset : Expr scope (.int lo hi)) (value : Expr scope (.int valueLo valueHi)) :
      BExternal Body result scope scope
  /-- Read a device register that may fail, always continuing on its else branch
      (`DeviceSyntax.Source.fallibleRead`). -/
  | deviceFallibleRead (device : Local scope ty) (visible : device.visible)
      (offset : Expr scope (.int lo hi)) (name : Identifier) (ordinary : ordinaryLocal name)
      (written : WrittenType) (valid : written.valid scope) (elseBranch : Body result scope) :
      BExternal Body result scope (written.binding name false false :: scope)
  /-- Move a device through a checked phase transition (`DeviceSyntax.Source.transition`). -/
  | deviceTransition (device : Local scope ty) (visible : device.visible)
      (next : Expr scope (.int lo hi)) : BExternal Body result scope scope
  /-- Consume a device answer (`DeviceSyntax.Source.consume`). -/
  | deviceConsume (device : Local scope ty) (visible : device.visible)
      (answer : Local scope ty) (answerVisible : answer.visible) : BExternal Body result scope scope
  /-- Lend a device handle to another context under a revocation contract. -/
  | deviceLend (device : Local scope ty) (visible : device.visible)
      (authority : Gabbro.Core.Ref.Cap) (recipient : Identifier) :
      BExternal Body result scope scope
  /-- Take back a lent device handle and reclaim its quarantine. -/
  | deviceTakeBack (device : Local scope ty) (visible : device.visible)
      (authority : Gabbro.Core.Ref.Cap) (recipient : Identifier) :
      BExternal Body result scope scope
  /-- Map a region into a named address space (`MemForm.mapSpace`). -/
  | map (space : LowLevel.AddressSpace) (region : Local scope .ownedRegion)
      (visible : region.nameVisible) (name : Identifier) (ordinary : ordinaryLocal name) :
      BExternal Body result scope (⟨name, .address space, false, false, false⟩ :: scope)
  /-- Unmap a previously mapped space (`MemForm.unmapSpace`). -/
  | unmap (space : LowLevel.AddressSpace) (mapping : Local scope ty) (visible : mapping.visible) :
      BExternal Body result scope scope
  /-- Protect a mapped space to exactly the written rights (`MemForm.protectSpace`). -/
  | protect (space : LowLevel.AddressSpace) (mapping : Local scope ty)
      (visible : mapping.visible) (rights : List BRight) : BExternal Body result scope scope
  /-- Flush a mapped space (`MemForm.flushSpace`). -/
  | flush (space : LowLevel.AddressSpace) (mapping : Local scope ty) (visible : mapping.visible) :
      BExternal Body result scope scope
  /-- Declare an execution state at a privilege (`ExecForm.stateDecl`). -/
  | stateDecl (name : Identifier) (ordinary : ordinaryLocal name) (privilege : BPrivilege) :
      BExternal Body result scope scope
  /-- Transfer into an execution state (`ExecForm.jump`). -/
  | jump (target : Identifier) (space : LowLevel.AddressSpace) : BExternal Body result scope scope
  /-- Transfer into an execution state with a long reach (`ExecForm.jumpLong`). -/
  | jumpLong (target : Identifier) (space : LowLevel.AddressSpace) : BExternal Body result scope scope
  /-- Declare an arrival entry at a privilege (`ExecForm.entryDecl`). -/
  | entryDecl (name : Identifier) (ordinary : ordinaryLocal name) (privilege : BPrivilege) :
      BExternal Body result scope scope
  /-- Wait for an interrupt vector (`ExecForm.waitInterrupt`). -/
  | waitInterrupt (vector : Expr scope (.int lo hi)) : BExternal Body result scope scope
  /-- Stop the named core (`ExecForm.stopCore`). -/
  | stopCore (core : Expr scope (.int lo hi)) : BExternal Body result scope scope
  /-- Suspend the whole system (`ExecForm.suspendSystem`). -/
  | suspendSystem : BExternal Body result scope scope
  /-- Suspend the named core (`ExecForm.suspendCore`). -/
  | suspendCore (core : Expr scope (.int lo hi)) : BExternal Body result scope scope
  /-- Resume execution at a declared arrival (`ExecForm.resumeArrival`). -/
  | resumeArrival (arrival : Identifier) : BExternal Body result scope scope
  /-- A durability step of a persistence domain (`Katalog.Dauerhaft.PersistEreignis`). -/
  | persist (step : BDurabilityStep) (target : Expr scope (.int lo hi)) :
      BExternal Body result scope scope
  /-- A protected read that always continues on its fault else branch. -/
  | protectedRead (source : Local scope ty) (visible : source.visible) (name : Identifier)
      (ordinary : ordinaryLocal name) (written : WrittenType) (valid : written.valid scope)
      (elseBranch : Body result scope) :
      BExternal Body result scope (written.binding name false false :: scope)
  /-- A redundant comparison that continues on its mismatch else branch. -/
  | redundantCompare (left : Expr scope ty) (right : Expr scope ty)
      (elseBranch : Body result scope) : BExternal Body result scope scope
  /-- Address one kernel lane by grid, group and lane indices. -/
  | lane (grid : Expr scope (.int lo hi)) (group : Expr scope (.int lo hi))
      (index : Expr scope (.int lo hi)) : BExternal Body result scope scope
  /-- Synchronise the members of one kernel group (`Inventory.LowLevel group.barrier`). -/
  | barrier (group : Expr scope (.int lo hi)) : BExternal Body result scope scope
  /-- Access one special-unit cell by kind and index. -/
  | specialCell (kind : BSpecialCell) (cell : Expr scope (.int lo hi)) :
      BExternal Body result scope scope
  /-- Read the system clock or cycle counter into a written type (`ExecForm.cpuCycles`,
      `Ref.Step.clockRead`). -/
  | clockRead (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) :
      BExternal Body result scope (written.binding name false false :: scope)

namespace BExternal

/-- The register name of an outside construct. -/
def entryName : BExternal Body result before after → BName
  | .ask .. => .ask
  | .consumeAnswer .. => .consumeAnswer
  | .emit .. => .emit
  | .release .. => .release
  | .deviceRead .. => .deviceRead
  | .deviceWrite .. => .deviceWrite
  | .deviceFallibleRead .. => .deviceFallibleRead
  | .deviceTransition .. => .deviceTransition
  | .deviceConsume .. => .deviceConsume
  | .deviceLend .. => .deviceLend
  | .deviceTakeBack .. => .deviceTakeBack
  | .map .. => .map
  | .unmap .. => .unmap
  | .protect .. => .protect
  | .flush .. => .flush
  | .stateDecl .. => .stateDecl
  | .jump .. => .jump
  | .jumpLong .. => .jumpLong
  | .entryDecl .. => .entryDecl
  | .waitInterrupt .. => .waitInterrupt
  | .stopCore .. => .stopCore
  | .suspendSystem .. => .suspendSystem
  | .suspendCore .. => .suspendCore
  | .resumeArrival .. => .resumeArrival
  | .persist .. => .persist
  | .protectedRead .. => .protectedRead
  | .redundantCompare .. => .redundantCompare
  | .lane .. => .lane
  | .barrier .. => .barrier
  | .specialCell .. => .specialCell
  | .clockRead .. => .clockRead

end BExternal

end Gabbro.Core.Base
