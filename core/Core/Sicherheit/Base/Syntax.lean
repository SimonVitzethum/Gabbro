module

public import Core.Sicherheit.Base.Registry
public import Core.Sicherheit.Base.Core
public import Core.Sicherheit.Base.Memory
public import Core.Sicherheit.Base.Concurrency
public import Core.Sicherheit.Base.External
public import Core.Sicherheit.Base.Security
public import Core.Ast.Tree.Root
public import Core.Ast.Tree.Statement
public import Core.Sicherheit.Ref.Machine
public import Core.Ast.LowLevel.AddressSpace

@[expose] public section

namespace Gabbro.Core.Base

open Gabbro.Core.Ast

mutual

/-- The base calculus statement family: a structured kernel AST with the same result and scope
    indices as `Stmt`, with no program counter, jump target or temporary slot. -/
inductive BStmt (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- The empty statement performs no effect and binds nothing. -/
  | empty : BStmt result scope scope
  /-- Sequential composition runs the first statement, then the second in the resulting scope
      (`Stmt.Block.step`). -/
  | seq (first : BStmt result before middle) (second : BStmt result middle after) :
      BStmt result before after
  /-- A core construct: locals, branch, loop, call and return. -/
  | core (form : BCore result before after) : BStmt result before after
  /-- A memory construct: regions, authority and ordered accesses. -/
  | memory (form : BMemory result before after) : BStmt result before after
  /-- A concurrency construct: locks, conditions and structured children. -/
  | concurrency (form : BConcurrency result before after) : BStmt result before after
  /-- An outside construct: questions, devices, spaces, entries and accelerators. -/
  | external (form : BExternal result before after) : BStmt result before after
  /-- A safety construct: keys, nonces, measurement and erasure. -/
  | security (form : BSecurity result before after) : BStmt result before after

/-- A sequence of statements inside one pair of braces. -/
inductive BBlock (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- An empty block leaves the scope unchanged. -/
  | done : BBlock result scope scope
  /-- One statement advances the scope before the rest of the block. -/
  | step (first : BStmt result before middle) (rest : BBlock result middle after) :
      BBlock result before after

/-- Written braces delimit the lifetime and visibility of a body's new bindings. -/
inductive BBraced (result : Option (Ty .value)) : Scope → Type where
  /-- A braced body carries its block from the entering scope to its resulting scope. -/
  | braces (body : BBlock result before after) : BBraced result before

/-- Core constructs: pure binding, assignment, branching, loops with a measure, calls and
    structured exits. Every branch or body is a structured `BBraced` tree, never a jump target. -/
inductive BCore (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- Bind an immutable local from a pure expression (`Stmt.letValue`). -/
  | letImmutable (name : Identifier) (ordinary : name.val ≠ "mut".toList) (value : Expr scope ty) :
      BCore result scope (⟨name, ty, false, false, false⟩ :: scope)
  /-- Bind a mutable local with a written type (`Stmt.letMutable`). -/
  | letMutable (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) (value : Expr scope ty) (fits : Fits ty written.type) :
      BCore result scope (written.binding name true false :: scope)
  /-- Bind a mutable local with the initializer's inferred type (`Stmt.letMutableValue`). -/
  | letMutableValue (name : Identifier) (ordinary : ordinaryLocal name) (value : Expr scope ty) :
      BCore result scope (⟨name, ty, true, false, false⟩ :: scope)
  /-- Assign a fitting value to a writable integer local (`Stmt.assignVar`). -/
  | assign (ref : Local scope (.int lo hi)) (visible : ref.visible)
      (writable : ref.binding.mutable = true) (value : Expr scope (.int valueLo valueHi))
      (fits : Fits (.int valueLo valueHi) (.int lo hi)) : BCore result scope scope
  /-- Update exactly one field of a writable record local (`Stmt.assignField`). -/
  | assignField (ref : Local scope (recordValueType record labels types)) (visible : ref.visible)
      (writable : ref.binding.mutable = true) (field : Identifier) (index : Fin types.length)
      (written : RecordFieldAt labels field index.val) (value : Expr scope source)
      (fits : Fits source (types.get index)) : BCore result scope scope
  /-- Run exactly one of two structured branches (`Stmt.ite`). -/
  | ite (condition : Expr scope .bool) (yes no : BBraced result scope) : BCore result scope scope
  /-- Dispatch on the selected variant tag with exhaustive arms (`Stmt.variantMatch`). -/
  | variantMatch (value : Expr scope (variantValueType name labels payloads))
      (arms : BVariantArms result scope false labels payloads) : BCore result scope scope
  /-- Dispatch on an index option with a `some` and a `none` branch. -/
  | optionMatch (value : Expr scope (indexOptionType count))
      (binder : Identifier) (ordinary : ordinaryLocal binder)
      (someBranch : BBraced result (⟨binder, indexType count, false, false, false⟩ :: scope))
      (noneBranch : BBraced result scope) : BCore result scope scope
  /-- Repeat a structured body while its condition holds, with a finite descent measure
      evaluated at the loop head (`Stmt.whileBounded`, `Befehl.pruefeMass`). -/
  | whileMeasure (condition : Expr scope .bool) (measure : Measure scope)
      (body : BBraced result scope) : BCore result scope scope
  /-- Iterate over a static integer range with a body-local index (`Stmt.forRange`). -/
  | forRange (name : Identifier) (ordinary : ordinaryLocal name)
      (lo : Expr scope (.int low lowHi)) (hi : Expr scope (.int highLo high))
      (staticLo : lo.static) (staticHi : hi.static)
      (body : BBraced result (rangeBinding name (min low high) (max high low) :: scope)) :
      BCore result scope scope
  /-- An unbounded structured service loop with an optional exit label (`Stmt.forever`). -/
  | forever (label : Option Identifier) (body : BBraced result scope) : BCore result scope scope
  /-- Call a named function with typed arguments (`Stmt.directCall`). -/
  | callDirect (callee : DirectCall scope) : BCore result scope scope
  /-- Call through a checked function value; the handle is selected by the checker, never an
      unchecked address. -/
  | callIndirect (target : Expr scope (.int lo hi)) (arguments : List (TypedExpr scope)) :
      BCore result scope scope
  /-- Return a value fitting the declared function result (`Stmt.ret`). -/
  | returnValue (declared : result = some expected) (value : Expr scope ty)
      (fits : Fits ty expected) : BCore result scope scope
  /-- Return without a value, including the void option form (`Stmt.retVoid`, `Stmt.retOption`). -/
  | returnVoid (declared : result = none) : BCore result scope scope
  /-- Abandon the named enclosing loop or label without a value. -/
  | break (label : Identifier) : BCore result scope scope
  /-- Bind a positional product with a checked tuple pattern (`Stmt.tupleBind`). -/
  | letTuple (pattern : TuplePattern) (annotation : Option WrittenType)
      (checked : pattern.valid scope annotation (first :: second :: types))
      (value : Expr scope (tupleType (first :: second :: types))) :
      BCore result scope (pattern.bindings (first :: second :: types) ++ scope)
  /-- Bind an index option from its checked initializer (`Stmt.letOption`). -/
  | letOption (mutable : Bool) (name : Identifier) (ordinary : ordinaryLocal name)
      (carrier : Identifier) (resolved : scope.carrierCount carrier = some count)
      (value : OptionInitializer scope count) :
      BCore result scope (⟨name, indexOptionType count, mutable, false, false⟩ :: scope)
  /-- Bind the result of a direct call at a written type (`Stmt.bindDirect`). -/
  | bindCall (name : Identifier) (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name)
      (written : WrittenType) (valid : written.valid scope) (call : DirectCall scope) :
      BCore result scope (written.binding name false false :: scope)
  /-- Return an index option fitting the declared function result (`Stmt.retOption`). -/
  | returnOption (declared : result = some (indexOptionType count))
      (value : OptionInitializer scope count) : BCore result scope scope
  /-- Snapshot a public intersection of an integer local with a structured failure
      (`Stmt.narrowElse`). -/
  | narrowElse (source : Local scope (.int lo hi)) (visible : source.visible)
      (publicSource : source.binding.secret = false) (lower upper : Int) (ordered : lower ≤ upper)
      (failure : NarrowFailure result scope) :
      BCore result scope (narrowBinding source lower upper :: scope)

/-- Structured memory constructs. Every access carries one of the six RC11 orders of `Ref.Order`
    and an access scope; RMW forms require an atomic order. -/
inductive BMemory (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- Bind an inert address or a typed region view (`Stmt.letRegion`). -/
  | letRegion (name : Identifier) (ordinary : name.val ≠ "mut".toList)
      (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) (initializer : RegionInitializer) :
      BMemory result scope (⟨name, initializer.type, false, false, false⟩ :: scope)
  /-- Allocate a region under a written ceiling policy (`Ref.Step.alloc`). -/
  | allocRegion (name : Identifier) (ordinary : ordinaryLocal name) (policy : BRegionPolicy)
      (ceiling : Expr scope (.int lo hi)) :
      BMemory result scope (⟨name, .ownedRegion, false, false, false⟩ :: scope)
  /-- Release a region at the end of its lifetime (`Ref.Step.free`). -/
  | freeRegion (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) : BMemory result scope scope
  /-- Read one cell in a written order, binding the value (`Access.load`). -/
  | load (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) (index : Expr scope (.int lo hi))
      (order : Gabbro.Core.Ref.Order) (accessScope : BAccessScope) :
      BMemory result scope (written.binding name false false :: scope)
  /-- Write one cell in a written order (`Access.store`). -/
  | store (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) (index : Expr scope (.int lo hi))
      (value : Expr scope (.int valueLo valueHi)) (order : Gabbro.Core.Ref.Order)
      (accessScope : BAccessScope) : BMemory result scope scope
  /-- Atomically exchange a cell's value (`Access.swap`). -/
  | swap (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) (index : Expr scope (.int lo hi))
      (value : Expr scope (.int valueLo valueHi)) (order : Gabbro.Core.Ref.Order)
      (accessScope : BAccessScope) : BMemory result scope (written.binding name false false :: scope)
  /-- Compare and swap one cell (`Access.vergleicheTausche`). -/
  | cas (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) (index : Expr scope (.int lo hi))
      (expected : Expr scope (.int eLo eHi)) (newValue : Expr scope (.int nLo nHi))
      (order : Gabbro.Core.Ref.Order) (accessScope : BAccessScope) :
      BMemory result scope (written.binding name false false :: scope)
  /-- One atomic fetch-and-add update (`Access.holeUndAddiere`). -/
  | fetchAdd (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) (index : Expr scope (.int lo hi))
      (amount : Expr scope (.int bLo bHi)) (order : Gabbro.Core.Ref.Order)
      (accessScope : BAccessScope) : BMemory result scope (written.binding name false false :: scope)
  /-- An ordering fence with no data movement (`Zugriffsform.zaun`). -/
  | fence (order : Gabbro.Core.Ref.Order) (accessScope : BAccessScope) : BMemory result scope scope
  /-- A confirming acquire observation advancing only on the written marker (`Access.erwarte`). -/
  | confirm (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) (index : Expr scope (.int lo hi))
      (marker : Int) (order : Gabbro.Core.Ref.Order) (accessScope : BAccessScope) :
      BMemory result scope (written.binding name false false :: scope)
  /-- A release publication of a value into a cell (`Access.veroeffentliche`). -/
  | publish (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) (index : Expr scope (.int lo hi))
      (value : Expr scope (.int valueLo valueHi)) (order : Gabbro.Core.Ref.Order)
      (accessScope : BAccessScope) : BMemory result scope scope
  /-- Transfer authority to one location and generation (`Ref.Step.grant`). -/
  | grant (authority : Gabbro.Core.Ref.Cap) (recipient : Identifier) : BMemory result scope scope
  /-- Lend a held handle under a revocation contract. -/
  | lend (authority : Gabbro.Core.Ref.Cap) (recipient : Identifier) : BMemory result scope scope
  /-- Take back a lent handle and reclaim its region. -/
  | takeBack (authority : Gabbro.Core.Ref.Cap) (recipient : Identifier) : BMemory result scope scope

/-- Structured concurrency: a lock is a checked handle, a wait is only on a declared condition
    and a child runs a structured body. -/
inductive BConcurrency (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- Acquire a checked lock handle at its declared rank. -/
  | lockAcquire (lock : Local scope ty) (visible : lock.visible) : BConcurrency result scope scope
  /-- Release a held lock handle. -/
  | lockRelease (lock : Local scope ty) (visible : lock.visible) : BConcurrency result scope scope
  /-- Wait on a declared condition while holding its condition lock. -/
  | waitCondition (condition : Expr scope .bool) (lock : Local scope ty)
      (visible : lock.visible) : BConcurrency result scope scope
  /-- Start a child context running a structured body. -/
  | spawn (name : Identifier) (ordinary : ordinaryLocal name) (argument : Expr scope ty)
      (body : BBraced result scope) : BConcurrency result scope scope
  /-- Join a child context and bind its result at a written type. -/
  | join (child : Local scope ty) (visible : child.visible) (name : Identifier)
      (ordinary : ordinaryLocal name) (written : WrittenType) (valid : written.valid scope) :
      BConcurrency result scope (written.binding name false false :: scope)

/-- Outside questions, devices, spaces, execution-state transfers, durability and accelerator
    cells. Every outside answer and fallible read carries a structured else branch; a failed
    check always continues there and never ends the program. -/
inductive BExternal (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- Ask an outside party and bind its answer at a written type, with a mandatory else branch. -/
  | ask (channel : Nat) (question : Expr scope ty) (name : Identifier)
      (ordinary : ordinaryLocal name) (written : WrittenType) (valid : written.valid scope)
      (elseBranch : BBraced result scope) :
      BExternal result scope (written.binding name false false :: scope)
  /-- Consume an outside answer where it arrives. -/
  | consumeAnswer (answer : Local scope ty) (visible : answer.visible) :
      BExternal result scope scope
  /-- Send a visible local on a declared output channel (`Stmt.emit`). -/
  | emit (channel : Nat) (value : Local scope (.int lo hi)) (visible : value.visible) :
      BExternal result scope scope
  /-- Declare a release of a visible local at a written projection (`Stmt.release`). -/
  | release (channel : Nat) (value : Local scope (.int lo hi)) (visible : value.visible)
      (projection : ReleaseProjektion) (domain : projection.eingang = (lo, hi)) :
      BExternal result scope scope
  /-- Read a device register, binding its value. -/
  | deviceRead (device : Local scope ty) (visible : device.visible)
      (offset : Expr scope (.int lo hi)) (name : Identifier) (ordinary : ordinaryLocal name)
      (written : WrittenType) (valid : written.valid scope) :
      BExternal result scope (written.binding name false false :: scope)
  /-- Write a device register. -/
  | deviceWrite (device : Local scope ty) (visible : device.visible)
      (offset : Expr scope (.int lo hi)) (value : Expr scope (.int valueLo valueHi)) :
      BExternal result scope scope
  /-- Read a device register that may fail, always continuing on its else branch. -/
  | deviceFallibleRead (device : Local scope ty) (visible : device.visible)
      (offset : Expr scope (.int lo hi)) (name : Identifier) (ordinary : ordinaryLocal name)
      (written : WrittenType) (valid : written.valid scope)
      (elseBranch : BBraced result scope) :
      BExternal result scope (written.binding name false false :: scope)
  /-- Move a device through a checked phase transition. -/
  | deviceTransition (device : Local scope ty) (visible : device.visible)
      (next : Expr scope (.int lo hi)) : BExternal result scope scope
  /-- Consume a device answer. -/
  | deviceConsume (device : Local scope ty) (visible : device.visible)
      (answer : Local scope ty) (answerVisible : answer.visible) : BExternal result scope scope
  /-- Lend a device handle under a revocation contract. -/
  | deviceLend (device : Local scope ty) (visible : device.visible)
      (authority : Gabbro.Core.Ref.Cap) (recipient : Identifier) : BExternal result scope scope
  /-- Take back a lent device handle and reclaim its quarantine. -/
  | deviceTakeBack (device : Local scope ty) (visible : device.visible)
      (authority : Gabbro.Core.Ref.Cap) (recipient : Identifier) : BExternal result scope scope
  /-- Map a region into a named address space. -/
  | map (space : LowLevel.AddressSpace) (region : Local scope .ownedRegion)
      (visible : region.nameVisible) (name : Identifier) (ordinary : ordinaryLocal name) :
      BExternal result scope (⟨name, .address space, false, false, false⟩ :: scope)
  /-- Unmap a previously mapped space. -/
  | unmap (space : LowLevel.AddressSpace) (mapping : Local scope ty) (visible : mapping.visible) :
      BExternal result scope scope
  /-- Protect a mapped space to exactly the written rights. -/
  | protect (space : LowLevel.AddressSpace) (mapping : Local scope ty)
      (visible : mapping.visible) (rights : List BRight) : BExternal result scope scope
  /-- Flush a mapped space. -/
  | flush (space : LowLevel.AddressSpace) (mapping : Local scope ty) (visible : mapping.visible) :
      BExternal result scope scope
  /-- Declare an execution state at a privilege. -/
  | stateDecl (name : Identifier) (ordinary : ordinaryLocal name) (privilege : BPrivilege) :
      BExternal result scope scope
  /-- Transfer into an execution state. -/
  | jump (target : Identifier) (space : LowLevel.AddressSpace) : BExternal result scope scope
  /-- Transfer into an execution state with a long reach. -/
  | jumpLong (target : Identifier) (space : LowLevel.AddressSpace) : BExternal result scope scope
  /-- Declare an arrival entry at a privilege. -/
  | entryDecl (name : Identifier) (ordinary : ordinaryLocal name) (privilege : BPrivilege) :
      BExternal result scope scope
  /-- Wait for an interrupt vector. -/
  | waitInterrupt (vector : Expr scope (.int lo hi)) : BExternal result scope scope
  /-- Stop the named core. -/
  | stopCore (core : Expr scope (.int lo hi)) : BExternal result scope scope
  /-- Suspend the whole system. -/
  | suspendSystem : BExternal result scope scope
  /-- Suspend the named core. -/
  | suspendCore (core : Expr scope (.int lo hi)) : BExternal result scope scope
  /-- Resume execution at a declared arrival. -/
  | resumeArrival (arrival : Identifier) : BExternal result scope scope
  /-- A durability step of a persistence domain. -/
  | persist (step : BDurabilityStep) (target : Expr scope (.int lo hi)) :
      BExternal result scope scope
  /-- A protected read that always continues on its fault else branch. -/
  | protectedRead (source : Local scope ty) (visible : source.visible) (name : Identifier)
      (ordinary : ordinaryLocal name) (written : WrittenType) (valid : written.valid scope)
      (elseBranch : BBraced result scope) :
      BExternal result scope (written.binding name false false :: scope)
  /-- A redundant comparison that continues on its mismatch else branch. -/
  | redundantCompare (left : Expr scope ty) (right : Expr scope ty)
      (elseBranch : BBraced result scope) : BExternal result scope scope
  /-- Address one kernel lane by grid, group and lane indices. -/
  | lane (grid : Expr scope (.int lo hi)) (group : Expr scope (.int lo hi))
      (index : Expr scope (.int lo hi)) : BExternal result scope scope
  /-- Synchronise the members of one kernel group. -/
  | barrier (group : Expr scope (.int lo hi)) : BExternal result scope scope
  /-- Access one special-unit cell by kind and index. -/
  | specialCell (kind : BSpecialCell) (cell : Expr scope (.int lo hi)) :
      BExternal result scope scope
  /-- Read the system clock or cycle counter into a written type. -/
  | clockRead (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) :
      BExternal result scope (written.binding name false false :: scope)

/-- Safety constructs. End-of-life erasure of a high value is its own construct rather than a
    clause of scope exit, so the checker can decide it at the exact last use. -/
inductive BSecurity (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- Create a key cell and bind its checked handle. -/
  | keyCreate (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) :
      BSecurity result scope (written.binding name false false :: scope)
  /-- Create a nonce cell and bind its checked handle. -/
  | nonceCreate (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) :
      BSecurity result scope (written.binding name false false :: scope)
  /-- Wrap data under a key and an optional single-use nonce. -/
  | wrap (name : Identifier) (ordinary : ordinaryLocal name) (key : Local scope ty)
      (visible : key.visible) (nonce : Option (Local scope ty))
      (payload : Expr scope source) (written : WrittenType) (valid : written.valid scope) :
      BSecurity result scope (written.binding name false false :: scope)
  /-- Extend the measurement log with the written value. -/
  | measure (target : Expr scope (.int lo hi)) : BSecurity result scope scope
  /-- Produce an attestation quote over the measurement log. -/
  | attest (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) :
      BSecurity result scope (written.binding name false false :: scope)
  /-- Overwrite a high value at its last live use so no trace remains after free. -/
  | eraseHigh (value : Local scope ty) (visible : value.visible)
      (high : value.binding.secret = true) : BSecurity result scope scope

/-- Exhaustive variant arms of the base calculus. The arm bodies are structured braced trees, so
    elaboration replaces each surface body with a base body instead of reusing the surface family. -/
inductive BVariantArms (result : Option (Ty .value)) : Scope → Bool →
    List Identifier → List (Option (Ty .value)) → Type where
  | done : BVariantArms result scope allowWildcard [] []
  | nullary (label : Identifier) (caseName : label.val ≠ ['_']) (body : BBraced result scope)
      (rest : BVariantArms result scope true labels payloads) :
      BVariantArms result scope allowWildcard (label :: labels) (none :: payloads)
  | payload (label binder : Identifier) (ordinary : ordinaryLocal binder)
      (body : BBraced result (payloadBinding binder type :: scope))
      (rest : BVariantArms result scope true labels payloads) :
      BVariantArms result scope allowWildcard (label :: labels) (some type :: payloads)
  | wildcard (body : BBraced result scope) (nonempty : labels ≠ [])
      (shape : labels.length = payloads.length) : BVariantArms result scope true labels payloads

end

namespace BCore

/-- The register name of a core construct. -/
def entryName : BCore result before after → BName
  | .letImmutable .. => .letImmutable
  | .letMutable .. => .letMutable
  | .letMutableValue .. => .letMutableValue
  | .assign .. => .assign
  | .assignField .. => .assignField
  | .ite .. => .ite
  | .variantMatch .. => .variantMatch
  | .optionMatch .. => .optionMatch
  | .whileMeasure .. => .whileMeasure
  | .forRange .. => .forRange
  | .forever .. => .forever
  | .callDirect .. => .callDirect
  | .callIndirect .. => .callIndirect
  | .returnValue .. => .returnValue
  | .returnVoid .. => .returnVoid
  | .break .. => .break
  | .letTuple .. => .letTuple
  | .letOption .. => .letOption
  | .bindCall .. => .bindCall
  | .returnOption .. => .returnOption
  | .narrowElse .. => .narrowElse

end BCore

namespace BMemory

/-- The register name of a memory construct. -/
def entryName : BMemory result before after → BName
  | .letRegion .. => .letRegion
  | .allocRegion .. => .allocRegion
  | .freeRegion .. => .freeRegion
  | .load .. => .load
  | .store .. => .store
  | .swap .. => .swap
  | .cas .. => .cas
  | .fetchAdd .. => .fetchAdd
  | .fence .. => .fence
  | .confirm .. => .confirm
  | .publish .. => .publish
  | .grant .. => .grant
  | .lend .. => .lend
  | .takeBack .. => .takeBack

end BMemory

namespace BConcurrency

/-- The register name of a concurrency construct. -/
def entryName : BConcurrency result before after → BName
  | .lockAcquire .. => .lockAcquire
  | .lockRelease .. => .lockRelease
  | .waitCondition .. => .waitCondition
  | .spawn .. => .spawn
  | .join .. => .join

end BConcurrency

namespace BExternal

/-- The register name of an outside construct. -/
def entryName : BExternal result before after → BName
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

namespace BSecurity

/-- The register name of a safety construct. -/
def entryName : BSecurity result before after → BName
  | .keyCreate .. => .keyCreate
  | .nonceCreate .. => .nonceCreate
  | .wrap .. => .wrap
  | .measure .. => .measure
  | .attest .. => .attest
  | .eraseHigh .. => .eraseHigh

end BSecurity

namespace BStmt

/-- The closed name of a statement's outer construct. -/
def entryName : BStmt result before after → BName
  | .empty => .empty
  | .seq .. => .seq
  | .core form => form.entryName
  | .memory form => form.entryName
  | .concurrency form => form.entryName
  | .external form => form.entryName
  | .security form => form.entryName

/-- The register row of a statement, obtained by its closed name. -/
def entry (stmt : BStmt result before after) : ConstructorEntry := Base.entryFor stmt.entryName

theorem entry_name (stmt : BStmt result before after) : stmt.entry.name = stmt.entryName := by
  simp only [entry, Base.entryFor_name]

end BStmt

/-- Every statement's register row occurs in `Base.constructors`. With
    `Base.constructors_nodup`, `BName.mem_all` and the per-constructor `entryName` matches this
    makes the register a total, duplicate-free enumeration over all construct names. -/
theorem entry_covers {result : Option (Ty .value)} {before after : Scope}
    (stmt : BStmt result before after) : stmt.entry ∈ Base.constructors := by
  exact List.mem_map_of_mem (BName.mem_all stmt.entryName)

end Gabbro.Core.Base
