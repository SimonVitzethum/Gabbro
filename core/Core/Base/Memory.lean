module

public import Core.Base.Registry
public import Core.Ast.Tree.Root
public import Core.Sicherheit.Ref.Machine

@[expose] public section

namespace Gabbro.Core.Base

open Gabbro.Core.Ast

/-- Where an ordered access applies. The checker decides the scope from the held authority;
    it is written here as a base-level index, not resolved by a runtime check. -/
inductive BAccessScope where
  | ownedRegion
  | sharedRegion
  | deviceWindow
  deriving DecidableEq, Repr

/-- A region ceiling: a bounded region refuses when full, an open region stays admitted because
    its provider's contract carries freshness. -/
inductive BRegionPolicy where
  | bounded
  | open
  deriving DecidableEq, Repr

/-- The structured memory constructs. Every access carries one of the six RC11 orders of the
    reference machine (`Gabbro.Core.Ref.Order`) and an access scope. -/
inductive BMemory (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- Bind an inert address or a typed, non-copyable region view (`Stmt.letRegion`). -/
  | letRegion (name : Identifier) (ordinary : ordinaryLocal name)
      (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) (initializer : RegionInitializer) :
      BMemory result scope (⟨name, initializer.type, false, false, false⟩ :: scope)
  /-- Allocate a region under a written ceiling policy (`Ref.Step.alloc`, `MemForm.newSpace`). -/
  | allocRegion (name : Identifier) (ordinary : ordinaryLocal name) (policy : BRegionPolicy)
      (ceiling : Expr scope (.int lo hi)) :
      BMemory result scope (⟨name, .ownedRegion, false, false, false⟩ :: scope)
  /-- Release a region at the end of its lifetime (`Ref.Step.free`). -/
  | freeRegion (region : Local scope .ownedRegion) (visible : region.nameVisible)
      (receiverOrdinary : ordinaryLocal region.binding.name) : BMemory result scope scope
  /-- Read one cell in a written order, binding the value at its written type (`Access.load`). -/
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
  /-- A confirming acquire observation that advances only on the written marker (`Access.erwarte`). -/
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
  /-- Transfer the authority to one location and generation to another context (`Ref.Step.grant`). -/
  | grant (authority : Gabbro.Core.Ref.Cap) (recipient : Identifier) : BMemory result scope scope
  /-- Lend a held handle to another context under a revocation contract. -/
  | lend (authority : Gabbro.Core.Ref.Cap) (recipient : Identifier) : BMemory result scope scope
  /-- Take back a lent handle and reclaim its region. -/
  | takeBack (authority : Gabbro.Core.Ref.Cap) (recipient : Identifier) : BMemory result scope scope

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

end Gabbro.Core.Base
