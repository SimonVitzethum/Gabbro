module

public import Core.Sicherheit.Base.Syntax

@[expose] public section

namespace Gabbro.Core.Base

open Gabbro.Core.Ast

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
