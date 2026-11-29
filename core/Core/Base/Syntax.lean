module

public import Core.Base.Registry
public import Core.Base.Core
public import Core.Base.Memory
public import Core.Base.Concurrency
public import Core.Base.External
public import Core.Base.Security

@[expose] public section

namespace Gabbro.Core.Base

open Gabbro.Core.Ast

mutual

/-- The base calculus statement family. It is a structured kernel AST with the same result and
    scope indices as `Stmt`: no program counter, no jump target and no temporary slot. Every
    construct belongs to one group family; the five wrappers are the group membership. -/
inductive BStmt (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- The empty statement performs no effect and binds nothing. -/
  | empty : BStmt result scope scope
  /-- Sequential composition executes the first statement, then the second in the resulting
      scope (`Stmt.Block.step`). -/
  | seq (first : BStmt result before middle) (second : BStmt result middle after) :
      BStmt result before after
  /-- A core construct: control, locals, branch, loop, call and return. -/
  | core (form : BCore BBraced result before after) : BStmt result before after
  /-- A memory construct: regions, authority, ordered accesses and fences. -/
  | memory (form : BMemory result before after) : BStmt result before after
  /-- A concurrency construct: locks, conditions and structured children. -/
  | concurrency (form : BConcurrency BBraced result before after) : BStmt result before after
  /-- An outside construct: questions, devices, spaces, entries and accelerators. -/
  | external (form : BExternal BBraced result before after) : BStmt result before after
  /-- A safety construct: keys, nonces, wrapping, measurement and erasure. -/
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

end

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

/-- Every statement's register row occurs in `Base.constructors`. Together with
    `Base.constructors_nodup` and `BName.mem_all` this makes the register a total, duplicate-free
    enumeration over all construct names; the per-constructor `entryName` matches are the
    mechanical guard check that each name is produced by exactly one construct. -/
theorem entry_covers {result before after} (stmt : BStmt result before after) :
    stmt.entry ∈ Base.constructors := by
  exact List.mem_map_of_mem (BName.mem_all stmt.entryName)

end Gabbro.Core.Base
