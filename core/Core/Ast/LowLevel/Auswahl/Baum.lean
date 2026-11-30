module

public import Core.Ast.LowLevel.Auswahl.Flag

/-
  Compile-time selection (LOW-LEVEL-SYNTAX-PLAN §4.10, inventory L14.3/L14.4).
  A flag condition chooses one of two branches. Selection trees carry item-, statement-
  and expression-level selections and resolve to exactly one value per configuration.
-/
@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Auswahl

/-- A compile-time condition built only from flags (§4.10). -/
inductive FlagCond where
  | atom (flag : Flag) (value : FlagValue)
  | not (cond : FlagCond)
  | and (left right : FlagCond)
  | or (left right : FlagCond)
  | eq (left right : Flag)
  | ne (left right : Flag)

namespace FlagCond

/-- Evaluate a condition under a configuration to a Boolean. -/
def eval : FlagCond → Config → Bool
  | .atom f v, c => (c f).beq v
  | .not cond, c => !(cond.eval c)
  | .and a b, c => a.eval c && b.eval c
  | .or a b, c => a.eval c || b.eval c
  | .eq a b, c => (c a).beq (c b)
  | .ne a b, c => !(c a).beq (c b)

end FlagCond

/-- A tree carrying compile-time selections. The three selection constructors are appended
    for the item, statement and expression levels of §4.10. -/
inductive SelTree (α : Type) where
  | leaf (value : α) : SelTree α
  /-- Item-level `if (…) then { … } else { … }`. -/
  | selectItem (cond : FlagCond) (thenBranch elseBranch : SelTree α) : SelTree α
  /-- Statement-level `if (…) then { … } else { … }`. -/
  | selectStmt (cond : FlagCond) (thenBranch elseBranch : SelTree α) : SelTree α
  /-- Expression-level `if (…) then { … } else { … }`. -/
  | selectExpr (cond : FlagCond) (thenBranch elseBranch : SelTree α) : SelTree α

/-- Resolve all selections of a tree for one configuration. -/
def resolveAt : SelTree α → Config → α
  | .leaf v, _ => v
  | .selectItem cond yes no, c => if cond.eval c then resolveAt yes c else resolveAt no c
  | .selectStmt cond yes no, c => if cond.eval c then resolveAt yes c else resolveAt no c
  | .selectExpr cond yes no, c => if cond.eval c then resolveAt yes c else resolveAt no c

/-- The leaves a selection tree can resolve to, independent of any configuration. -/
def SelTree.leaves : SelTree α → List α
  | .leaf v => [v]
  | .selectItem _ yes no => yes.leaves ++ no.leaves
  | .selectStmt _ yes no => yes.leaves ++ no.leaves
  | .selectExpr _ yes no => yes.leaves ++ no.leaves

/-- A unit whose items, statements and expressions may carry compile-time selections. -/
structure SelUnit (α : Type) where
  flags : List Flag
  configs : List Config
  configsWf : ∀ c ∈ configs, Config.wellFormed flags c
  tree : SelTree α

/-- The finite, enumerated configurations declared by a unit. -/
def Configs {α : Type} (E : SelUnit α) : List Config := E.configs

/-- The unit selected for one configuration: `E.at c` resolves every compile-time selection. -/
def SelUnit.at {α : Type} (E : SelUnit α) (c : Config) : α :=
  resolveAt E.tree c

end Gabbro.Core.Ast.LowLevel.Auswahl
