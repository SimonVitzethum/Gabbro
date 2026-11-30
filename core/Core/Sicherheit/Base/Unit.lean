module

public import Core.Sicherheit.Base.Syntax

@[expose] public section

namespace Gabbro.Core.Base

open Gabbro.Core.Ast

/-- A declared user type. Type declarations live in the unit structure, never among the base
    constructs. -/
structure BTypeDeclaration where
  name : Identifier
  layout : WrittenType
  valid : layout.valid []

/-- A declared region table with a written ceiling policy. -/
structure BRegionTable where
  name : Identifier
  policy : BRegionPolicy
  ceiling : Expr [] (.int lo hi)

/-- A declared outside channel. -/
structure BChannelDeclaration where
  name : Identifier
  capacity : Nat

/-- A selected catalogue row, named by its catalogue key. -/
structure BRowChoice where
  name : Identifier
  catalogue : List Char

/-- A function declaration together with its structured body tree. The body starts in the scope
    of the declared parameters. -/
structure BFunction where
  name : Identifier
  parameters : List Binding
  result : Option (Ty .value)
  body : BBraced result parameters.reverse

/-- An entry declaration together with its structured body tree. Entries are the external
    arrival points of an execution state. -/
structure BEntry where
  name : Identifier
  privilege : BPrivilege
  parameters : List Binding
  result : Option (Ty .value)
  body : BBraced result parameters.reverse

/-- A compilation unit: all declarations plus one body tree per function and entry. None of the
    declaration lists is a base construct. -/
structure BaseUnit where
  functions : List BFunction
  types : List BTypeDeclaration
  regionTables : List BRegionTable
  entries : List BEntry
  channels : List BChannelDeclaration
  rowChoices : List BRowChoice

namespace BCore

/-- Whether a core form is a direct or indirect call. -/
def hasCall {result before after} : BCore result before after → Bool
  | .callDirect .. => true
  | .callIndirect .. => true
  | .bindCall .. => true
  | _ => false

/-- Whether a core form is a loop carrying a descent measure at its head. -/
def hasMeasure {result before after} : BCore result before after → Bool
  | .whileMeasure .. => true
  | .forRange .. => true
  | _ => false

end BCore

namespace BStmt

/-- Whether a statement is a call. -/
def hasCall {result before after} : BStmt result before after → Bool
  | .core form => form.hasCall
  | _ => false

/-- Whether a statement is a loop with a measure. -/
def hasMeasure {result before after} : BStmt result before after → Bool
  | .core form => form.hasMeasure
  | _ => false

/-- Whether a statement is a structured memory operation. -/
def hasMemory {result before after} : BStmt result before after → Bool
  | .memory _ => true
  | _ => false

end BStmt

namespace BBlock

/-- Whether any statement of a block satisfies the written predicate. -/
def has (result : Option (Ty .value))
    (p : {before after : Scope} → BStmt result before after → Bool) :
    BBlock result before after → Bool
  | .done => false
  | .step first rest => p first || BBlock.has result p rest

end BBlock

namespace BBraced

/-- Whether any statement of a braced body satisfies the written predicate. -/
def has (result : Option (Ty .value))
    (p : {before after : Scope} → BStmt result before after → Bool) :
    BBraced result before → Bool
  | .braces body => BBlock.has result p body

end BBraced

namespace BFunction

/-- Whether the function body contains a call. -/
def hasCall (fn : BFunction) : Bool := BBraced.has fn.result (fun stmt => stmt.hasCall) fn.body

/-- Whether the function body contains a loop with a measure. -/
def hasMeasure (fn : BFunction) : Bool := BBraced.has fn.result (fun stmt => stmt.hasMeasure) fn.body

/-- Whether the function body contains a memory access. -/
def hasMemory (fn : BFunction) : Bool := BBraced.has fn.result (fun stmt => stmt.hasMemory) fn.body

end BFunction

end Gabbro.Core.Base
