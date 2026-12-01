module

public import Core.Trusted.Token

@[expose] public section

-- Small, self-contained vocabulary for the statement inputs that come from source text.
-- It shares no type with the full grammar: labels, releases, clauses, domains, budgets,
-- `protected` parts, interfaces and `Genuine` descriptors are plain data here.

namespace Gabbro.Core.Policy

open Gabbro.Core.Text

/-- A secret classification written on a type. -/
structure LabelDecl where
  secret : Bool
  deriving DecidableEq, Repr

/-- A release of a named local on a numbered channel. -/
structure ReleaseDecl where
  channel : Nat
  value : List Char
  deriving DecidableEq, Repr

/-- A declared clause, kept as its sort keyword and body spelling. -/
structure ClauseDecl where
  sort : List Char
  body : List Char
  deriving DecidableEq, Repr

/-- An isolation domain identifier. -/
structure DomainDecl where
  id : Nat
  deriving DecidableEq, Repr

/-- A named budget together with its amount. -/
structure BudgetDecl where
  name : List Char
  amount : Nat
  deriving DecidableEq, Repr

/-- A `protected` part, kept by its name. -/
structure ProtectedDecl where
  name : List Char
  deriving DecidableEq, Repr

/-- A module interface together with the descriptor it implements. -/
structure InterfaceDecl where
  name : List Char
  descriptor : List Char
  deriving DecidableEq, Repr

/-- A `Genuine` interface descriptor. -/
structure GenuineDecl where
  descriptor : List Char
  deriving DecidableEq, Repr

/-- The whole policy projection of a text. Every field is a flat list of declarations. -/
structure PolicyData where
  labels : List LabelDecl := []
  releases : List ReleaseDecl := []
  clauses : List ClauseDecl := []
  domains : List DomainDecl := []
  budgets : List BudgetDecl := []
  protectedParts : List ProtectedDecl := []
  interfaces : List InterfaceDecl := []
  genuine : List GenuineDecl := []
  deriving DecidableEq, Repr

/-- Policy data that declares nothing. -/
def PolicyData.empty : PolicyData := {}

/-- The declarations of two policy data, concatenated field by field, `left` first. -/
def PolicyData.merge (left right : PolicyData) : PolicyData :=
  { labels := left.labels ++ right.labels
    releases := left.releases ++ right.releases
    clauses := left.clauses ++ right.clauses
    domains := left.domains ++ right.domains
    budgets := left.budgets ++ right.budgets
    protectedParts := left.protectedParts ++ right.protectedParts
    interfaces := left.interfaces ++ right.interfaces
    genuine := left.genuine ++ right.genuine }

end Gabbro.Core.Policy
