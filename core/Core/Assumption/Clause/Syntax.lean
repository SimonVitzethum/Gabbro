/-
  File:      core/Core/Assumption/Clause/Syntax.lean
  Subject:   The grammar of the pinned clause language (PERFECT-MODEL §2.1, step M₀.3a).

  A clause is a finite-domain formula. This module fixes the sorts, the values, the terms, the
  formulas, the environment shape, the clause kinds and the complete enumeration of every finite
  domain. Quantifiers are only present as bounded forms (`forallIntF`, `forallIndexF`,
  `forallSetF`); there is no unbounded quantifier constructor, so a formula outside the allowed
  fragments cannot be written. The clause kinds are the ones listed by the model, plus `old`
  snapshots, which are represented by a second environment layer (`old`).
-/
module

@[expose] public section

namespace Gabbro.Core.Assumption.Clause

/-- The finite sorts of the clause language. Every program value is bounded: integers have a
    `lo`/`hi` interval, bit-vectors have a width, arrays have a fixed index interval and a fixed
    element sort, sets range over a finite universe `Fin n`. -/
inductive ClauseSort : Type where
  | int : Int → Int → ClauseSort
  | bool : ClauseSort
  | bitvec : Nat → ClauseSort
  | array : Int → Int → ClauseSort → ClauseSort
  | finSet : Nat → ClauseSort

deriving instance DecidableEq for ClauseSort
deriving instance Repr for ClauseSort

/-- A program value. The sort tag is kept with the value so that evaluation is total and needs no
    separate typing context. Arrays store their index base together with the element values; sets
    store a duplicate-free list of universe indices. -/
inductive Val : Type where
  | int : Int → Val
  | bool : Bool → Val
  | bit : Nat → Nat → Val
  | array : Int → List Val → Val
  | set : List Nat → Val


/-- The finite domain a formula is decided over: the sorts of its free variables and, for every
    uninterpreted function, its argument-domain size and result sort. -/
structure Signature where
  vars : List ClauseSort
  funcs : List (Nat × ClauseSort)


/-- An assignment. `now` is the current snapshot, `old` the snapshot at clause entry (for `old`
    expressions), `funcs` one finite lookup table per uninterpreted function. -/
structure Env where
  now : List Val
  old : List Val
  funcs : List (List Val)


/-- The kinds of written clauses of the model, with `oldSnapshot` for `old` expressions. -/
inductive ClauseKind : Type where
  | requires
  | ensures
  | typeInvariant
  | moduleInvariant
  | lockInvariant
  | loopInvariant
  | decreases
  | oldSnapshot

deriving instance DecidableEq for ClauseKind
deriving instance Repr for ClauseKind

/-- The result of deciding a formula: either valid over the whole domain, or one concrete
    falsifying assignment. -/
inductive Decision : Type where
  | valid : Decision
  | counterexample : Env → Decision


/-- A refusal carries the clause kind and the witness that falsifies it. -/
structure Refusal where
  kind : ClauseKind
  witness : Env


/-- The acceptance decision of one written clause. -/
inductive ClauseDecision : Type where
  | accepted : ClauseDecision
  | refused : Refusal → ClauseDecision


/-- Terms of the clause language. Every quantifier appears only in `Form`, never here, and every
    variable is a plain index; the sort of a value is read from the environment at evaluation.
    Constructors are grouped by fragment: linear integer arithmetic (with `old`), booleans,
    fixed-width bit-vectors, arrays, equality with uninterpreted functions, finite sets. -/
inductive Term : Type where
  | intLit : Int → Term
  | intVar : Nat → Term
  | oldIntVar : Nat → Term
  | intAdd : Term → Term → Term
  | intNeg : Term → Term
  | intMulConst : Int → Term → Term
  | boolLit : Bool → Term
  | boolVar : Nat → Term
  | bitLit : Nat → Nat → Term
  | bitVar : Nat → Term
  | bitAdd : Term → Term → Term
  | bitNot : Term → Term
  | arrVar : Nat → Term
  | arrSelect : Term → Term → Term
  | arrStore : Term → Term → Term → Term
  | ufApp : Nat → Nat → Term → Term
  | setVar : Nat → Term
  | setEmpty : Term
  | setInsert : Term → Term → Term
  | setCard : Term → Term
  | intMul : Term → Term → Term

/-- Formulas of the clause language. The only quantifiers are `forallIntF` (bounded integer
    interval), `forallIndexF` (bounded array indices) and `forallSetF` (elements of a finite set).
    There is no general quantifier constructor: the restriction is syntactic. -/
inductive Form : Type where
  | truth : Form
  | falsity : Form
  | notF : Form → Form
  | andF : Form → Form → Form
  | orF : Form → Form → Form
  | impF : Form → Form → Form
  | eqF : Term → Term → Form
  | leF : Term → Term → Form
  | ltF : Term → Term → Form
  | memF : Term → Term → Form
  | forallIntF : Nat → Int → Int → Form → Form
  | forallIndexF : Nat → Term → Form → Form
  | forallSetF : Nat → Term → Form → Form

/-- A closed clause: a body together with the finite domain it is decided over. -/
structure Formula where
  sig : Signature
  body : Form

end Gabbro.Core.Assumption.Clause
