module

public import Core.Sicherheit.Ref.Machine
public import Core.Sicherheit.Ref.Properties

/-
  The surface forms of B36 (cryptographic hygiene) in the reference vocabulary. A key carries its
  purpose in its type, a nonce is a linear cell, a MAC comparison is a separate form with a fixed
  cost, a key reaches low storage only through `wrap`, and an algorithm is chosen at compile time
  or from a declared allow-list. The two misspellings are kept in the same family so that the
  checker's refusal is a decision over the form, never a warning and never a user proof.
-/

@[expose] public section

namespace Gabbro.Core.Crypto

open Gabbro.Core.Ref

/-- The purpose of a key. Two keys of different purposes have different types. -/
abbrev Purpose := Nat

/-- The origin of a value that could choose an algorithm. An outside answer is never admissible. -/
inductive Origin where
  | compileTime
  | allowList
  | outside
  deriving DecidableEq, Repr

/-- Where a nonce comes from: a counter or a named random-source catalogue row. -/
inductive NonceSource where
  | counter
  | randomRow
  deriving DecidableEq, Repr

/-- One cryptographic form. Constructors follow the five rules of B36; the three refused
    spellings name the decisions the checker must make. -/
inductive CryptoForm where
  | keyOfPurpose (purpose : Purpose)
  | nonceFromCounter
  | nonceFromRandomRow
  | cryptoOperation (purpose : Purpose)
  | purposeMismatch (keyPurpose operationPurpose : Purpose)
  | ctEq
  | macEquality
  | wrap
  | algorithmFromCompileTime
  | algorithmFromAllowList
  | algorithmFromOutside
  deriving DecidableEq, Repr

/-- The facts the checker decides for one use of a form. Textual facts (purpose, nonce source,
    algorithm origin, allow-list membership, wrapped label) and facts read from the reference
    state (cell kinds, purposes, liveness, seen nonces) are both decided; no run-time check and
    no premise of the program is involved. -/
structure CheckEnv where
  state : Ref.State
  ctx : Ref.Ctx
  key : Ref.Cap
  nonce : Option Ref.Loc
  purpose : Purpose
  source : NonceSource
  algorithmOrigin : Origin
  algorithmAllowed : Bool
  outsideAlgorithm : Option Ref.Msg
  compared : Ref.Loc
  dest : Ref.Loc
  wrappedLabel : Ref.Label
  duration : Nat

/-- The label of a key cell: keys are high, so a key never reaches a low cell by data flow. -/
def keyLabel : Ref.Label := 1

/-- The fixed cost of a constant-time comparison. It is a constant of the form, not a function
    of the compared values. -/
def ctEqCost : Nat := 32

/-- The cell named by the key handle, if any. -/
def keyCell (e : CheckEnv) : Option Ref.Cell := e.state.cells e.key.loc

/-- The handle names a live key cell of exactly the written purpose. -/
def keyUsable (e : CheckEnv) (purpose : Purpose) : Prop :=
  match keyCell e with
  | none => False
  | some cell => cell.kind = .key ∧ cell.purpose = purpose ∧ cell.state = .live

/-- The handle names some live key cell, used by `wrap` with a key-encryption key. -/
def keyUsableAny (e : CheckEnv) : Prop :=
  match keyCell e with
  | none => False
  | some cell => cell.kind = .key ∧ cell.state = .live

/-- The nonce cell is live, is a nonce, and this value has not been used with this key. -/
def nonceFresh (e : CheckEnv) : Prop :=
  match e.nonce with
  | none => False
  | some n =>
      match e.state.cells n with
      | none => False
      | some cell => cell.kind = .nonce ∧ (e.key.loc, e.state.word n) ∉ e.state.noncesSeen

/-- The wrap destination is a live cell, released at the low label. -/
def wrapTarget (e : CheckEnv) : Prop :=
  match e.state.cells e.dest with
  | none => False
  | some cell => cell.state = .live ∧ e.wrappedLabel = 0

/-- The compared value is ordinary data, never a key. -/
def comparedIsData (e : CheckEnv) : Prop :=
  match e.state.cells e.compared with
  | none => False
  | some cell => cell.kind ≠ .key

/-- An algorithm is admitted when no outside answer chose it and an allow-listed choice is
    really on the declared list. -/
def algorithmAdmissible (e : CheckEnv) : Prop :=
  e.algorithmOrigin ≠ .outside ∧
    (e.algorithmOrigin = .allowList → e.algorithmAllowed = true)

/-- The outside answer recorded by a crypto step. An admitted algorithm never records one. -/
def algorithmFrom (e : CheckEnv) : Option Ref.Msg :=
  match e.algorithmOrigin with
  | .outside => e.outsideAlgorithm
  | _ => none

/-- The inventory key of a form, used by the registry and the inventory together. -/
def cryptoInventoryKey : CryptoForm → String
  | .keyOfPurpose .. => "further.crypto.key"
  | .nonceFromCounter | .nonceFromRandomRow => "further.crypto.nonce"
  | .cryptoOperation .. => "further.crypto.operation"
  | .purposeMismatch .. => "further.crypto.key"
  | .ctEq => "further.crypto.ctEq"
  | .macEquality => "further.crypto.ctEq"
  | .wrap => "further.crypto.wrap"
  | .algorithmFromCompileTime | .algorithmFromAllowList | .algorithmFromOutside =>
      "further.crypto.algorithm"

/-- A stable number per form, so the registry never relies on evaluating a decision over syntax. -/
def cryptoFormCode : CryptoForm → Nat
  | .keyOfPurpose .. => 0
  | .nonceFromCounter => 1
  | .nonceFromRandomRow => 2
  | .cryptoOperation .. => 3
  | .purposeMismatch .. => 4
  | .ctEq => 5
  | .macEquality => 6
  | .wrap => 7
  | .algorithmFromCompileTime => 8
  | .algorithmFromAllowList => 9
  | .algorithmFromOutside => 10

/-- The forms that have an admitted spelling. -/
def admittedForm : CryptoForm → Bool
  | .purposeMismatch .. | .macEquality | .algorithmFromOutside => false
  | _ => true

end Gabbro.Core.Crypto
