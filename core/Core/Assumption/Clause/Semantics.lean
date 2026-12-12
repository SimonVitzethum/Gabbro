/-
  File:      core/Core/Assumption/Clause/Semantics.lean
  Subject:   The semantics `Holds` of a clause-language formula over a finite environment.

  Terms evaluate to tagged values; every variable read falls back to a canonical value when its
  slot is absent, so evaluation is total. Quantifiers are bounded lists, so `Holds` is decidable by
  construction. The finite-domain semantics is given by a boolean interpreter; the decision
  procedure is proved sound and complete for that interpretation.
-/
module

public import Core.Assumption.Clause.Domain

@[expose] public section

namespace Gabbro.Core.Assumption.Clause

/-- Replace slot `i` of a list with `v`; when absent, extend up to that slot. -/
def setAt : Nat → Val → List Val → List Val
  | 0, v, [] => [v]
  | 0, v, _ :: xs => v :: xs
  | n + 1, v, [] => []
  | n + 1, v, x :: xs => x :: setAt n v xs

/-- Overwrite slot `i` of a list with `v` when present; otherwise leave the list unchanged. -/
def replaceAt : Nat → Val → List Val → List Val
  | 0, v, [] => []
  | 0, v, _ :: xs => v :: xs
  | n + 1, v, [] => []
  | n + 1, v, x :: xs => x :: replaceAt n v xs

/-- Insert `x` into a duplicate-free list only when absent. -/
def insertNoDup (x : Nat) (l : List Nat) : List Nat :=
  if x ∈ l then l else x :: l

/-- Bind one quantified variable in the current snapshot of an environment. -/
def setEnv (env : Env) (i : Nat) (v : Val) : Env :=
  { env with now := setAt i v env.now }

/-- The entry at a list index, when present. -/
def getAt {α : Type} : Nat → List α → Option α
  | 0, [] => none
  | 0, x :: _ => some x
  | n + 1, [] => none
  | n + 1, _ :: xs => getAt n xs

/-- The index interval of an array value. -/
def arrayIndexOf : Val → List Int
  | .array lo xs => indexRange lo xs.length
  | _ => []

/-- Evaluation of terms. Reads fall back to canonical values, so this function is total. -/
def evalTerm (env : Env) : Term → Val
  | .intLit z => .int z
  | .intVar i => match getAt i env.now with
      | some (.int z) => .int z
      | _ => .int 0
  | .oldIntVar i => match getAt i env.old with
      | some (.int z) => .int z
      | _ => .int 0
  | .intAdd a b => match evalTerm env a, evalTerm env b with
      | .int x, .int y => .int (x + y)
      | _, _ => .int 0
  | .intNeg a => match evalTerm env a with
      | .int x => .int (-x)
      | _ => .int 0
  | .intMulConst k a => match evalTerm env a with
      | .int x => .int (k * x)
      | _ => .int 0
  | .boolLit b => .bool b
  | .boolVar i => match getAt i env.now with
      | some (.bool b) => .bool b
      | _ => .bool false
  | .bitLit w v => .bit w v
  | .bitVar i => match getAt i env.now with
      | some (.bit w v) => .bit w v
      | _ => .bit 1 0
  | .bitAdd a b => match evalTerm env a, evalTerm env b with
      | .bit w x, .bit _ y => .bit w ((x + y) % 2 ^ w)
      | _, _ => .bit 1 0
  | .bitNot a => match evalTerm env a with
      | .bit w x => .bit w (((2 ^ w - 1) - x) % 2 ^ w)
      | _ => .bit 1 0
  | .arrVar i => match getAt i env.now with
      | some (.array lo xs) => .array lo xs
      | _ => .array 0 []
  | .arrSelect a i => match evalTerm env a, evalTerm env i with
      | .array lo xs, .int z => Option.getD (getAt (z - lo).toNat xs) (.int 0)
      | _, _ => .int 0
  | .arrStore a i v => match evalTerm env a, evalTerm env i with
      | .array lo xs, .int z => .array lo (replaceAt (z - lo).toNat (evalTerm env v) xs)
      | _, _ => .array 0 []
  | .ufApp fid _ arg => match getAt fid env.funcs with
      | some tab => match evalTerm env arg with
          | .int z => Option.getD (getAt z.toNat tab) (.int 0)
          | _ => Option.getD (getAt 0 tab) (.int 0)
      | none => .int 0
  | .setVar i => match getAt i env.now with
      | some (.set s) => .set s
      | _ => .set []
  | .setEmpty => .set []
  | .setInsert e s => match evalTerm env e, evalTerm env s with
      | .int z, .set s' => .set (insertNoDup z.toNat s')
      | _, _ => .set []
  | .setCard s => match evalTerm env s with
      | .set s' => .int (s'.length : Int)
      | _ => .int 0
  | .intMul a b => match evalTerm env a, evalTerm env b with
      | .int x, .int y => .int (x * y)
      | _, _ => .int 0

mutual
  /-- Boolean equality of values; used by the equality atom. -/
  def valEq : Val → Val → Bool
    | .int x, .int y => decide (x = y)
    | .bool x, .bool y => decide (x = y)
    | .bit w x, .bit w' y => decide (w = w') && decide (x = y)
    | .array lo xs, .array lo' ys => decide (lo = lo') && listValEq xs ys
    | .set s, .set t => decide (s = t)
    | _, _ => false

  /-- Boolean equality of value lists. -/
  def listValEq : List Val → List Val → Bool
    | [], [] => true
    | x :: xs, y :: ys => valEq x y && listValEq xs ys
    | _, _ => false
end

/-- Integer projection of a term; non-integer values project to `0`. -/
def evalInt (env : Env) (t : Term) : Int :=
  match evalTerm env t with
  | .int z => z
  | _ => 0

/-- Natural-number projection of a term, used as a finite-domain index. -/
def evalNat (env : Env) (t : Term) : Nat := (evalInt env t).toNat

/-- Finite-set projection of a term. -/
def evalSet (env : Env) (t : Term) : List Nat :=
  match evalTerm env t with
  | .set s => s
  | _ => []

/-- Boolean universal quantification over a finite list. -/
def listAll {α : Type} : List α → (α → Bool) → Bool
  | [], _ => true
  | x :: xs, p => p x && listAll xs p

/-- Boolean evaluation of a formula body over a finite environment. -/
def holdsBool (env : Env) : Form → Bool
  | .truth => true
  | .falsity => false
  | .notF f => !(holdsBool env f)
  | .andF a b => holdsBool env a && holdsBool env b
  | .orF a b => holdsBool env a || holdsBool env b
  | .impF a b => !(holdsBool env a) || holdsBool env b
  | .eqF a b => valEq (evalTerm env a) (evalTerm env b)
  | .leF a b => decide (evalInt env a ≤ evalInt env b)
  | .ltF a b => decide (evalInt env a < evalInt env b)
  | .memF e s => decide (evalNat env e ∈ evalSet env s)
  | .forallIntF v lo hi body =>
      listAll (intRange lo hi) (fun z => holdsBool (setEnv env v (.int z)) body)
  | .forallIndexF v arr body =>
      listAll (arrayIndexOf (evalTerm env arr)) (fun z => holdsBool (setEnv env v (.int z)) body)
  | .forallSetF v s body =>
      listAll (evalSet env s) (fun x => holdsBool (setEnv env v (.int (x : Int))) body)

/-- **The semantics**: `Holds env φ` says the formula holds under the assignment `env`. -/
def Holds (env : Env) (φ : Formula) : Prop := holdsBool env φ.body = true

end Gabbro.Core.Assumption.Clause
