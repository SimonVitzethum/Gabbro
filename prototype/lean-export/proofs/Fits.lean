import Runs
/-!
# Which names a statement may use

`FitsS key L s`: with the names `L` in scope, `s` makes only new ones, writes only known ones, and what a call writes
stays apart. The grammar gives this for all that was read. `Checked` is what the translator leaves to the checker.
-/
open Spec Prog Source Means Runs

namespace Same
section
variable {K : Type} (key : Int → K)

def Here (L : List K) (x : Name) : Prop := x < desk.TOKENS ∧ key x ∈ L
def New (L : List K) (x : Option Name) : Prop := ∀ y, x = some y → y < desk.TOKENS ∧ key y ∉ L
def added (x : Option Name) : List K := x.toList.map key

/-- What a call writes stays apart, said over the texts of the names. -/
structure Loose (t : Target) (as : List Arg) : Prop where
  ways : ∀ p ∈ t.spots ++ lentOf as, ∀ x ∈ variablesOf (p.ways.map fun w => w.step.tree), ∀ q ∈ t.spots ++ lentOf as,
    key q.name ≠ key x
  once : ∀ A B C p q, as = A ++ .lent p :: B ++ .lent q :: C → (p.ways = [] ∨ q.ways = []) → key p.name ≠ key q.name

mutual
def FitsS (L : List K) : Stmt → Prop
  | .bind x _ _ => New key L x
  | .set p _ => Here key L p.name
  | .effect t _ as h => (∀ p ∈ t.spots ++ lentOf as, Here key L p.name) ∧ Loose key t as ∧ New key L (Stmt.effect t 0 as h).binds ∧ FitsH L h
  | .when _ a => FitsB L a
  | .choose _ a b => FitsB L a ∧ FitsB L b
  | .while _ _ b => FitsB L b
  | .for x _ _ b | .each x _ b => New key L x ∧ FitsB (L ++ added key x) b
  | _ => True
def FitsH (L : List K) : Handler → Prop
  | .other x b => New key L x ∧ b.ends = true ∧ FitsB (L ++ added key x) b
  | _ => True
def FitsB (L : List K) : Block → Prop
  | .of ss => ∃ E, FitsL L L ss E
/-- The names `O` stay in scope; behind the statements it is `E`. A name may go out of scope before a statement: a block
in a block has its statements in the one around it. -/
def FitsL (O : List K) : List K → List Stmt → List K → Prop
  | L, [], E => O ⊆ E ∧ E ⊆ L
  | L, s :: ss, E => ∃ L', O ⊆ L' ∧ L' ⊆ L ∧ FitsS L' s ∧ FitsL O (L' ++ added key s.binds) ss E
end

mutual
/-- A program that the checker accepts never writes the variable of a `for`; and a call is a statement only where it
fails or writes. -/
def CheckedS : Stmt → Prop
  | .effect t _ as h => (h.isNone = true → t ≠ .nobody → as.any Arg.isLent = true) ∧ CheckedH h
  | .when _ a => CheckedB a
  | .choose _ a b => CheckedB a ∧ CheckedB b
  | .while _ _ b => CheckedB b
  | .for x _ _ b | .each x _ b => (∀ y, x = some y → key y ∉ b.writes.map key) ∧ CheckedB b
  | _ => True
def CheckedH : Handler → Prop
  | .other _ b => CheckedB b
  | _ => True
def CheckedB : Block → Prop
  | .of ss => CheckedL ss
def CheckedL : List Stmt → Prop
  | [] => True
  | s :: ss => CheckedS s ∧ CheckedL ss
end
end
end Same
