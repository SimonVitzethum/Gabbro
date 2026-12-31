import Means
import Prog.desk
import Nodes
/-!
# What a Gabbro program computes

Over the source trees. A variable lives to the end of the block that makes it; a place is found before the call whose
value it gets; a call writes its places one after the other. Where the measure of a loop does not fall the run is
`lost`: the checker proves that this never happens.
-/
namespace Runs
open Spec Prog Source Means

/-- How a run goes on: with what follows; out of the loop; with its next pass; out of the function. -/
inductive Done (K V : Type) where
  | go (ρ : Store K V)
  | stop (ρ : Store K V)
  | again (ρ : Store K V)
  | ret (v : V) (ρ : Store K V)
  | lost

section
variable {K V : Type} [DecidableEq K]

def Done.then (x : Done K V) (f : Store K V → Done K V) : Done K V :=
  match x with
  | .go ρ => f ρ
  | y => y
def Done.map (f : Store K V → Store K V) : Done K V → Done K V
  | .go ρ => .go (f ρ)
  | .stop ρ => .stop (f ρ)
  | .again ρ => .again (f ρ)
  | .ret v ρ => .ret v (f ρ)
  | .lost => .lost

def repeated (m : Store K V → Int) (c : Store K V → Bool) (f : Store K V → Done K V) (ρ : Store K V) : Done K V :=
  if c ρ then
    match f ρ with
    | .go σ | .again σ => if (m σ).toNat < (m ρ).toNat then repeated m c f σ else .lost
    | .stop σ => .go σ
    | y => y
  else .go ρ
termination_by (m ρ).toNat

/-- One pass for each value. -/
def through {α : Type} (f : α → Store K V → Done K V) : List α → Store K V → Done K V
  | [], ρ => .go ρ
  | x :: xs, ρ => match f x ρ with
    | .go σ | .again σ => through f xs σ
    | .stop σ => .go σ
    | y => y

/-- `a`, `a + 1`, … up to `z`. -/
def upTo (a z : Int) : List Int := (List.range (z - a).toNat).map fun n : Nat => a + (n : Int)

variable (I : Sem K V) (key : Int → K) (D : desk.Desk)

/-- The full name of a declaration: its module and its own. -/
def full (f : Item) : K × K := (key D.t.module[D.t.file_of[f]!]!, key D.t.item[f]!)

mutual
def expr (ρ : Store K V) : Expr → V
  | .of ps => I.row (parts ρ ps)
def parts (ρ : Store K V) : List Part → List (V ⊕ Fin 18)
  | [] => []
  | p :: ps => part ρ p :: parts ρ ps
def exprs (ρ : Store K V) : List Expr → List V
  | [] => []
  | e :: es => expr ρ e :: exprs ρ es
def part (ρ : Store K V) : Part → V ⊕ Fin 18
  | .sign s => .inr s
  | .number t => .inl (I.number (key t))
  | .code c => .inl (I.int c)
  | .yes => .inl (I.truth true)
  | .no => .inl (I.truth false)
  | .not p => .inl (I.not ((part ρ p).elim id fun _ => I.unit))
  | .group e => .inl (expr ρ e)
  | .array xs => .inl (I.list (exprs ρ xs))
  | .repeated x n => .inl (I.repeated (expr ρ x) (expr ρ n))
  | .bytes cs => .inl (I.list (cs.map I.int))
  | .case c xs => .inl (I.case (key c) (exprs ρ xs))
  | .place p => .inl (place ρ p)
  | .call f args => .inl (I.call (full key D f) (exprs ρ args)).1
  | .made r fs => .inl (I.made (full key D r) (fields ρ fs))
def place (ρ : Store K V) : Place → V
  | .of true x ss => steps ρ ss (I.const (full key D x))
  | .of false x ss => steps ρ ss (ρ (key x))
def steps (ρ : Store K V) : List Step → V → V
  | [], v => v
  | s :: ss, v => steps ρ ss (step ρ s v)
def step (ρ : Store K V) : Step → V → V
  | .field f, v => I.field v (key f)
  | .index e, v => I.index v (expr ρ e)
  | .range a b, v => I.range v (expr ρ a) (expr ρ b)
def fields (ρ : Store K V) : List Field → List (K × V)
  | [] => []
  | .of f e :: fs => (key f, expr ρ e) :: fields ρ fs
end

/-- Where a place is: its variable, and the fields and numbers on the way. -/
structure Where (K V : Type) where
  name : K
  way : List (K ⊕ V)

def way (ρ : Store K V) : Way → K ⊕ V
  | .field f => .inl (key f)
  | .index e => .inr (expr I key D ρ e)
def spot (ρ : Store K V) (p : Spot) : Where K V := ⟨key p.name, p.ways.map (way I key D ρ)⟩

/-- `x` with `new` at the end of the way. -/
def updated (new : V) : List (K ⊕ V) → V → V
  | [], _ => new
  | .inl f :: ws, x => I.setField x f (updated new ws (I.field x f))
  | .inr i :: ws, x => I.setIndex x i (updated new ws (I.index x i))
def Where.write (w : Where K V) (new : V) (ρ : Store K V) : Store K V := ρ.set w.name (updated I new w.way (ρ w.name))
def writeAll : List (Where K V) → List V → Store K V → Store K V
  | [], _, ρ => ρ
  | w :: ws, vs, ρ => writeAll ws vs.tail (w.write I (vs.headD I.unit) ρ)

def arg (ρ : Store K V) : Arg → V
  | .value e => expr I key D ρ e
  | .lent p => place I key D ρ p.place

def Store.bind (ρ : Store K V) (x : Option Name) (v : V) : Store K V :=
  match x with
  | none => ρ
  | some x => ρ.set (key x) v
/-- The variable `x` is gone; what `ρ` knew by its name counts again. -/
def Done.end (y : Done K V) (x : Option Name) (ρ : Store K V) : Done K V :=
  match x with
  | none => y
  | some x => y.map fun σ => σ.set (key x) (ρ (key x))

/-- The variable that a statement makes for those behind it. -/
def _root_.Source.Stmt.binds : Stmt → Option Name
  | .bind x _ _ => x
  | .effect (.bind x) _ _ _ => x
  | _ => none

variable (fails : Bool)

/-- What the function gives; `ok` where it can fail. -/
def given (v : V) : V := if fails then I.ok v else v
/-- What it gives when it fails. -/
def raised (v : V) : V := if fails then I.error v else v

/-- What becomes of the value of a call. -/
def finish (ρ : Store K V) (t : Target) (v : V) (σ : Store K V) : Done K V :=
  match t with
  | .nobody => .go σ
  | .bind x => .go (Store.bind key σ x v)
  | .to p => .go ((spot I key D ρ p).write I v σ)
  | .returned => .ret (given I fails v) σ

mutual
def stmt : Stmt → Store K V → Done K V
  | .bind x e _, ρ => .go (Store.bind key ρ x (expr I key D ρ e))
  | .set p e, ρ => .go ((spot I key D ρ p).write I (expr I key D ρ e) ρ)
  | .effect t f args h, ρ =>
    let got := I.call (full key D f) (args.map (arg I key D ρ))
    let σ := writeAll I ((lentOf args).map (spot I key D ρ)) got.2 ρ
    match h.isNone, I.either got.1 with
    | true, _ => finish I key D fails ρ t got.1 σ
    | false, .ok v => finish I key D fails ρ t v σ
    | false, .error e => handler h e σ
  | .ret none, ρ => .ret (given I fails I.unit) ρ
  | .ret (some e), ρ => .ret (given I fails (expr I key D ρ e)) ρ
  | .fail e, ρ => .ret (raised I fails (expr I key D ρ e)) ρ
  | .stop, ρ => .stop ρ
  | .again, ρ => .again ρ
  | .when c a, ρ => if I.isTrue (expr I key D ρ c) then block a ρ else .go ρ
  | .choose c a b, ρ => if I.isTrue (expr I key D ρ c) then block a ρ else block b ρ
  | .while c m b, ρ => repeated (fun ρ => I.toInt (expr I key D ρ m)) (fun ρ => I.isTrue (expr I key D ρ c)) (block b) ρ
  | .for x a z b, ρ => through (fun i ρ => Done.end key (block b (Store.bind key ρ x (I.int i))) x ρ)
      (upTo (I.toInt (expr I key D ρ a)) (I.toInt (expr I key D ρ z))) ρ
  | .each x xs b, ρ => through (fun v ρ => Done.end key (block b (Store.bind key ρ x v)) x ρ) (I.elems (expr I key D ρ xs)) ρ
/-- The call failed with `e`. -/
def handler : Handler → V → Store K V → Done K V
  | .none, _, ρ => .go ρ
  | .pass, e, ρ => .ret (raised I fails e) ρ
  | .other x b, e, ρ => Done.end key (block b (Store.bind key ρ x e)) x ρ
def block : Block → Store K V → Done K V
  | .of ss, ρ => stmts ss ρ
def stmts : List Stmt → Store K V → Done K V
  | [], ρ => .go ρ
  | s :: ss, ρ => Done.end key ((stmt s ρ).then (stmts ss)) s.binds ρ
end

/-- A function: its value and what the caller gets back; `none` where the run is lost. -/
def function (f : Function) (vs : List V) : Option (V × List V) :=
  let back := fun σ : Store K V => (f.params.filter Param.lent).map fun p => σ (key p.name)
  match block I key D f.fails.isSome f.body (Store.sets I.unit (fun _ => I.unit) (f.params.map fun p => key p.name) vs) with
  | .go σ => some (given I f.fails.isSome I.unit, back σ)
  | .ret v σ => some (v, back σ)
  | _ => none

end
end Runs
