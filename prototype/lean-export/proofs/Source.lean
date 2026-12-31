import Spec
import Prog.source
/-!
# The source trees

What the program knows of a declaration after it read it: expressions, types, statements and declarations. A variable
and a member are said by a token that names them, a declaration by its number. `tree` says how they lie in the words.
-/
namespace Source
open Spec Prog

abbrev Name := Int
abbrev Item := Int

mutual
/-- Parts and signs in turn. -/
inductive Expr where
  | of (parts : List Part)
inductive Part where
  /-- A sign, by its row in `source` counted from `PLUS`. -/
  | sign (s : Fin 18)
  | number (t : Name)
  | code (c : Int)
  | yes
  | no
  | not (p : Part)
  | group (e : Expr)
  | array (xs : List Expr)
  | repeated (x n : Expr)
  | bytes (cs : List Int)
  | case (c : Name) (xs : List Expr)
  | place (p : Place)
  | call (f : Item) (args : List Expr)
  | made (r : Item) (fields : List Field)
/-- A variable, or a constant where `isGlobal`, and the steps into it. -/
inductive Place where
  | of (isGlobal : Bool) (root : Int) (steps : List Step)
inductive Step where
  | field (f : Name)
  | index (e : Expr)
  | range (a b : Expr)
inductive Field where
  | of (f : Name) (e : Expr)
end

def leaf (row value : Int) : Tree := .node row value []

mutual
def Expr.tree : Expr → Tree
  | .of ps => .node source.EXPRESSION 0 (partTrees ps)
def partTrees : List Part → List Tree
  | [] => []
  | p :: ps => p.tree :: partTrees ps
def exprTrees : List Expr → List Tree
  | [] => []
  | e :: es => e.tree :: exprTrees es
def Part.tree : Part → Tree
  | .sign s => leaf (source.PLUS + s.val) 0
  | .number t => leaf source.NUMBER t
  | .code c => leaf source.CODE c
  | .yes => leaf source.TRUE 0
  | .no => leaf source.FALSE 0
  | .not p => .node source.NOT 0 [p.tree]
  | .group e => .node source.GROUP 0 [e.tree]
  | .array xs => .node source.ARRAY 0 (exprTrees xs)
  | .repeated x n => .node source.REPEAT 0 [x.tree, n.tree]
  | .bytes cs => .node source.BYTES 0 (cs.map (leaf source.CODE))
  | .case c xs => .node source.CASE c (exprTrees xs)
  | .place p => p.tree
  | .call f args => .node source.CALL f (exprTrees args)
  | .made r fs => .node source.MADE r (fieldTrees fs)
def Place.tree : Place → Tree
  | .of g x steps => .node source.PLACE 0 (leaf (if g then source.GLOBAL else source.VARIABLE) x :: stepTrees steps)
def stepTrees : List Step → List Tree
  | [] => []
  | s :: ss => s.tree :: stepTrees ss
def Step.tree : Step → Tree
  | .field f => leaf source.FIELD f
  | .index e => .node source.INDEX 0 [e.tree]
  | .range a b => .node source.RANGE 0 [a.tree, b.tree]
def fieldTrees : List Field → List Tree
  | [] => []
  | .of f e :: fs => .node source.FIELD_IS f [e.tree] :: fieldTrees fs
end

/-- A sign from `EQUAL` on. -/
def Part.isSign : Part → Bool
  | .sign s => 10 ≤ s.val
  | _ => false

mutual
/-- Whether an expression says something: such a sign stands in it, or its only part says something. -/
def Expr.isClaim : Expr → Bool
  | .of ps => ps.any Part.isSign || oneClaim ps
def oneClaim : List Part → Bool
  | [p] => p.isClaim
  | _ => false
def Part.isClaim : Part → Bool
  | .not _ => true
  | .group e => e.isClaim
  | _ => false
end

/-- A step to one field or one value. -/
inductive Way where
  | field (f : Name)
  | index (e : Expr)

def Way.step : Way → Step
  | .field f => .field f
  | .index e => .index e

/-- A place that is written: a variable and the way into it. -/
structure Spot where
  name : Name
  ways : List Way

def Spot.place (p : Spot) : Place := .of false p.name (p.ways.map Way.step)
def Spot.tree (p : Spot) : Tree := p.place.tree

/-- What a function gets: a value, or a place that it writes. -/
inductive Arg where
  | value (e : Expr)
  | lent (p : Spot)

def Arg.isLent : Arg → Bool
  | .value _ => false
  | .lent _ => true

def Arg.tree : Arg → Tree
  | .value e => e.tree
  | .lent p => .node source.LENT 0 [p.tree]

def callTree (f : Item) (args : List Arg) : Tree := .node source.CALL f (args.map Arg.tree)

inductive Ty where
  | integer | bool | unit
  | list (t : Ty)
  /-- A record or a union. -/
  | named (i : Item)

def Ty.tree : Ty → Tree
  | .integer => leaf source.INTEGER 0
  | .bool => leaf source.BOOL 0
  | .unit => leaf source.UNIT 0
  | .list t => .node source.LIST 0 [t.tree]
  | .named i => leaf source.NAMED i

/-- A new variable, or `_`. -/
def binder : Option Name → Tree
  | none => leaf source.UNUSED 0
  | some x => leaf source.VARIABLE x

/-- What gets the value of a call: nobody, a new variable, a place, or the caller. -/
inductive Target where
  | nobody
  | bind (x : Option Name)
  | to (p : Spot)
  | returned

def Target.tree : Target → Tree
  | .nobody => leaf source.NOTHING 0
  | .bind x => .node source.BIND 0 [binder x]
  | .to p => .node source.TO 0 [p.tree]
  | .returned => leaf source.RETURNED 0

mutual
inductive Stmt where
  | bind (x : Option Name) (e : Expr) (t : Option Ty)
  | set (p : Spot) (e : Expr)
  /-- A call that fails or writes. -/
  | effect (t : Target) (f : Item) (args : List Arg) (h : Handler)
  | ret (e : Option Expr)
  | fail (e : Expr)
  | stop
  | again
  | when (c : Expr) (a : Block)
  | choose (c : Expr) (a b : Block)
  | while (c m : Expr) (b : Block)
  | for (x : Option Name) (a z : Expr) (b : Block)
  | each (x : Option Name) (xs : Expr) (b : Block)
/-- When the call fails: it cannot; the function fails with the same; or a block runs. -/
inductive Handler where
  | none
  | pass
  | other (x : Option Name) (b : Block)
inductive Block where
  | of (ss : List Stmt)
end

def Handler.isNone : Handler → Bool
  | .none => true
  | _ => false

mutual
def Stmt.tree : Stmt → Tree
  | .bind x e t => .node source.LET 0 (binder x :: e.tree :: (t.map Ty.tree).toList)
  | .set p e => .node source.SET 0 [p.tree, e.tree]
  | .effect t f args h => .node source.DO 0 [t.tree, callTree f args, h.tree]
  | .ret e => .node source.RETURN 0 (e.map Expr.tree).toList
  | .fail e => .node source.FAIL 0 [e.tree]
  | .stop => leaf source.BREAK 0
  | .again => leaf source.CONTINUE 0
  | .when c a => .node source.IF 0 [c.tree, a.tree]
  | .choose c a b => .node source.IF 0 [c.tree, a.tree, b.tree]
  | .while c m b => .node source.WHILE 0 [c.tree, m.tree, b.tree]
  | .for x a z b => .node source.FOR 0 [binder x, a.tree, z.tree, b.tree]
  | .each x xs b => .node source.EACH 0 [binder x, xs.tree, b.tree]
def Handler.tree : Handler → Tree
  | .none => leaf source.NOTHING 0
  | .pass => leaf source.PASS 0
  | .other x b => .node source.ELSE 0 [binder x, b.tree]
def Block.tree : Block → Tree
  | .of ss => .node source.BLOCK 0 (stmtTrees ss)
def stmtTrees : List Stmt → List Tree
  | [] => []
  | s :: ss => s.tree :: stmtTrees ss
end

mutual
/-- Whether what follows never runs. -/
def Stmt.ends : Stmt → Bool
  | .ret _ | .fail _ | .stop | .again | .effect .returned .. => true
  | .choose _ a b => a.ends && b.ends
  | _ => false
def Block.ends : Block → Bool
  | .of ss => lastEnds ss
def lastEnds : List Stmt → Bool
  | [] => false
  | [s] => s.ends
  | _ :: ss => lastEnds ss
end

mutual
/-- Whether something in it leaves the block it stands in; a loop inside that is left counts as well. -/
def Stmt.leaves : Stmt → Bool
  | .ret _ | .fail _ | .stop | .again | .effect .returned .. => true
  | .effect _ _ _ h => h.leaves
  | .when _ a => a.leaves
  | .choose _ a b => a.leaves || b.leaves
  | .while _ _ b | .for _ _ _ b | .each _ _ b => b.leaves
  | _ => false
def Handler.leaves : Handler → Bool
  | .none => false
  | _ => true
def Block.leaves : Block → Bool
  | .of ss => anyLeaves ss
def anyLeaves : List Stmt → Bool
  | [] => false
  | s :: ss => s.leaves || anyLeaves ss
end

def Arg.writes : Arg → List Name
  | .value _ => []
  | .lent p => [p.name]
def Target.writes : Target → List Name
  | .to p => [p.name]
  | _ => []
def Target.makes : Target → List Name
  | .bind x => x.toList
  | _ => []

mutual
/-- The variables that it writes, in the order of the text. -/
def Stmt.writes : Stmt → List Name
  | .set p _ => [p.name]
  | .effect t _ args h => t.writes ++ args.flatMap Arg.writes ++ h.writes
  | .when _ a => a.writes
  | .choose _ a b => a.writes ++ b.writes
  | .while _ _ b | .for _ _ _ b | .each _ _ b => b.writes
  | _ => []
def Handler.writes : Handler → List Name
  | .other _ b => b.writes
  | _ => []
def Block.writes : Block → List Name
  | .of ss => allWrites ss
def allWrites : List Stmt → List Name
  | [] => []
  | s :: ss => s.writes ++ allWrites ss
end

mutual
/-- The variables that it makes. -/
def Stmt.makes : Stmt → List Name
  | .bind x _ _ => x.toList
  | .effect t _ _ h => t.makes ++ h.makes
  | .when _ a => a.makes
  | .choose _ a b => a.makes ++ b.makes
  | .while _ _ b => b.makes
  | .for x _ _ b | .each x _ b => x.toList ++ b.makes
  | _ => []
def Handler.makes : Handler → List Name
  | .other x b => x.toList ++ b.makes
  | _ => []
def Block.makes : Block → List Name
  | .of ss => allMakes ss
def allMakes : List Stmt → List Name
  | [] => []
  | s :: ss => s.makes ++ allMakes ss
end

/-- A parameter; the caller gets it back where it is lent. -/
structure Param where
  name : Name
  type : Ty
  lent : Bool

def Param.tree (p : Param) : Tree := .node (if p.lent then source.LENT_PARAMETER else source.PARAMETER) p.name [p.type.tree]

structure Function where
  item : Item
  params : List Param
  gives : Ty
  fails : Option Ty
  measure : Option Expr
  body : Block

def orNothing (t : Option Tree) : Tree := t.getD (leaf source.NOTHING 0)

def Function.tree (f : Function) : Tree := .node source.FUNCTION f.item
  [.node source.PARAMETERS 0 (f.params.map Param.tree), f.gives.tree, orNothing (f.fails.map Ty.tree),
    orNothing (f.measure.map Expr.tree), f.body.tree]

/-- A declaration that stands by itself. -/
inductive Decl where
  | function (f : Function)
  | record (i : Item) (members : List (Name × Ty))
  | union (i : Item) (cases : List (Name × List Ty))
  | constant (i : Item) (t : Ty) (e : Expr)

def Decl.tree : Decl → Tree
  | .function f => f.tree
  | .record i ms => .node source.RECORD i (ms.map fun m => .node source.MEMBER m.1 [m.2.tree])
  | .union i cs => .node source.UNION i (cs.map fun c => .node source.CASE_OF c.1 (c.2.map Ty.tree))
  | .constant i t e => .node source.CONSTANT i [t.tree, e.tree]

end Source
