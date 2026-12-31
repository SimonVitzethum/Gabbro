import Source
import Prog.lower.names
import Prog.pattern
/-!
# What each source tree becomes

`D` is what is known of the program, `M` which function is written. Every name stands with all that it needs in front.
-/
namespace Lower
open Spec Source Prog

/-- The function that is written: whether it belongs to a group that calls each other, and whether it fails. -/
structure Me where
  item : Item
  circle : Bool
  fails : Bool

variable (D : desk.Desk) (M : Me)

/-- A declaration: `_root_.Prog.«module».«name»`, or without `_root_` where it is declared. -/
def global (item row : Int) : Tree := .node row D.t.module[D.t.file_of[item]!]! [leaf pattern.NAME D.t.item[item]!]

/-- Whether a function belongs to the group that is written. -/
def isMember (item : Int) : Bool :=
  decide (M.circle = true ∧ (item < desk.ITEMS ∧ M.item < desk.ITEMS) ∧ D.t.file_of[M.item]! < desk.FILES ∧
    D.t.first[D.t.file_of[M.item]!]! ≤ item ∧
    item < (if D.t.file_of[M.item]! + 1 < D.t.files then D.t.first[D.t.file_of[M.item]! + 1]! else D.t.items) ∧
    D.low[item]! = D.low[M.item]!)

def root (isGlobal : Bool) (x : Int) : Tree := if isGlobal then global D x pattern.GLOBAL else leaf pattern.NAME x

/-- The function that is called; one of the group that is written goes by its place in it. -/
def callee (f : Int) : Tree := if isMember D M f then leaf pattern.MEMBER D.t.item[f]! else global D f pattern.GLOBAL

mutual
/-- An expression that says something: as it is. -/
def plain : Expr → Tree
  | .of ps => .node pattern.SPACED 0 (parts ps)
/-- An expression as a value: in brackets, and a claim is decided. -/
def value : Expr → Tree
  | .of ps => .node (if (Expr.of ps).isClaim then pattern.DECIDED else pattern.GROUP) 0 (parts ps)
def parts : List Part → List Tree
  | [] => []
  | p :: ps => part p :: parts ps
def values : List Expr → List Tree
  | [] => []
  | e :: es => value e :: values es
def part : Part → Tree
  | .sign s => leaf (pattern.PLUS + s.val) 0
  | .number t => leaf pattern.TOKEN t
  | .code c => leaf pattern.DECIMAL c
  | .yes => leaf pattern.TRUE 0
  | .no => leaf pattern.FALSE 0
  | .not p => .node pattern.NOT 0 [part p]
  | .group e => .node pattern.GROUP 0 [plain e]
  | .array xs => .node pattern.LIST_OF 0 (values xs)
  | .repeated x n => .node pattern.REPEAT 0 [value x, value n]
  | .bytes cs => .node pattern.LIST_OF 0 (cs.map (leaf pattern.DECIMAL))
  | .case c xs => .node pattern.CASE c (values xs)
  | .place p => place p
  | .call f args => .node pattern.GROUP 0 (callee D M f :: values args)
  | .made r fs => .node pattern.MADE 0 [.node pattern.FIELDS 0 (fields fs), global D r pattern.GLOBAL]
def place : Place → Tree
  | .of g x ss => .node pattern.PLACE 0 (root D g x :: steps ss)
def steps : List Step → List Tree
  | [] => []
  | s :: ss => step s :: steps ss
def step : Step → Tree
  | .field f => leaf pattern.FIELD f
  | .index e => .node pattern.INDEX 0 [plain e]
  | .range a b => .node pattern.RANGE 0 [plain a, plain b]
def fields : List Field → List Tree
  | [] => []
  | .of f e :: fs => .node pattern.FIELD_IS f [value e] :: fields fs
end

def argument : Arg → Tree
  | .value e => value D M e
  | .lent p => .node pattern.GROUP 0 [place D M p.place]
/-- A call that may write places for its caller. -/
def called (f : Item) (args : List Arg) : Tree := .node pattern.GROUP 0 (callee D M f :: args.map (argument D M))

end Lower
