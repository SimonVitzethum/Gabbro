import Lower
/-! # What statements and declarations become -/
namespace Lower
open Spec Source Prog

def type (D : desk.Desk) : Ty → Tree
  | .integer => leaf pattern.INTEGER 0
  | .bool => leaf pattern.BOOL 0
  | .unit => leaf pattern.UNIT 0
  | .list t => .node pattern.LIST 0 [type D t]
  | .named i => global D i pattern.GLOBAL

def name (x : Name) : Tree := leaf pattern.NAME x

def binder : Option Name → Tree
  | none => leaf pattern.UNUSED 0
  | some x => name x

section state
variable (D : desk.Desk)

def same (a b : Name) : Bool := decide (a < desk.TOKENS) && decide (b < desk.TOKENS) && desk.same D.t a b

/-- Of what is written, what was there before: each once, where it is written first. -/
def before (made : List Name) : List Name → List Name → List Name
  | _, [] => []
  | seen, x :: xs =>
    if made.any (same D · x) || seen.any (same D · x) || !decide (x < desk.TOKENS) then before made seen xs
    else x :: before made (seen ++ [x]) xs

/-- The variables that go through something that writes `writes` and makes `makes`. -/
def state (writes makes : List Name) : Tree := .node pattern.TUPLE 0 ((before D makes [] writes).map name)
end state

variable (D : desk.Desk) (M : Me)

/-- The value that the variable `x` has after what lies on its way got the value `new`; `done` is the way so far. -/
def changed (x : Name) (new : Tree) : List Way → List Way → Tree
  | _, [] => new
  | done, .field f :: ws => .node pattern.SET_FIELD f
      [place D M (Spot.place ⟨x, done⟩), changed x new (done ++ [.field f]) ws]
  | done, .index e :: ws => .node pattern.SET_INDEX 0
      [place D M (Spot.place ⟨x, done⟩), plain D M e, changed x new (done ++ [.index e]) ws]

def put (p : Spot) (new : Tree) : Tree := .node pattern.LET 0 [name p.name, changed D M p.name new [] p.ways]

/-- What stands around a statement: what the block does at its end, the variables of the loop around it, and what the
caller of the function gets back. -/
structure Around where
  tail : Tree
  loop : Tree
  backs : List Tree

def give (backs : List Tree) (row : Int) (new : Tree) : Tree := .node pattern.RETURN 0
  ((if M.fails then .node (if row = source.FAIL then pattern.ERROR else pattern.OK) 0 [new] else new) :: backs)

/-- What the call gives back for the places that it writes: a variable gets it at once. -/
def givenBack : Nat → List Arg → List Tree
  | _, [] => []
  | n, .value _ :: xs => givenBack (n + 1) xs
  | n, .lent p :: xs => (if p.ways.isEmpty then name p.name else leaf pattern.BACK n) :: givenBack (n + 1) xs

/-- Then the other places get theirs. -/
def putBack : Nat → List Arg → List Tree
  | _, [] => []
  | n, .value _ :: xs => putBack (n + 1) xs
  | n, .lent p :: xs => (if p.ways.isEmpty then [] else [put D M p (leaf pattern.BACK n)]) ++ putBack (n + 1) xs

/-- What goes on after a block with the state `st`. -/
def onward (leaves : Bool) (st : Tree) : Tree := if leaves then .node pattern.GO 0 [st] else st

/-- What stands around the block that a loop repeats. -/
def inLoop (A : Around) (b : Block) : Around :=
  { A with tail := onward b.leaves (state D b.writes b.makes), loop := state D b.writes b.makes }

def result : Tree := leaf pattern.RESULT 0
def failure : Tree := leaf pattern.FAILURE 0

mutual
def stmt (A : Around) : Stmt → List Tree
  | .bind x e none => [.node pattern.LET 0 [binder x, value D M e]]
  | .bind x e (some t) => [.node pattern.LET_TYPED 0 [binder x, value D M e, type D t]]
  | .set p e => [put D M p (value D M e)]
  | .effect t f args h =>
    let lending := args.any Arg.isLent
    let fails := !h.isNone
    let got := leaf (if fails then pattern.VALUE else pattern.RESULT) 0
    (if lending then .node pattern.LET 0 [.node pattern.TUPLE 0 (result :: givenBack 0 args), called D M f args] ::
        putBack D M 0 args else []) ++
    (if fails then [.node pattern.MUST 0 [if lending then result else called D M f args, handler A h,
        match t with | .bind x => binder x | _ => leaf pattern.VALUE 0]] else []) ++
    match t with
    | .bind x => if fails then [] else [.node pattern.LET 0 [binder x, result]]
    | .to p => [put D M p got]
    | .returned => [give M A.backs source.RETURN got]
    | .nobody => []
  | .ret none => [give M A.backs source.RETURN (leaf pattern.UNIT_VALUE 0)]
  | .ret (some e) => [give M A.backs source.RETURN (value D M e)]
  | .fail e => [give M A.backs source.FAIL (value D M e)]
  | .stop => [.node pattern.STOP 0 [A.loop]]
  | .again => [.node pattern.AGAIN 0 [A.loop]]
  | .when c a =>
    let st := state D a.writes a.makes
    let next := onward a.leaves st
    let first := block { A with tail := next } a
    if a.ends then [.node pattern.IF_OPEN 0 [plain D M c, first]]
    else [.node (if a.leaves then pattern.IF_NEXT else pattern.IF) 0
      [plain D M c, first, .node pattern.LINES 0 [next], st]]
  | .choose c a b =>
    let st := state D (a.writes ++ b.writes) (a.makes ++ b.makes)
    let leaves := a.leaves || b.leaves
    let next := onward leaves st
    let first := block { A with tail := next } a
    let second := block { A with tail := next } b
    if a.ends && b.ends then [.node pattern.IF_LAST 0 [plain D M c, first, second]]
    else [.node (if leaves then pattern.IF_NEXT else pattern.IF) 0 [plain D M c, first, second, st]]
  | .while c m b => [.node (pattern.WHILE + if b.leaves then 1 else 0) 0
      [plain D M c, plain D M m, block (inLoop D A b) b, state D b.writes b.makes]]
  | .for x a z b => [.node (pattern.FOR + if b.leaves then 1 else 0) 0
      [binder x, plain D M a, plain D M z, block (inLoop D A b) b, state D b.writes b.makes]]
  | .each x xs b => [.node (pattern.EACH + if b.leaves then 1 else 0) 0
      [binder x, plain D M xs, block (inLoop D A b) b, state D b.writes b.makes]]
def handler (A : Around) : Handler → Tree
  | .none => leaf 0 0
  | .pass => .node pattern.HANDLER 0 [failure, give M A.backs source.FAIL failure]
  | .other x b => .node pattern.HANDLER 0 [binder x, block A b]
def block (A : Around) : Block → Tree
  | .of ss => .node pattern.LINES 0 (stmts A ss ++ if lastEnds ss then [] else [A.tail])
def stmts (A : Around) : List Stmt → List Tree
  | [] => []
  | s :: ss => stmt A s ++ stmts A ss
end

/-! ## Declarations -/

/-- What the caller of a function gets back. -/
def lentTo (ps : List Param) : List Tree := (ps.filter Param.lent).map fun p => name p.name

def parameters (ps : List Param) : List Tree := ps.map fun p => .node pattern.PARAMETER 0 [name p.name, type D p.type]
def names (ps : List Param) : List Tree := ps.map fun p => name p.name

/-- Its value or a failure. -/
def outcome (t : Ty) : Option Ty → Tree
  | none => type D t
  | some e => .node pattern.EXCEPT 0 [type D t, type D e]

/-- What a function gives: its value or a failure, and what the caller gets back. -/
def gives (f : Function) : Tree := .node pattern.PRODUCT 0
  (outcome D f.gives f.fails :: (f.params.filter Param.lent).map fun p => type D p.type)

def self (f : Function) (circle : Bool) : Me := { item := f.item, circle := circle, fails := f.fails.isSome }

def body (f : Function) (circle : Bool) : Tree :=
  let M := self f circle
  let backs := lentTo f.params
  block D M { tail := give M backs source.RETURN (leaf pattern.UNIT_VALUE 0), loop := state D [] [], backs := backs } f.body

def function (f : Function) : Tree := .node pattern.FUNCTION 0
  [global D f.item pattern.DECLARED, .node pattern.SPACED 0 (parameters D f.params), gives D f, body D f false]

def record (i : Item) (ms : List (Name × Ty)) : Tree := .node
  (if ms.length > 24 then pattern.LARGE_RECORD else pattern.RECORD) 0
  [global D i pattern.DECLARED, .node pattern.LINES 0 (ms.map fun m => .node pattern.MEMBER_OF m.1 [type D m.2]),
    .node pattern.SETTERS 0 (ms.map fun m => .node pattern.SETTER m.1
      [global D i pattern.DECLARED, type D m.2, global D i pattern.GLOBAL])]

def union (i : Item) (cs : List (Name × List Ty)) : Tree := .node pattern.UNION 0
  [global D i pattern.DECLARED, .node pattern.LINES 0
    (cs.map fun c => .node pattern.CASE_OF c.1 (c.2.map fun t => .node pattern.CARRIED 0 [type D t]))]

def constant (i : Item) (t : Ty) (e : Expr) : Tree := .node pattern.CONSTANT 0
  [global D i pattern.DECLARED, type D t, value D { item := i, circle := false, fails := false } e]

def declaration : Decl → Tree
  | .function f => function D f
  | .record i ms => record D i ms
  | .union i cs => union D i cs
  | .constant i t e => constant D i t e

/-- Functions that call each other, all at once: for no calls inside each other nothing, for one more what stands
there. -/
def tie (first : Item) (fs : List Function) : Tree := .node pattern.TIE 0
  [global D first pattern.DECLARED,
    .node pattern.PRODUCT 0 (fs.map fun f => .node pattern.ARROWS 0
      ((f.params.map fun p => .node pattern.SPACED 0 [type D p.type]) ++ [gives D f])),
    .node pattern.TUPLE 0 (fs.map fun _ => leaf pattern.DEFAULT 0),
    .node pattern.TUPLE 0 (fs.map fun f => leaf pattern.MEMBER D.t.item[f.item]!),
    .node pattern.TUPLE 0 (fs.map fun f => .node pattern.TIED 0
      [.node pattern.SPACED 0 (names f.params), body D f true])]

/-- One of them by itself: the one behind `n` others, with one more than its measure. -/
def tied (first : Item) (n : Nat) (isLast : Bool) (f : Function) : Tree := .node pattern.TIED_FUNCTION 0
  [global D f.item pattern.DECLARED, .node pattern.SPACED 0 (parameters D f.params), gives D f,
    global D first pattern.GLOBAL, .node pattern.SPACED 0 (names f.params),
    ((f.measure.map (plain D (self f false))).getD (leaf 0 0)),
    .node pattern.PLACE 0 (List.replicate n (leaf pattern.SECOND 0) ++ if isLast then [] else [leaf pattern.FIRST 0])]

def eachTied (first : Item) : Nat → List Function → List Tree
  | _, [] => []
  | n, f :: fs => tied D first n fs.isEmpty f :: eachTied first (n + 1) fs

end Lower
