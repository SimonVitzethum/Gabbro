module

public import Core.Lang.M0a.Forms.Core
public import Core.Staged.Decl.PrintDecl
public import Core.Staged.Decl.PrintText
public import Core.Trusted.Decl.Elaborate

/-
  Core text as a tree: the lines a program of the minimal language is translated to, with numbered registers and nested
  blocks. As in the abstract syntax, every line carries the lines after it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- An expression of the core text over numbered registers. -/
inductive KExpr where
  | lit (n : Nat)
  | reg (r : Nat)
  | bin (o : ArithOp) (a b : KExpr)
  deriving DecidableEq

/-- The instruction lines a program of the minimal language needs. -/
inductive Atom where
  /-- The template has no test of the index. -/
  | load (x a i : Nat)
  /-- The template has no test of the index. -/
  | store (a i v : Nat)
  /-- The template's mark of an allocation also stands for a size of zero words. -/
  | allocS (a s w : Nat)
  /-- The template leaves the contents to the line `erase` before it. -/
  | free (a : Nat)
  | send (z v c : Nat)
  | ask (z : Nat)
  | take (m p : Nat)
  | present (h m : Nat)
  /-- The template carries the mark `use` of the question. -/
  | payload (x m : Nat)
  | assert (r : Nat)
  | stop
  /-- A line of a thin form. -/
  | more (x : Extra) (h : x.on = true)
  deriving DecidableEq

/-- Lines of core text. -/
inductive KCode where
  | done
  /-- `r = e` -/
  | set (r : Nat) (e : KExpr) (k : KCode)
  | atom (a : Atom) (k : KCode)
  /-- `if r {`, `t`, `}` -/
  | cond (r : Nat) (t k : KCode)
  /-- `if r {`, `t`, `} else {`, `e`, `}` -/
  | alt (r : Nat) (t e k : KCode)
  /-- `while r {`, `b`, `}` -/
  | loop (r : Nat) (b k : KCode)
  deriving DecidableEq

/-- The lines `a`, then the lines `b`. -/
def KCode.app : KCode → KCode → KCode
  | .done, b => b
  | .set r e k, b => .set r e (k.app b)
  | .atom a k, b => .atom a (k.app b)
  | .cond r t k, b => .cond r t (k.app b)
  | .alt r t e k, b => .alt r t e (k.app b)
  | .loop r t k, b => .loop r t (k.app b)

/-- The sign of an operation. -/
def opSign : ArithOp → Char
  | .add => '+' | .sub => '-' | .mul => '*' | .div => '/' | .mod => '%' | .eq => '=' | .lt => '<' | .land => '&'
  | .lor => '|'

/-- An expression inside another one: with parentheses around an operation. -/
def KExpr.text : KExpr → List Char
  | .lit n => decimal n
  | .reg r => regName r
  | .bin o a b => '(' :: a.text ++ (' ' :: opSign o :: ' ' :: b.text) ++ [')']

/-- The most `(` open at one place of an expression. -/
def KExpr.depth : KExpr → Nat
  | .lit _ | .reg _ => 0
  | .bin _ a b => 1 + max a.depth b.depth

/-- The form of the core text an instruction line is. -/
def Atom.stmt : Atom → Stmt
  | .load x a i => .load (.name (regName x)) (.name (regName a)) (.name (regName i)) .na 0 1
  | .store a i v => .store (.name (regName a)) (.name (regName i)) (.name (regName v)) .na 0 1 none
  | .allocS a s w => .allocS (.name (regName a)) (.name (regName s)) (.name (regName w)) 0 0 0 false
  | .free a => .free (.name (regName a))
  | .send z v c => .send (.name (regName z)) (.name (regName v)) 0 c false none
  | .ask z => .ask (.name (regName z))
  | .take m p => .take (.name (regName m)) (.name (regName p))
  | .present h m => .msgPresent (.name (regName h)) (.name (regName m))
  | .payload x m => .msgPayload (.name (regName x)) (.name (regName m))
  | .assert r => .assert (.name (regName r))
  | .stop => .stop
  | .more x _ => x.stmt

/-- The words of an instruction line. -/
def Atom.words : Atom → List (List Char)
  | .load x a i => ["load".toList, regName x, regName a, regName i, "na".toList, decimal 0, decimal 1]
  | .store a i v => ["store".toList, regName a, regName i, regName v, "na".toList, decimal 0, decimal 1]
  | .allocS a s w => ["allocS".toList, regName a, regName s, regName w, decimal 0, decimal 0, decimal 0]
  | .free a => ["free".toList, regName a]
  | .send z v c => ["send".toList, regName z, regName v, decimal 0, decimal c, decimal 0]
  | .ask z => ["ask".toList, regName z]
  | .take m p => ["take".toList, regName m, regName p]
  | .present h m => ["msgPresent".toList, regName h, regName m]
  | .payload x m => ["msgPayload".toList, regName x, regName m]
  | .assert r => ["assert".toList, regName r]
  | .stop => ["stop".toList]
  | .more x _ => x.words

/-- A line of the tree as it is written. -/
inductive KLine where
  | set (r : Nat) (e : KExpr)
  | atom (a : Atom)
  | ifL (r : Nat)
  | elseL
  | whileL (r : Nat)
  | endL
  deriving DecidableEq

/-- The lines of a tree in order. -/
def KCode.lines : KCode → List KLine
  | .done => []
  | .set r e k => .set r e :: k.lines
  | .atom a k => .atom a :: k.lines
  | .cond r t k => .ifL r :: t.lines ++ .endL :: k.lines
  | .alt r t e k => .ifL r :: t.lines ++ .elseL :: (e.lines ++ .endL :: k.lines)
  | .loop r b k => .whileL r :: b.lines ++ .endL :: k.lines

/-- The text of a line. -/
def KLine.text : KLine → List Char
  | .set r e => regName r ++ (' ' :: '=' :: ' ' :: e.text)
  | .atom a => joinWords a.words
  | .ifL r => 'i' :: 'f' :: ' ' :: regName r ++ [' ', '{']
  | .elseL => ['}', ' ', 'e', 'l', 's', 'e', ' ', '{']
  | .whileL r => 'w' :: 'h' :: 'i' :: 'l' :: 'e' :: ' ' :: regName r ++ [' ', '{']
  | .endL => ['}']

/-- The most `(` open at one place of a line. -/
def KLine.depth : KLine → Nat
  | .set _ e => e.depth
  | _ => 0

/-- A line of the header; `confined p` selects row `32 * p`. -/
inductive HLine where
  | domain (c d : Nat)
  | level (d n : Nat)
  | memLimit (d n : Nat)
  | row (i : Nat)
  | outside (c k : Nat)
  | confined (p : Nat)
  | channel (n p l : Nat)
  | sends (c : Nat) (chs : List Nat)
  | asks (c : Nat) (qs : List Nat)
  /-- A declaration of a thin form. -/
  | more (d : DeclLine) (h : declOn d = true)

/-- The declaration a line of the header is. -/
def HLine.toDecl : HLine → DeclLine
  | .domain c d => .domain c d
  | .level d n => .level d n
  | .memLimit d n => .memLimit d n
  | .row i => .row i
  | .outside c k => .outside c k
  | .confined p => .row (32 * p)
  | .channel n p l => .channel n p l
  | .sends c chs => .sends c chs
  | .asks c qs => .asks c qs
  | .more d _ => d

/-- The word and the numbers of a declaration of a thin form that has its rules. -/
def moreParts : DeclLine → List Char × List Nat
  | .entry c l n => ("entry".toList, c :: l :: if n = 1 then [] else [n])
  | _ => ([], [])

/-- The word after `declare` in a line of the header, and its numbers. -/
def HLine.parts : HLine → List Char × List Nat
  | .domain c d => ("domain".toList, [c, d])
  | .level d n => ("level".toList, [d, n])
  | .memLimit d n => ("memlimit".toList, [d, n])
  | .row i => ("row".toList, [i])
  | .outside c k => ("outside".toList, [c, k])
  | .confined p => ("confined".toList, [p])
  | .channel n p l => ("channel".toList, [n, p, l])
  | .sends c chs => ("sends".toList, c :: chs)
  | .asks c qs => ("asks".toList, c :: qs)
  | .more d _ => moreParts d

/-- The words of a line of the header. -/
def HLine.words (l : HLine) : List (List Char) := "declare".toList :: l.parts.1 :: l.parts.2.map decimal

/-- The text of a header and the code after it. -/
def coreText (h : List HLine) (k : KCode) : String :=
  String.ofList (joinLines (h.map (fun l => joinWords l.words) ++ k.lines.map KLine.text))

end Gabbro.Core.Lang.M0a
