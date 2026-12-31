import Grammar
import Nodes
/-!
# The grammar of statements

`LineAt D L i ss M j`: with the variables `L`, the tokens from `i` up to `j` are the statements `ss`, and the variables
`M` are new behind them. A block in a block gives its statements to the one around it; so one line may be several.
-/
open Gab' Source

namespace Grammar

def news (x : Option Name) : Env := x.toList.map fun t => (t, false)

section
variable (D : Desk) (L : Env)

/-- A new name, or `_`. -/
def BinderAt (i : Int) (x : Option Name) : Prop :=
  (kind D.t i = Prog.desk.UNUSED ∧ x = none) ∨ (kind D.t i = Prog.desk.NAME ∧ x = some i)

/-- A new name is one that is not known yet. -/
def Fresh (x : Option Name) : Prop := ∀ y, x = some y → known D L y = false

/-- A type behind `:`, or nothing. -/
def TypedAt (i : Int) (t : Option Ty) (j : Int) : Prop :=
  (kind D.t i = code [':'] ∧ ∃ ty, t = some ty ∧ TypeAt D L (i + 1) ty j) ∨ (kind D.t i ≠ code [':'] ∧ t = none ∧ j = i)

/-- A call of `f` stands at `i` that fails or writes for its caller. -/
def Effect (i : Int) (f : Item) : Prop :=
  (∃ k, Called D L i f k) ∧ D.t.sort[f]! = Prog.desk.FN ∧ (D.t.fails[f]! = true ∨ D.t.back[f]! ≠ 0)
def NoEffect (i : Int) : Prop := ∀ f, ¬ Effect D L i f

/-- `x += e` and the like. -/
def Compound (t : Int) (s : Fin 18) : Prop :=
  (t = code ['+', '='] ∧ s = 0) ∨ (t = code ['-', '='] ∧ s = 1) ∨ (t = code ['*', '='] ∧ s = 2) ∨
    (t = code ['/', '='] ∧ s = 3)

/-- Where a clause ends that says nothing about what is computed. -/
def ClauseEnd (i : Int) : Prop := kind D.t i = code ['{'] ∨ kind D.t i = Prog.desk.INVARIANT ∨ kind D.t i = Prog.desk.REQUIRES ∨
  kind D.t i = Prog.desk.ENSURES ∨ kind D.t i = Prog.desk.DECREASES ∨ (kind D.t i = Prog.desk.OTHER ∧ ¬ Reads D i ['o', 'l', 'd'])

inductive SkipAt : Int → Int → Prop
  | stop {i} : ClauseEnd D i → SkipAt i i
  | next {i j} : ¬ ClauseEnd D i → SkipAt (i + 1) j → SkipAt i j

/-- The clauses in front of a block, with the measure among them, if there is one. -/
inductive MeasureAt : Int → Option Expr → Int → Prop
  | done {i} : kind D.t i = code ['{'] → MeasureAt i none i
  | measure {i e k j} : kind D.t i = Prog.desk.DECREASES → ExprAt D L (i + 1) e k → MeasureAt k none j → MeasureAt i (some e) j
  | clause {i k m j} : (kind D.t i = Prog.desk.INVARIANT ∨ kind D.t i = Prog.desk.REQUIRES ∨ kind D.t i = Prog.desk.ENSURES) →
      SkipAt D (i + 1) k → MeasureAt k m j → MeasureAt i m j

/-- The name of what the call failed with, if there is one. -/
def CatchAt (i : Int) (x : Option Name) (j : Int) : Prop :=
  (kind D.t i = Prog.desk.NAME ∧ x = some i ∧ j = i + 1) ∨ (kind D.t i ≠ Prog.desk.NAME ∧ x = none ∧ j = i)

/-- A token that starts none of the statements which their first token says. -/
def Open (t : Int) : Prop := t ≠ Prog.desk.LET ∧ t ≠ Prog.desk.IF ∧ t ≠ Prog.desk.WHILE ∧ t ≠ Prog.desk.FOR ∧
  t ≠ Prog.desk.RETURN ∧ t ≠ Prog.desk.FAIL ∧ t ≠ Prog.desk.BREAK ∧ t ≠ Prog.desk.CONTINUE ∧ t ≠ code ['{']
end

mutual
inductive LineAt (D : Desk) : Env → Int → List Stmt → Env → Int → Prop
  | bind {L i k x t m e j} : kind D.t i = Prog.desk.LET → May D Prog.desk.MUT (i + 1) k → BinderAt D k x →
      TypedAt D L (k + 1) t m → kind D.t m = code ['='] → NoEffect D L (m + 1) → ExprAt D L (m + 1) e j →
      kind D.t j = code [';'] → Fresh D L x → LineAt D L i [.bind x e t] (news x) (j + 1)
  | bindCall {L i k x t m f as n h j} : kind D.t i = Prog.desk.LET → May D Prog.desk.MUT (i + 1) k → BinderAt D k x →
      TypedAt D L (k + 1) t m → kind D.t m = code ['='] → Effect D L (m + 1) f → CallAt D L (m + 1) f as n →
      HandlerAt D L f n h j → Separate D.t (.bind x) as → Fresh D L x → LineAt D L i [.effect (.bind x) f as h] (news x) j
  | when {L i s j} : kind D.t i = Prog.desk.IF → IfAt D L i s j → LineAt D L i [s] [] j
  | while {L i c k m k' b j} : kind D.t i = Prog.desk.WHILE → ExprAt D L (i + 1) c k → MeasureAt D L k (some m) k' →
      BlockAt D L k' b j → LineAt D L i [.while c m b] [] j
  | for {L i x a k z k' m n b j} : kind D.t i = Prog.desk.FOR → BinderAt D (i + 1) x → kind D.t (i + 2) = Prog.desk.IN →
      ExprAt D L (i + 3) a k → kind D.t k = code ['.', '.', '<'] → ExprAt D L (k + 1) z k' → MeasureAt D L k' m n →
      BlockAt D (L ++ news x) n b j → Fresh D L x → LineAt D L i [.for x a z b] [] j
  | each {L i x a k m n b j} : kind D.t i = Prog.desk.FOR → BinderAt D (i + 1) x → kind D.t (i + 2) = Prog.desk.IN →
      ExprAt D L (i + 3) a k → kind D.t k ≠ code ['.', '.', '<'] → MeasureAt D L k m n →
      BlockAt D (L ++ news x) n b j → Fresh D L x → LineAt D L i [.each x a b] [] j
  | retCall {L i f as n h j} : kind D.t i = Prog.desk.RETURN → Effect D L (i + 1) f → CallAt D L (i + 1) f as n →
      HandlerAt D L f n h j → Separate D.t .returned as → LineAt D L i [.effect .returned f as h] [] j
  | ret {L i e j} : kind D.t i = Prog.desk.RETURN → NoEffect D L (i + 1) → kind D.t (i + 1) ≠ code [';'] →
      ExprAt D L (i + 1) e j → kind D.t j = code [';'] → LineAt D L i [.ret (some e)] [] (j + 1)
  | leave {L i} : kind D.t i = Prog.desk.RETURN → NoEffect D L (i + 1) → kind D.t (i + 1) = code [';'] →
      LineAt D L i [.ret none] [] (i + 2)
  | fail {L i e j} : kind D.t i = Prog.desk.FAIL → ExprAt D L (i + 1) e j → kind D.t j = code [';'] →
      LineAt D L i [.fail e] [] (j + 1)
  | stop {L i} : kind D.t i = Prog.desk.BREAK → kind D.t (i + 1) = code [';'] → LineAt D L i [.stop] [] (i + 2)
  | again {L i} : kind D.t i = Prog.desk.CONTINUE → kind D.t (i + 1) = code [';'] → LineAt D L i [.again] [] (i + 2)
  | inside {L i ss j} : kind D.t i = code ['{'] → InsideAt D L i ss j → LineAt D L i ss [] j
  | call {L i f as n h j} : Open (kind D.t i) → Effect D L i f → CallAt D L i f as n → HandlerAt D L f n h j →
      Separate D.t .nobody as → LineAt D L i [.effect .nobody f as h] [] j
  | set {L i p k e j} : Open (kind D.t i) → NoEffect D L i → ChangedAt D L i p k → kind D.t k = code ['='] →
      NoEffect D L (k + 1) → ExprAt D L (k + 1) e j → kind D.t j = code [';'] → LineAt D L i [.set p e] [] (j + 1)
  /-- `x += e` is `x = x + (e)`; no step of a place fails or writes, so reading it twice is no difference. -/
  | compound {L i p k s e j} : Open (kind D.t i) → NoEffect D L i → ChangedAt D L i p k → Compound (kind D.t k) s →
      ExprAt D L (k + 1) e j → kind D.t j = code [';'] →
      LineAt D L i [.set p (.of [.place p.place, .sign s, .group e])] [] (j + 1)
  | setCall {L i p k f as n h j} : Open (kind D.t i) → NoEffect D L i → ChangedAt D L i p k → kind D.t k = code ['='] →
      Effect D L (k + 1) f → CallAt D L (k + 1) f as n → HandlerAt D L f n h j →
      Separate D.t (.to p) as →
      LineAt D L i [.effect (.to p) f as h] [] j

/-- `if c { } else { }`, where another `if` may stand behind `else`. -/
inductive IfAt (D : Desk) : Env → Int → Stmt → Int → Prop
  | when {L i c k a j} : ExprAt D L (i + 1) c k → BlockAt D L k a j → kind D.t j ≠ Prog.desk.ELSE → IfAt D L i (.when c a) j
  | choose {L i c k a m b j} : ExprAt D L (i + 1) c k → BlockAt D L k a m → kind D.t m = Prog.desk.ELSE →
      kind D.t (m + 1) ≠ Prog.desk.IF → BlockAt D L (m + 1) b j → IfAt D L i (.choose c a b) j
  | chain {L i c k a m s j} : ExprAt D L (i + 1) c k → BlockAt D L k a m → kind D.t m = Prog.desk.ELSE →
      kind D.t (m + 1) = Prog.desk.IF → IfAt D L (m + 1) s j → IfAt D L i (.choose c a (.of [s])) j

/-- What stands behind a call of `f`. -/
inductive HandlerAt (D : Desk) : Env → Item → Int → Handler → Int → Prop
  | none {L f i} : D.t.fails[f]! = false → kind D.t i = code [';'] → HandlerAt D L f i .none (i + 1)
  | pass {L f i} : D.t.fails[f]! = true → kind D.t i = code ['?'] → kind D.t (i + 1) = code [';'] → HandlerAt D L f i .pass (i + 2)
  | other {L f i x k b j} : D.t.fails[f]! = true → kind D.t i ≠ code ['?'] → kind D.t i = Prog.desk.ELSE → CatchAt D (i + 1) x k →
      BodyAt D (L ++ news x) k b j → b.ends = true → Fresh D L x → HandlerAt D L f i (.other x b) j

/-- A block, or one statement. -/
inductive BodyAt (D : Desk) : Env → Int → Block → Int → Prop
  | block {L i b j} : kind D.t i = code ['{'] → BlockAt D L i b j → BodyAt D L i b j
  | one {L i ss M j} : kind D.t i ≠ code ['{'] → LineAt D L i ss M j → BodyAt D L i (.of ss) j

inductive BlockAt (D : Desk) : Env → Int → Block → Int → Prop
  | of {L i ss j} : InsideAt D L i ss j → BlockAt D L i (.of ss) j

inductive InsideAt (D : Desk) : Env → Int → List Stmt → Int → Prop
  | of {L i ss j} : kind D.t i = code ['{'] → LinesAt D L (i + 1) ss j → InsideAt D L i ss j

inductive LinesAt (D : Desk) : Env → Int → List Stmt → Int → Prop
  | done {L i} : kind D.t i = code ['}'] → LinesAt D L i [] (i + 1)
  | more {L i a M k b j} : kind D.t i ≠ code ['}'] → LineAt D L i a M k → LinesAt D (L ++ M) k b j → LinesAt D L i (a ++ b) j
end

end Grammar
