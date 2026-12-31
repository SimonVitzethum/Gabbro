import Tokens
import Source
import Prog.parse.values
/-!
# The grammar of expressions and types

`XAt D L i x j`: with the variables `L`, the tokens from `i` up to `j` are `x`. What a name means outside of the
variables (`alone`, `inside`, `is_module`) and what the bytes of a token are is read from the desk.
-/
open Gab' Source

namespace Grammar

/-- A token that is a sign: its bytes, the first one lowest. -/
def code : List Char → Int
  | [] => 0
  | c :: cs => c.toNat + 256 * code cs

/-- The signs in the order of their rows. -/
def signs : List Int :=
  [code ['+'], code ['-'], code ['*'], code ['/'], code ['%'], code ['<', '<'], code ['>', '>'], code ['&'], code ['|'],
    code ['^'], code ['=', '='], code ['!', '='], code ['<'], code ['>'], code ['<', '='], code ['>', '='],
    code ['&', '&'], code ['|', '|']]

/-- Token kind `t` is the sign `s`. -/
def IsSign (t : Int) (s : Fin 18) : Prop := signs[s.val]? = some t

/-- Signs that may stand beside each other without brackets: those for numbers, and each sign for bits with itself. -/
def family (s : Fin 18) : Int := if 5 ≤ s.val ∧ s.val ≤ 9 then s.val + 1 else 1

section
variable (D : Desk) (L : Env)

/-- Token `i` is of kind `t` where it stands, and then `j` is behind it; otherwise `j` is `i`. -/
def May (t i j : Int) : Prop := (kind D.t i = t ∧ j = i + 1) ∨ (kind D.t i ≠ t ∧ j = i)

/-- What stands behind a member of a list that ends with `t`: a comma, or the end itself. -/
def Comma (t i j : Int) : Prop := (kind D.t i = t ∧ j = i) ∨ (kind D.t i ≠ t ∧ kind D.t i = code [','] ∧ j = i + 1)

/-- The names from token `k` on are a module and what it declares. -/
def Long (k : Int) : Prop := k < Prog.desk.TOKENS ∧ kind D.t k = Prog.desk.NAME ∧ kind D.t (k + 1) = code ['.'] ∧
  kind D.t (k + 2) = Prog.desk.NAME ∧ known D L k = false ∧ Prog.«parse.names».is_module D k = true

/-- The declaration `c` that token `k`, or the three from it on, mean, and where they end. -/
inductive Means : Int → Item → Int → Prop
  | short {k} : kind D.t k = Prog.desk.NAME → ¬ Long D L k → known D L k = false →
      Prog.«parse.names».alone D k < Prog.desk.ITEMS → Prog.«parse.types».is_ready D (Prog.«parse.names».alone D k) = true →
      Means k (Prog.«parse.names».alone D k) (k + 1)
  | long {k} : Long D L k → Prog.«parse.names».inside D k (k + 2) < Prog.desk.ITEMS →
      Prog.«parse.types».is_ready D (Prog.«parse.names».inside D k (k + 2)) = true → Means k (Prog.«parse.names».inside D k (k + 2)) (k + 3)

def MeansNone (k : Int) : Prop := ∀ c j, ¬ Means D L k c j

/-- The declaration `c` stands at `k` with a bracket behind it, at `j`. -/
def Called (k : Int) (c : Item) (j : Int) : Prop := Means D L k c j ∧ kind D.t j = code ['(']
def CalledNone (k : Int) : Prop := ∀ c j, ¬ Called D L k c j

/-- `n` bytes from byte `i` on. -/
def span : Nat → Int → List Int
  | 0, _ => []
  | n + 1, i => D.t.bytes[i]! :: span n (i + 1)

/-- The bytes of token `k` without the quotes. -/
def inner (k : Int) : List Int := span D (D.t.stop[k]! - D.t.start[k]! - 2).toNat (D.t.start[k]! + 1)

def single (c : Int) : Option Int :=
  [(code ['n'], 10), (code ['t'], 9), (code ['r'], 13), (code ['0'], 0), (92, 92), (39, 39), (34, 34)].lookup c

def digit (c : Int) : Option Int :=
  if code ['0'] ≤ c ∧ c ≤ code ['9'] then some (c - code ['0'])
  else if code ['a'] ≤ c ∧ c ≤ code ['f'] then some (c - code ['a'] + 10)
  else if code ['A'] ≤ c ∧ c ≤ code ['F'] then some (c - code ['A'] + 10)
  else none
end

/-- The bytes `bs` between quotes stand for `cs`; in a text a brace is something else. -/
inductive Codes (text : Bool) : List Int → List Int → Prop
  | done : Codes text [] []
  | plain {c bs cs} : c ≠ 92 → ¬ (text = true ∧ (c = 123 ∨ c = 125)) → Codes text bs cs → Codes text (c :: bs) (c :: cs)
  | single {c d bs cs} : single c = some d → Codes text bs cs → Codes text (92 :: c :: bs) (d :: cs)
  | hex {a b x y bs cs} : digit a = some x → digit b = some y → Codes text bs cs →
      Codes text (92 :: code ['x'] :: a :: b :: bs) ((x * 16 + y) :: cs)

/-- A token that starts none of the parts which their first token says. -/
def Plain (t : Int) : Prop := t ≠ code ['!'] ∧ t ≠ code ['&'] ∧ t ≠ code ['*'] ∧ t ≠ Prog.desk.NUMBER ∧
  t ≠ Prog.desk.LETTER ∧ t ≠ Prog.desk.STRING ∧ t ≠ code ['('] ∧ t ≠ code ['['] ∧ t ≠ code ['.']

/-- The word `s` stands at token `k`. -/
def Reads (D : Desk) (k : Int) (s : List Char) : Prop := Prog.desk.reads D.t k (s.map fun c => (c.toNat : Int)) = true

/-- A variable as an expression. -/
def variable_ (t : Name) : Expr := .of [.place (.of false t [])]

/-- A name and `:` in front of an argument, which has to be the parameter that stands at token `p`. -/
def Label (D : Desk) (p i j : Int) : Prop :=
  (kind D.t i = Prog.desk.NAME ∧ kind D.t (i + 1) = code [':'] ∧ Prog.desk.same D.t i p = true ∧ j = i + 2) ∨
    (¬ (kind D.t i = Prog.desk.NAME ∧ kind D.t (i + 1) = code [':']) ∧ j = i)

mutual
/-- Parts and signs in turn. -/
inductive ExprAt (D : Desk) (L : Env) : Int → Expr → Int → Prop
  | of {i p k ps j} : PartAt D L i p k → RestAt D L 0 k ps j → ExprAt D L i (.of (p :: ps)) j

/-- What follows a part; `b` is the family of the sign before, or 0. -/
inductive RestAt (D : Desk) (L : Env) : Int → Int → List Part → Int → Prop
  | stop {b i} : kind D.t i ≠ Prog.desk.AS → (∀ s, ¬ IsSign (kind D.t i) s) → RestAt D L b i [] i
  /-- `as T`: the checker has decided that the value stays the same. -/
  | cast {b i ps j} : kind D.t i = Prog.desk.AS → Prog.«parse.types».is_whole_number D (i + 1) = true →
      RestAt D L b (i + 2) ps j → RestAt D L b i ps j
  /-- A sign between two claims starts a new row. -/
  | claim {b i s p k ps j} : IsSign (kind D.t i) s → 10 ≤ s.val → PartAt D L (i + 1) p k → RestAt D L 0 k ps j →
      RestAt D L b i (.sign s :: p :: ps) j
  | sign {b i s p k ps j} : IsSign (kind D.t i) s → s.val < 10 → (b = 0 ∨ b = family s) → PartAt D L (i + 1) p k →
      RestAt D L (family s) k ps j → RestAt D L b i (.sign s :: p :: ps) j

inductive PartAt (D : Desk) (L : Env) : Int → Part → Int → Prop
  | not {i p j} : kind D.t i = code ['!'] → PartAt D L (i + 1) p j → PartAt D L i (.not p) j
  /-- `&x` and `*x` have the value of `x`. -/
  | borrow {i p j} : (kind D.t i = code ['&'] ∨ kind D.t i = code ['*']) → lent D L (i + 1) = false →
      PartAt D L (i + 1) p j → PartAt D L i p j
  | borrowed {i p j} : (kind D.t i = code ['&'] ∨ kind D.t i = code ['*']) → lent D L (i + 1) = true →
      PlaceAt D L (i + 1) p j → PartAt D L i (.place p) j
  | number {i} : kind D.t i = Prog.desk.NUMBER → Prog.«parse.values».is_plain_number D i = true →
      PartAt D L i (.number i) (i + 1)
  | letter {i c} : kind D.t i = Prog.desk.LETTER → Codes false (inner D i) [c] → PartAt D L i (.code c) (i + 1)
  | text {i cs} : kind D.t i = Prog.desk.STRING → Codes true (inner D i) cs → PartAt D L i (.bytes cs) (i + 1)
  | group {i e j} : kind D.t i = code ['('] → ExprAt D L (i + 1) e j → kind D.t j = code [')'] →
      PartAt D L i (.group e) (j + 1)
  | one {i e j} : kind D.t i = code ['['] → ExprAt D L (i + 1) e j → kind D.t j = code [']'] →
      PartAt D L i (.array [e]) (j + 1)
  | array {i e k es j} : kind D.t i = code ['['] → ExprAt D L (i + 1) e k → kind D.t k = code [','] →
      ListAt D L (code [']']) (k + 1) es j → PartAt D L i (.array (e :: es)) j
  | repeated {i e k n j} : kind D.t i = code ['['] → ExprAt D L (i + 1) e k → kind D.t k = code [';'] →
      ExprAt D L (k + 1) n j → kind D.t j = code [']'] → PartAt D L i (.repeated e n) (j + 1)
  | case {i} : kind D.t i = code ['.'] → kind D.t (i + 1) = Prog.desk.NAME → kind D.t (i + 2) ≠ code ['('] →
      PartAt D L i (.case (i + 1) []) (i + 2)
  | cases {i es j} : kind D.t i = code ['.'] → kind D.t (i + 1) = Prog.desk.NAME → kind D.t (i + 2) = code ['('] →
      ListAt D L (code [')']) (i + 3) es j → PartAt D L i (.case (i + 1) es) j
  | yes {i} : Plain (kind D.t i) → Reads D i ['t', 'r', 'u', 'e'] → PartAt D L i .yes (i + 1)
  | no {i} : Plain (kind D.t i) → ¬ Reads D i ['t', 'r', 'u', 'e'] → Reads D i ['f', 'a', 'l', 's', 'e'] →
      PartAt D L i .no (i + 1)
  /-- A parameter that the caller gets back stands alone only where a call takes it. -/
  | place {i p j} : Plain (kind D.t i) → ¬ Reads D i ['t', 'r', 'u', 'e'] → ¬ Reads D i ['f', 'a', 'l', 's', 'e'] →
      CalledNone D L i → (kind D.t (i + 1) = code ['.'] ∨ kind D.t (i + 1) = code ['['] ∨ lent D L i = false) →
      PlaceAt D L i p j → PartAt D L i (.place p) j
  | made {i c k fs j} : Plain (kind D.t i) → ¬ Reads D i ['t', 'r', 'u', 'e'] → ¬ Reads D i ['f', 'a', 'l', 's', 'e'] →
      Called D L i c k → D.t.sort[c]! = Prog.desk.RECORD → FieldsAt D L (k + 1) fs j → PartAt D L i (.made c fs) j
  /-- A call in an expression neither fails nor writes. -/
  | call {i f as j} : Plain (kind D.t i) → ¬ Reads D i ['t', 'r', 'u', 'e'] → ¬ Reads D i ['f', 'a', 'l', 's', 'e'] →
      D.t.sort[f]! = Prog.desk.FN → D.t.fails[f]! = false → D.t.back[f]! = 0 → CallAt D L i f (as.map .value) j →
      PartAt D L i (.call f as) j

/-- Values with a comma between two, up to the token `t`. -/
inductive ListAt (D : Desk) (L : Env) : Int → Int → List Expr → Int → Prop
  | done {t i} : kind D.t i = t → ListAt D L t i [] (i + 1)
  | more {t i e k k' es j} : kind D.t i ≠ t → ExprAt D L i e k → Comma D t k k' → ListAt D L t k' es j →
      ListAt D L t i (e :: es) j

inductive FieldsAt (D : Desk) (L : Env) : Int → List Field → Int → Prop
  | done {i} : kind D.t i = code [')'] → FieldsAt D L i [] (i + 1)
  | named {i e k k' fs j} : kind D.t i = Prog.desk.NAME → kind D.t (i + 1) = code [':'] → ExprAt D L (i + 2) e k →
      Comma D (code [')']) k k' → FieldsAt D L k' fs j → FieldsAt D L i (.of i e :: fs) j
  /-- `R(a)` stands for `R(a: a)`. -/
  | short {i k' fs j} : kind D.t i = Prog.desk.NAME → kind D.t (i + 1) ≠ code [':'] → known D L i = true →
      lent D L i = false → Comma D (code [')']) (i + 1) k' → FieldsAt D L k' fs j →
      FieldsAt D L i (.of i (variable_ i) :: fs) j

/-- A variable or a constant and the steps into it. -/
inductive PlaceAt (D : Desk) (L : Env) : Int → Place → Int → Prop
  | constant {i c k ss j} : Means D L i c k → D.t.sort[c]! = Prog.desk.CONST → StepsAt D L k ss j →
      PlaceAt D L i (.of true c ss) j
  | name {i ss j} : MeansNone D L i → known D L i = true → kind D.t i = Prog.desk.NAME → StepsAt D L (i + 1) ss j →
      PlaceAt D L i (.of false i ss) j

inductive StepsAt (D : Desk) (L : Env) : Int → List Step → Int → Prop
  | stop {i} : kind D.t i ≠ code ['.'] → kind D.t i ≠ code ['['] → StepsAt D L i [] i
  | field {i ss j} : kind D.t i = code ['.'] → kind D.t (i + 1) = Prog.desk.NAME → kind D.t (i + 2) ≠ code ['('] →
      StepsAt D L (i + 2) ss j → StepsAt D L i (.field (i + 1) :: ss) j
  | index {i e k ss j} : kind D.t i = code ['['] → ExprAt D L (i + 1) e k → kind D.t k = code [']'] →
      StepsAt D L (k + 1) ss j → StepsAt D L i (.index e :: ss) j
  | range {i a k b m ss j} : kind D.t i = code ['['] → ExprAt D L (i + 1) a k → kind D.t k = code ['.', '.', '<'] →
      ExprAt D L (k + 1) b m → kind D.t m = code [']'] → StepsAt D L (m + 1) ss j → StepsAt D L i (.range a b :: ss) j

/-- A call of function `f`; `D.t.inputs[f]` is the token of its first parameter, and the bits of `D.t.back[f]` say which it
writes for its caller. -/
inductive CallAt (D : Desk) (L : Env) : Int → Item → List Arg → Int → Prop
  | of {i f k as j} : Called D L i f k → ArgsAt D L D.t.inputs[f]! D.t.back[f]! (k + 1) as j → CallAt D L i f as j

inductive ArgsAt (D : Desk) (L : Env) : Int → Int → Int → List Arg → Int → Prop
  | done {p b i} : kind D.t i = code [')'] → ArgsAt D L p b i [] (i + 1)
  | value {p b i i' e k k' as j} : kind D.t i ≠ code [')'] → Label D p i i' → b % 2 ≠ 1 → ValueAt D L i' e k →
      Comma D (code [')']) k k' → ArgsAt D L (Prog.«parse.read».next_input D.t p) (b / 2) k' as j →
      ArgsAt D L p b i (.value e :: as) j
  | lent {p b i i' i1 i2 s k k' as j} : kind D.t i ≠ code [')'] → Label D p i i' → b % 2 = 1 →
      May D (code ['&']) i' i1 → May D Prog.desk.MUT i1 i2 → ChangedAt D L i2 s k → Comma D (code [')']) k k' →
      ArgsAt D L (Prog.«parse.read».next_input D.t p) (b / 2) k' as j → ArgsAt D L p b i (.lent s :: as) j

/-- An argument that is only read. -/
inductive ValueAt (D : Desk) (L : Env) : Int → Expr → Int → Prop
  | own {i} : (kind D.t (i + 1) = code [','] ∨ kind D.t (i + 1) = code [')']) → lent D L i = true →
      ValueAt D L i (variable_ i) (i + 1)
  | of {i e j} : ¬ ((kind D.t (i + 1) = code [','] ∨ kind D.t (i + 1) = code [')']) ∧ lent D L i = true) →
      ExprAt D L i e j → ValueAt D L i e j

/-- A place that is written: a variable and steps to one field or one value each. `*p` is what `p` borrows. -/
inductive ChangedAt (D : Desk) (L : Env) : Int → Spot → Int → Prop
  | of {i i' s j} : May D (code ['*']) i i' → known D L i' = true → PlaceAt D L i' s.place j → ChangedAt D L i s j
end

/-- The length of a list, which says nothing about its values. -/
inductive LengthAt (D : Desk) (L : Env) : Int → Int → Prop
  | none {i} : kind D.t i = code [']'] → LengthAt D L i i
  | number {i} : kind D.t i = Prog.desk.NUMBER → LengthAt D L i (i + 1)
  | short {i} : kind D.t i = Prog.desk.NAME → ¬ Long D L i → LengthAt D L i (i + 1)
  | long {i} : Long D L i → LengthAt D L i (i + 3)

inductive TypeAt (D : Desk) (L : Env) : Int → Ty → Int → Prop
  | borrow {i t j} : kind D.t i = code ['&'] → TypeAt D L (i + 1) t j → TypeAt D L i t j
  | list {i k t j} : kind D.t i = code ['['] → LengthAt D L (i + 1) k → kind D.t k = code [']'] →
      TypeAt D L (k + 1) t j → TypeAt D L i (.list t) j
  | named {i c j} : kind D.t i ≠ code ['&'] → kind D.t i ≠ code ['['] → Means D L i c j →
      (D.t.sort[c]! = Prog.desk.RECORD ∨ D.t.sort[c]! = Prog.desk.UNION) → TypeAt D L i (.named c) j
  | bool {i} : kind D.t i ≠ code ['&'] → kind D.t i ≠ code ['['] → MeansNone D L i → Reads D i ['b', 'o', 'o', 'l'] →
      TypeAt D L i .bool (i + 1)
  | integer {i} : kind D.t i ≠ code ['&'] → kind D.t i ≠ code ['['] → MeansNone D L i →
      ¬ Reads D i ['b', 'o', 'o', 'l'] → Prog.«parse.types».is_whole_number D i = true → TypeAt D L i .integer (i + 1)

end Grammar
