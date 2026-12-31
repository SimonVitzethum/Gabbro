import GrammarOfStatements
/-! # The grammar of declarations -/
open Gab' Source

namespace Grammar

def Opens (t : Int) : Prop := t = code ['('] ∨ t = code ['['] ∨ t = code ['{']
def Closes (t : Int) : Prop := t = code [')'] ∨ t = code [']'] ∨ t = code ['}']
def Ends (t : Int) : Prop := t = Prog.desk.END ∨ t = Prog.desk.MODULE

section
variable (D : Desk)

/-- Past something inside `n` brackets that ends with `;` or with its last `}`. -/
inductive PassAt : Nat → Int → Int → Prop
  | over {n i} : Ends (kind D.t i) → PassAt n i i
  | in {n i j} : Opens (kind D.t i) → PassAt (n + 1) (i + 1) j → PassAt n i j
  | out {n i j} : Closes (kind D.t i) → ¬ (n = 0 ∧ kind D.t i = code ['}']) → PassAt n (i + 1) j → PassAt (n + 1) i j
  | last {i} : kind D.t i = code ['}'] → PassAt 1 i (i + 1)
  | semicolon {i} : kind D.t i = code [';'] → PassAt 0 i (i + 1)
  | other {n i j} : ¬ Ends (kind D.t i) → ¬ Opens (kind D.t i) → ¬ Closes (kind D.t i) → ¬ (n = 0 ∧ kind D.t i = code [';']) →
      PassAt n (i + 1) j → PassAt n i j

/-- `&mut` in front of the type of a parameter: the caller gets it back. -/
def LentAt (i : Int) (b : Bool) (j : Int) : Prop :=
  (kind D.t i = code ['&'] ∧ kind D.t (i + 1) = Prog.desk.MUT ∧ b = true ∧ j = i + 2) ∨
    (¬ (kind D.t i = code ['&'] ∧ kind D.t (i + 1) = Prog.desk.MUT) ∧ b = false ∧ j = i)

/-- Parameters, which are the variables `M`; the types of those behind may use the ones before. -/
inductive ParamsAt : Env → Int → List Param → Env → Int → Prop
  | done {L i} : kind D.t i = code [')'] → ParamsAt L i [] [] (i + 1)
  | more {L i b k t m m' ps M j} : kind D.t i = Prog.desk.NAME → kind D.t (i + 1) = code [':'] → LentAt D (i + 2) b k →
      TypeAt D L k t m → Comma D (code [')']) m m' → known D L i = false → ParamsAt (L ++ [(i, b)]) m' ps M j →
      ParamsAt L i (⟨i, t, b⟩ :: ps) ((i, b) :: M) j

/-- A type behind the token `t`, or nothing. -/
def BehindAt (L : Env) (t i : Int) (ty : Option Ty) (j : Int) : Prop :=
  (kind D.t i = t ∧ ∃ x, ty = some x ∧ TypeAt D L (i + 1) x j) ∨ (kind D.t i ≠ t ∧ ty = none ∧ j = i)

/-- Which parameters a caller gets back, a bit for each. -/
def backOf : Env → Int
  | [] => 0
  | (_, b) :: M => (if b then 1 else 0) + 2 * backOf M

/-- The names of the parameters are the tokens at which a call looks for them. -/
def InputsOf : Int → Env → Prop
  | _, [] => True
  | i, (k, _) :: M => k = i ∧ InputsOf (Prog.«parse.read».next_input D.t i) M

/-- The table says of function `c` what its head says; calls of it are read by the table. -/
structure Seen (c : Int) (M : Env) (fails : Bool) : Prop where
  few : M.length ≤ 24
  fails : D.t.fails[c]! = fails
  inputs : InputsOf D D.t.inputs[c]! M
  back : D.t.back[c]! = backOf M

inductive FunctionAt (i c : Int) : Function → Prop
  | of {ps M k g k1 e k2 m k3 b j} : kind D.t i = Prog.desk.FN → kind D.t (i + 1) = Prog.desk.NAME →
      kind D.t (i + 2) = code ['('] → ParamsAt D [] (i + 3) ps M k → BehindAt D M (code ['-', '>']) k g k1 →
      BehindAt D M Prog.desk.ELSE k1 e k2 → Seen D c M e.isSome → MeasureAt D M k2 m k3 → BlockAt D M k3 b j →
      FunctionAt i c ⟨c, ps, g.getD .unit, e, m, b⟩

/-- The members of a record; its invariants say nothing about what is computed. -/
inductive MembersAt : Int → List (Name × Ty) → Int → Prop
  | done {i} : kind D.t i = code ['}'] → MembersAt i [] i
  | invariant {i k ms j} : kind D.t i = Prog.desk.INVARIANT → PassAt D 0 i k → MembersAt k ms j → MembersAt i ms j
  | member {i k t m ms j} : kind D.t i ≠ code ['}'] → kind D.t i ≠ Prog.desk.INVARIANT → May D Prog.desk.PUB i k →
      kind D.t k = Prog.desk.NAME → kind D.t (k + 1) = code [':'] → TypeAt D [] (k + 2) t m → kind D.t m = code [';'] →
      MembersAt (m + 1) ms j → MembersAt i ((k, t) :: ms) j

/-- The types of the values of a case; values with names are not here yet. -/
inductive CarriedAt : Int → List Ty → Int → Prop
  | done {i} : kind D.t i = code [')'] → CarriedAt i [] (i + 1)
  | more {i t k k' ts j} : kind D.t i ≠ code [')'] → kind D.t (i + 1) ≠ code [':'] → TypeAt D [] i t k →
      Comma D (code [')']) k k' → CarriedAt k' ts j → CarriedAt i (t :: ts) j

inductive CasesAt : Int → List (Name × List Ty) → Int → Prop
  | done {i} : kind D.t i = code ['}'] → CasesAt i [] i
  | bare {i cs j} : kind D.t i = Prog.desk.NAME → kind D.t (i + 1) = code [';'] → CasesAt (i + 2) cs j →
      CasesAt i ((i, []) :: cs) j
  | carries {i ts k cs j} : kind D.t i = Prog.desk.NAME → kind D.t (i + 1) = code ['('] → CarriedAt D (i + 2) ts k →
      kind D.t k = code [';'] → CasesAt (k + 1) cs j → CasesAt i ((i, ts) :: cs) j

/-- Declaration `c`, which starts at token `i`. -/
inductive DeclAt (i c : Int) : Decl → Prop
  | function {f} : D.t.sort[c]! = Prog.desk.FN → FunctionAt D i c f → DeclAt i c (.function f)
  | record {ms j} : D.t.sort[c]! = Prog.desk.RECORD → kind D.t i = Prog.desk.RECORD → kind D.t (i + 1) = Prog.desk.NAME →
      kind D.t (i + 2) = code ['{'] → MembersAt D (i + 3) ms j → DeclAt i c (.record c ms)
  | union {cs j} : D.t.sort[c]! = Prog.desk.UNION → kind D.t i = Prog.desk.UNION → kind D.t (i + 1) = Prog.desk.NAME →
      kind D.t (i + 2) = code ['{'] → CasesAt D (i + 3) cs j → DeclAt i c (.union c cs)
  | constant {t k e j} : D.t.sort[c]! = Prog.desk.CONST → kind D.t i = Prog.desk.CONST → kind D.t (i + 1) = Prog.desk.NAME →
      kind D.t (i + 2) = code [':'] → TypeAt D [] (i + 3) t k → kind D.t k = code ['='] → ExprAt D [] (k + 1) e j →
      kind D.t j = code [';'] → DeclAt i c (.constant c t e)
end

end Grammar
