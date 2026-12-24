module

public import Core.Lang.M0a.Syntax

/-
  The expressions of the grammar as written, their parser, and their reading as numbers and conditions. A parser takes
  tokens from the front and returns the rest; `fuel` bounds the depth of its calls.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- A type as written. -/
inductive RawTy where
  | mk (x : Name) (args : List RawTy)

/-- An expression as written. -/
inductive Raw where
  | name (x : Name)
  | int (n : Nat)
  | dot (x : Name)
  | paren (e : Raw)
  | field (e : Raw) (x : Name)
  | call (e : Raw) (args : List (Option Name × Raw))
  | index (e i : Raw)
  | inst (e : Raw) (t : RawTy)
  | cast (e : Raw) (t : RawTy)
  | bin (o : Op) (a b : Raw)
  | cmp (o : CmpOp) (a b : Raw)
  | conj (a b : Raw)
  | list (es : List (Option Name × Raw))

/-- A parser. -/
abbrev Parser (α : Type) := List Tok → Res (α × List Tok)

/-- Take the mark `m`. -/
def takeMark (m : String) : Parser Unit
  | .mark m' :: ts => if m' == m then .ok ((), ts) else .error .syntaxError
  | _ => .error .syntaxError

/-- Take the reserved word `w`. -/
def takeKey (w : String) : Parser Unit
  | .key w' :: ts => if w' == w then .ok ((), ts) else .error .syntaxError
  | _ => .error .syntaxError

/-- Take a name. -/
def takeName : Parser Name
  | .ident x :: ts => .ok (x, ts)
  | _ => .error .syntaxError

/-- The operators of the class `times`. -/
def timesOp : String → Option Op
  | "*" => some .mul | "/" => some .div | "%" => some .mod | "*%" => some .mulW | _ => none
/-- The operators of the class `plus`. -/
def plusOp : String → Option Op
  | "+" => some .add | "-" => some .sub | "+%" => some .addW | "-%" => some .subW | _ => none
/-- The comparisons. -/
def cmpOp : String → Option CmpOp
  | "==" => some .eq | "!=" => some .ne | "<" => some .lt | "<=" => some .le | ">" => some .gt | ">=" => some .ge
  | _ => none

mutual
/-- `name_type`. -/
def pType : Nat → Parser RawTy
  | 0, _ => .error .syntaxError
  | n + 1, .ident x :: .mark "[" :: ts => do
    let (t, ts) ← pType n ts
    let (r, ts) ← pTypes n ts
    return (.mk x (t :: r), ts)
  | _ + 1, .ident x :: ts => .ok (.mk x [], ts)
  | _ + 1, _ => .error .syntaxError
/-- The types after the first in brackets, with the closing bracket. -/
def pTypes : Nat → Parser (List RawTy)
  | 0, _ => .error .syntaxError
  | _ + 1, .mark "]" :: ts => .ok ([], ts)
  | n + 1, .mark "," :: ts => do
    let (t, ts) ← pType n ts
    let (r, ts) ← pTypes n ts
    return (t :: r, ts)
  | _ + 1, _ => .error .syntaxError
end

mutual
/-- `expr`. -/
def pExpr : Nat → Parser Raw
  | 0, _ => .error .syntaxError
  | n + 1, ts => do
    let (a, ts) ← pComparison n ts
    pConj n a ts
/-- `{ "&&" comparison }` after `a`. -/
def pConj : Nat → Raw → Parser Raw
  | 0, _, _ => .error .syntaxError
  | n + 1, a, .mark "&&" :: ts => do
    let (b, ts) ← pComparison n ts
    pConj n (.conj a b) ts
  | _ + 1, a, ts => .ok (a, ts)
/-- `comparison`. -/
def pComparison : Nat → Parser Raw
  | 0, _ => .error .syntaxError
  | n + 1, ts => do
    let (a, ts) ← pQuantity n ts
    match ts with
    | .mark m :: ts' => match cmpOp m with
      | some o => do
        let (b, ts') ← pQuantity n ts'
        return (.cmp o a b, ts')
      | none => return (a, ts)
    | _ => return (a, ts)
/-- `quantity`. -/
def pQuantity : Nat → Parser Raw
  | 0, _ => .error .syntaxError
  | n + 1, ts => do
    let (a, ts) ← pTerm n ts
    pPlus n a ts
/-- `{ plus converted { times converted } }` after `a`. -/
def pPlus : Nat → Raw → Parser Raw
  | 0, _, _ => .error .syntaxError
  | n + 1, a, ts => match ts with
    | .mark m :: ts' => match plusOp m with
      | some o => do
        let (b, ts') ← pTerm n ts'
        pPlus n (.bin o a b) ts'
      | none => .ok (a, ts)
    | _ => .ok (a, ts)
/-- `converted { times converted }`. -/
def pTerm : Nat → Parser Raw
  | 0, _ => .error .syntaxError
  | n + 1, ts => do
    let (a, ts) ← pConverted n ts
    pTimes n a ts
/-- `{ times converted }` after `a`. -/
def pTimes : Nat → Raw → Parser Raw
  | 0, _, _ => .error .syntaxError
  | n + 1, a, ts => match ts with
    | .mark m :: ts' => match timesOp m with
      | some o => do
        let (b, ts') ← pConverted n ts'
        pTimes n (.bin o a b) ts'
      | none => .ok (a, ts)
    | _ => .ok (a, ts)
/-- `converted`. -/
def pConverted : Nat → Parser Raw
  | 0, _ => .error .syntaxError
  | n + 1, ts => do
    let (a, ts) ← pPrimary n ts
    let (a, ts) ← pPostfix n a ts
    match ts with
    | .key "as" :: ts' => do
      let (t, ts') ← pType n ts'
      return (.cast a t, ts')
    | _ => return (a, ts)
/-- `primary`. -/
def pPrimary : Nat → Parser Raw
  | 0, _ => .error .syntaxError
  | _ + 1, .ident x :: ts => .ok (.name x, ts)
  | _ + 1, .int k :: ts => .ok (.int k, ts)
  | _ + 1, .key "true" :: ts => .ok (.name "true".toList, ts)
  | _ + 1, .mark "." :: .ident x :: ts => .ok (.dot x, ts)
  | _ + 1, .mark "*" :: .ident g :: ts => .ok (.name (guarded g), ts)
  | n + 1, .mark "[" :: ts => do
    let (es, ts) ← pArgs n ts
    let (_, ts) ← takeMark "]" ts
    return (.list es, ts)
  | n + 1, .mark "(" :: ts => do
    let (e, ts) ← pExpr n ts
    let (_, ts) ← takeMark ")" ts
    return (.paren e, ts)
  | _ + 1, _ => .error .syntaxError
/-- The postfixes after `a`. -/
def pPostfix : Nat → Raw → Parser Raw
  | 0, _, _ => .error .syntaxError
  | n + 1, a, .mark "." :: .ident x :: ts => pPostfix n (.field a x) ts
  | n + 1, a, .mark "(" :: .mark ")" :: ts => pPostfix n (.call a []) ts
  | n + 1, a, .mark "(" :: ts => do
    let (args, ts) ← pArgs n ts
    let (_, ts) ← takeMark ")" ts
    pPostfix n (.call a args) ts
  | n + 1, a, .mark "[" :: ts => do
    let (i, ts) ← pExpr n ts
    let (_, ts) ← takeMark "]" ts
    pPostfix n (.index a i) ts
  | n + 1, a, .mark "::" :: .mark "[" :: ts => do
    let (t, ts) ← pType n ts
    let (_, ts) ← takeMark "]" ts
    pPostfix n (.inst a t) ts
  | _ + 1, a, ts => .ok (a, ts)
/-- `arguments`. -/
def pArgs : Nat → Parser (List (Option Name × Raw))
  | 0, _ => .error .syntaxError
  | n + 1, ts => do
    let (l, ts) := match ts with
      | .ident x :: .mark ":" :: ts' => (some x, ts')
      | _ => (none, ts)
    let (e, ts) ← pExpr n ts
    match ts with
    | .mark "," :: ts' => do
      let (r, ts') ← pArgs n ts'
      return ((l, e) :: r, ts')
    | _ => return ([(l, e)], ts)
end

/-- A type as written that is one of words. -/
def RawTy.word : RawTy → Res Ty
  | .mk x [] =>
    if x == "u64".toList then .ok .u64 else if x == "usize".toList then .ok .usize else .error .notInModel
  | .mk _ (_ :: _) => .error .notInModel

/-- The number an expression denotes. -/
def Raw.num : Raw → Res Num
  | .name x => .ok (.var x)
  | .int n => .ok (.lit n)
  | .paren e => do return .paren (← e.num)
  | .field (.name a) x => if x == "len".toList then .ok (.len a) else .error .notInModel
  | .cast e t => do return .cast (← e.num) (← t.word)
  | .bin o a b => do return .bin o (← a.num) (← b.num)
  | _ => .error .notInModel

/-- The condition an expression denotes. -/
def Raw.cond : Raw → Res Cond
  | .cmp o a b => do return ⟨⟨o, ← a.num, ← b.num⟩, []⟩
  | .paren e => e.cond
  | .conj a b => do
    let c ← a.cond
    let d ← b.cond
    return ⟨c.first, c.more ++ d.all⟩
  | .name _ | .int _ | .bin .. | .cast .. | .field .. => .error .typeMismatch
  | _ => .error .notInModel

end Gabbro.Core.Lang.M0a
