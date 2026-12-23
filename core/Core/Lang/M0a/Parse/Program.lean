module

public import Core.Lang.M0a.Parse.Forms

/-
  The parser of statements, declarations and the whole text. It reads every statement as the form it is, so the result
  is a program of the abstract syntax; what no form describes is refused here.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The right side of a `=`. -/
inductive Right where
  | num (e : Num)
  | load (a : Name) (e : Num)
  | alloc (e : Num)
  | ask (q : Name) (e : Num)
  | poll (p : Name) (n : Nat)

/-- The word `memory`. -/
def memoryWord : Name := "memory".toList

/-- The form the right side of a `=` has. -/
def Raw.right : Raw → Res Right
  | .index (.name a) i => do return .load a (← i.num)
  | .call (.inst (.field (.name m) f) t) args =>
    match m == memoryWord && f == "allocate_slice".toList, t, args with
    | true, .mk x [], [(none, e)] => do
      need (x == "u64".toList) .notInModel
      return .alloc (← e.num)
    | _, _, _ => .error .notInModel
  | .call (.field (.name p) f) [(none, e)] =>
    if f == "ask".toList then do return .ask p (← e.num)
    else if f == "poll".toList then match e with
      | .int n => .ok (.poll p n)
      | _ => .error .notInModel
    else .error .notInModel
  | e => do return .num (← e.num)

/-- The statement a `let` is, before the statements after it; `h` is the block after `else`. -/
def letForm (x : Name) (mu : Bool) (t : Option RawTy) (r : Right) (h : Option Body) : Res (Body → Body) :=
  match r, h with
  | .num e, none => do
    let t ← match t with
      | none => pure none
      | some t => some <$> t.word
    return .letNum x mu t e
  | .load a e, none => do
    match t with
    | none => pure ()
    | some t => need ((← t.word) == .u64) .typeMismatch
    return .letLoad x mu a e
  | .poll p n, some h => do
    match t with
    | none => pure ()
    | some t => need ((← t.word) == .u64) .typeMismatch
    return .poll x mu p n h
  | .alloc e, some h => do
    need t.isNone .notInModel
    return .alloc x mu e h
  | .ask q e, none => do
    need (t.isNone && !mu) .notInModel
    return .ask x q e
  | .poll .., none | .alloc .., none => .error .failureUnhandled
  | _, some _ => .error .statementUnreached

/-- The statement `l = r;` is. -/
def setForm (l r : Raw) : Res (Body → Body) :=
  match l with
  | .name x => do
    match ← r.right with
    | .num e => return .setNum x e
    | .load a e => return .setLoad x a e
    | _ => .error .notInModel
  | .index (.name a) i => do return .store a (← i.num) (← r.num)
  | _ => .error .notInModel

/-- The statement an expression alone is. -/
def callForm : Raw → Res (Body → Body)
  | .call (.field (.name a) f) [] => if f == "free".toList then .ok (.free a) else .error .notInModel
  | .call (.field (.name c) f) [(none, e)] =>
    if f == "send".toList then do return .send c (← e.num) else .error .notInModel
  | _ => .error .notInModel

mutual
/-- `block`. -/
def pBlock : Nat → Parser Body
  | 0, _ => .error .syntaxError
  | n + 1, ts => do
    let (_, ts) ← takeMark "{" ts
    pStatements n ts
/-- `{ statement } "}"`. -/
def pStatements : Nat → Parser Body
  | 0, _ => .error .syntaxError
  | _ + 1, .mark "}" :: ts => .ok (.done, ts)
  | _ + 1, .key "return" :: ts => do
    let (_, ts) ← takeMark ";" ts
    match ts with
    | .mark "}" :: ts => return (.ret, ts)
    | [] => .error .syntaxError
    | _ => .error .statementUnreached
  | n + 1, .key "let" :: ts => do
    let (mu, ts) := match ts with
      | .key "mut" :: ts' => (true, ts')
      | _ => (false, ts)
    let (x, ts) ← takeName ts
    let (t, ts) ← match ts with
      | .mark ":" :: ts' => do
        let (t, ts') ← pType n ts'
        pure (some t, ts')
      | _ => pure (none, ts)
    let (_, ts) ← takeMark "=" ts
    let (r, ts) ← pExpr n ts
    let (h, ts) ← match ts with
      | .key "else" :: ts' => do
        let (h, ts') ← pBlock n ts'
        pure (some h, ts')
      | _ => do
        let (_, ts') ← takeMark ";" ts
        pure (none, ts')
    let f ← match mu, t, letMore x r h with
      | false, none, some f => f
      | _, _, _ => do letForm x mu t (← r.right) h
    let (k, ts) ← pStatements n ts
    return (f k, ts)
  | n + 1, .key "assert" :: ts => do
    let (c, ts) ← pExpr n ts
    let (_, ts) ← takeMark ";" ts
    let c ← c.cond
    let (k, ts) ← pStatements n ts
    return (.assert c k, ts)
  | n + 1, .key "if" :: ts => do
    let (c, ts) ← pExpr n ts
    let c ← c.cond
    let (t, ts) ← pBlock n ts
    match ts with
    | .key "else" :: ts => do
      let (e, ts) ← pBlock n ts
      let (k, ts) ← pStatements n ts
      return (.alt c t e k, ts)
    | _ => do
      let (k, ts) ← pStatements n ts
      return (.ite c t k, ts)
  | n + 1, .key "with" :: ts => do
    let (g, ts) ← takeName ts
    let (_, ts) ← takeMark "=" ts
    let ((f, xs), ts) ← pWith ts
    let (b, ts) ← pBlock n ts
    let (e, ts) ← match ts with
      | .key "else" :: ts' => pBlock n ts'
      | _ => pure (.done, ts)
    let f ← formOf f (g :: xs) [] b e
    let (k, ts) ← pStatements n ts
    return (f k, ts)
  | n + 1, .key "while" :: ts => do
    let (c, ts) ← pExpr n ts
    let c ← c.cond
    let (invs, ts) ← pInvariants n ts
    let (_, ts) ← takeKey "decreases" ts
    let (m, ts) ← pExpr n ts
    let m ← m.num
    let (b, ts) ← pBlock n ts
    let (k, ts) ← pStatements n ts
    return (.loop c invs m b k, ts)
  | n + 1, ts => do
    let (l, ts) ← pExpr n ts
    let (f, ts) ← match ts with
      | .mark "=" :: ts' => do
        let (r, ts') ← pExpr n ts'
        let f ← setForm l r
        pure (f, ts')
      | _ => do
        let f ← (callMore l).getD (callForm l)
        pure (f, ts)
    let (_, ts) ← takeMark ";" ts
    let (k, ts) ← pStatements n ts
    return (f k, ts)
/-- `{ "invariant" expr }`. -/
def pInvariants : Nat → Parser (List Cond)
  | 0, _ => .error .syntaxError
  | n + 1, .key "invariant" :: ts => do
    let (c, ts) ← pExpr n ts
    let c ← c.cond
    let (r, ts) ← pInvariants n ts
    return (c :: r, ts)
  | _ + 1, ts => .ok ([], ts)
end

/-- `IDENT { "." IDENT } { "," .. } ";"` of a `use`: whether each path is `std.memory`. -/
def pUse : Nat → Parser (List (List Name))
  | 0, _ => .error .syntaxError
  | n + 1, ts => do
    let (x, ts) ← takeName ts
    match ts with
    | .mark "." :: ts => do
      match ← pUse n ts with
      | (p :: ps, ts) => return ((x :: p) :: ps, ts)
      | ([], _) => .error .syntaxError
    | .mark "," :: ts => do
      let (ps, ts) ← pUse n ts
      return ([x] :: ps, ts)
    | .mark ";" :: ts => return ([[x]], ts)
    | _ => .error .syntaxError

/-- The header of a program as it is read. -/
structure Header where
  uses : List (List Name) := []
  domains : List (Name × Nat) := []
  parties : List Name := []
  links : List Link := []
  items : List Item := []

/-- The arguments of `level: .public`. -/
def isPublic : Option Name × Raw → Bool
  | (some l, .dot x) => l == "level".toList && x == "public".toList
  | _ => false

/-- Add the declaration `x: t(args) to dest` to a header. -/
def Header.add (h : Header) (x : Name) (t : RawTy) (args : Option (List (Option Name × Raw))) (dest : Option Raw) :
    Res Header :=
  let u : RawTy → Bool := fun | .mk w [] => w == "u64".toList | _ => false
  match t, args, dest with
  | .mk k [], some [p], none =>
    if k == "party".toList && isPublic p then .ok { h with parties := h.parties ++ [x] } else .error .notInModel
  | .mk k [], some [p, (some m, .int n)], none =>
    if k == "domain".toList && isPublic p && m == memoryWord then .ok { h with domains := h.domains ++ [(x, n)] }
    else .error .notInModel
  | .mk k [a], none, some (.name p) =>
    if k == "channel".toList && u a then .ok { h with links := h.links ++ [⟨x, false, p⟩] } else .error .notInModel
  | .mk k [a, b], none, some (.name p) =>
    if k == "question".toList && u a && u b then .ok { h with links := h.links ++ [⟨x, true, p⟩] }
    else .error .notInModel
  | _, _, _ => .error .notInModel

/-- `file`, from the declarations and `use` items read so far (`d`: a declaration has been read). -/
def pFile : Nat → Bool → Header → List Tok → Res Prog
  | 0, _, _, _ => .error .syntaxError
  | n + 1, false, h, .key "use" :: ts => do
    let (ps, ts) ← pUse n ts
    pFile n false { h with uses := h.uses ++ ps } ts
  | n + 1, _, h, .key "declare" :: ts => do
    let (x, ts) ← takeName ts
    let (_, ts) ← takeMark ":" ts
    let (t, ts) ← pType n ts
    let (args, ts) ← match ts with
      | .mark "(" :: ts' => do
        let (a, ts') ← pArgs n ts'
        let (_, ts') ← takeMark ")" ts'
        pure (some a, ts')
      | _ => pure (none, ts)
    let (dest, ts) ← match ts with
      | .key "to" :: ts' => do
        let (e, ts') ← pExpr n ts'
        pure (some e, ts')
      | _ => pure (none, ts)
    let (_, ts) ← takeMark ";" ts
    match declareMore x t (args.getD []) dest with
    | some (k, xs, ns) => do pFile n true { h with items := h.items ++ [← itemOf k xs ns .done] } ts
    | none => do pFile n true (← h.add x t args dest) ts
  | n + 1, _, h, .key "static" :: ts => do
    let (i, ts) ← pStatic n ts
    pFile n true { h with items := h.items ++ [i] } ts
  | n + 1, _, h, .key "fn" :: ts => do
    let (x, ts) ← takeName ts
    let (_, ts) ← takeMark "(" ts
    let (_, ts) ← takeMark ")" ts
    let (_, ts) ← takeKey "on" ts
    let (e, ts) ← pExpr n ts
    let (b, ts) ← pBlock n ts
    need (h.uses.all (· == ["std".toList, memoryWord])) .notInModel
    need (h.uses.length ≤ 1) .nameTwice
    match e with
    | .call (.name w) [(some l, .name d), (some c, .int k)] => do
      need (w == "worker".toList && l == "domain".toList && c == "count".toList) .notInModel
      pFile n true { h with items := h.items ++ [← itemOf .worker [x, d] [k] b] } ts
    | .call (.name s) [(some l, .name d)] => do
      need ts.isEmpty .syntaxError
      need (s == "start".toList && l == "domain".toList) .notInModel
      return ⟨!h.uses.isEmpty, h.domains, h.parties, h.links, x, d, b, h.items⟩
    | _ => .error .notInModel
  | _ + 1, _, _, _ => .error .syntaxError

/-- The program a source text is. -/
def parse (text : List Char) : Res Prog := do
  let ts ← lex text
  pFile (16 * ts.length + 16) false {} ts

end Gabbro.Core.Lang.M0a
