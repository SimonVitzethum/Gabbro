module

public import Core.Lang.M0a.Header

/-
  From a core text back to a program that has it. The goal speaks of core texts, so its checker finds the program
  itself: every variable is a changeable `u64` named after its register, `usize` places get a conversion, and `+`,
  `-`, `*` are read as the wrapping ones, which mean the same wherever the plain ones are accepted. Which of the
  clauses before a loop are its invariants is the one choice; the most that the end of a pass repeats and the checker
  accepts are taken. Nothing here is trusted: the checker compares the text of the program it finds, and where this
  way finds none it looks through all programs, so it accepts exactly the texts of programs in order (`accepts_iff`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The number of the register with this name. -/
def regOf : List Char → Option Nat
  | 'r' :: w => natWord w
  | _ => none

/-- The number of the register an operand names. -/
def regOfOperand : Operand → Option Nat
  | .name w => regOf w
  | .num _ => none

/-- An expression of the core text over numbered registers. -/
def readExpr : Expr → Option KExpr
  | .lit n => some (.lit n)
  | .reg w => .reg <$> regOf w
  | .bin o a b => do return .bin o (← readExpr a) (← readExpr b)

/-- An instruction line over numbered registers. -/
def readAtom : Stmt → Option Atom
  | .load x a i _ _ _ => do return .load (← regOfOperand x) (← regOfOperand a) (← regOfOperand i)
  | .store a i v _ _ _ _ => do return .store (← regOfOperand a) (← regOfOperand i) (← regOfOperand v)
  | .allocS a s w _ _ _ _ => do return .allocS (← regOfOperand a) (← regOfOperand s) (← regOfOperand w)
  | .free a => do return .free (← regOfOperand a)
  | .send z v _ c _ _ => do return .send (← regOfOperand z) (← regOfOperand v) c
  | .ask z => do return .ask (← regOfOperand z)
  | .take m p => do return .take (← regOfOperand m) (← regOfOperand p)
  | .msgPresent h m => do return .present (← regOfOperand h) (← regOfOperand m)
  | .msgPayload x m => do return .payload (← regOfOperand x) (← regOfOperand m)
  | .assert r => do return .assert (← regOfOperand r)
  | .stop => some .stop
  | _ => none

/-- A group of lines: an assignment, an instruction, a condition computed into a register with what follows it, or the
    loop that looks for an answer. -/
inductive Group where
  | set (r : Nat) (e : KExpr)
  | atom (a : Atom)
  | assert (cs : List KExpr)
  | ite (r : Nat) (cs : List KExpr) (t : List Group) (els : Bool) (e : List Group)
  | loop (cs : List KExpr) (b : List Group)
  | test (cs : List KExpr)
  | looks (r : Nat)

/-- The expression is a comparison. -/
def KExpr.isCmp : KExpr → Bool
  | .bin .eq _ _ | .bin .lt _ _ => true
  | _ => false

/-- The further comparisons of a test of register `r` at the start of the groups, and the groups after them. -/
def moreTests (r : Nat) : List Group → List KExpr × List Group
  | .ite r' [] [.test [c]] false [] :: k =>
    if r' = r then let (cs, k) := moreTests r k; (c :: cs, k) else ([], .ite r' [] [.test [c]] false [] :: k)
  | k => ([], k)

/-- Put a line before the groups after it: a comparison joins the group that uses its register `r`. -/
def groupSet (r : Nat) (e : KExpr) (gs : List Group) : List Group :=
  if e.isCmp then
    let (cs, rest) := moreTests r gs
    match rest with
    | .atom (.assert r') :: k => if r' = r then .assert (e :: cs) :: k else .test (e :: cs) :: rest
    | .ite r' [] t b u :: k => if r' = r then .ite r (e :: cs) t b u :: k else .test (e :: cs) :: rest
    | .loop [] b :: k => .loop (e :: cs) b :: k
    | k => .test (e :: cs) :: k
  else .set r e :: gs

/-- The groups of the lines of a block, and the lines after it. A test of several comparisons opens one block for each
    further one; `groupSet` joins them from the last to the first. -/
def readGroups : Nat → List LineForm → Option (List Group × List LineForm)
  | 0, _ => none
  | _ + 1, [] => some ([], [])
  | _ + 1, .elseL :: r => some ([], .elseL :: r)
  | _ + 1, .endL :: r => some ([], .endL :: r)
  | n + 1, .atom s :: r => do
    let a ← readAtom s
    let (g, r) ← readGroups n r
    return (.atom a :: g, r)
  | n + 1, .assign x e :: r => do
    let x ← regOfOperand x
    let e ← readExpr e
    let (g, r) ← readGroups n r
    return (groupSet x e g, r)
  | n + 1, .ifL x :: r => do
    let x ← regOfOperand x
    let (t, r) ← readGroups n r
    match r with
    | .endL :: r => do
      let (g, r) ← readGroups n r
      return (.ite x [] t false [] :: g, r)
    | .elseL :: r => do
      let (e, r) ← readGroups n r
      match r with
      | .endL :: r => do
        let (g, r) ← readGroups n r
        return (.ite x [] t true e :: g, r)
      | _ => none
    | _ => none
  | n + 1, .whileL x :: r => do
    let _ ← regOfOperand x
    let (b, r) ← readGroups n r
    match r with
    | .endL :: r => do
      let (g, r) ← readGroups n r
      return (match b with
        | .atom (.take _ p) :: _ => .looks p :: g
        | _ => .loop [] b :: g, r)
    | _ => none
  | _ + 1, _ => none

/-- What the registers hold: a word, or the length of the array with this handle. -/
abbrev Held := List (Nat × Option Nat)

/-- The name of the variable of register `r`. -/
def varName (r : Nat) : Name := 'x' :: decimal r

/-- A number read back. -/
def raiseNum (h : Held) : KExpr → Num
  | .lit n => .lit n
  | .reg r => match h.lookup r with
    | some (some a) => .cast (.len (varName a)) .u64
    | _ => .var (varName r)
  | .bin o a b => .bin (match o with | .add => .addW | .sub => .subW | .mul => .mulW | .div => .div | _ => .mod)
      (raiseNum h a) (raiseNum h b)

/-- A comparison read back; its left side gets a type. -/
def raiseCmp (h : Held) (e : KExpr) : Cmp :=
  let mk (o : CmpOp) (a b : KExpr) : Cmp := ⟨o, .cast (raiseNum h a) .u64, raiseNum h b⟩
  match e with
  | .bin .eq (.bin .eq a b) (.lit 0) => mk .ne a b
  | .bin .eq (.bin .lt a b) (.lit 0) => mk .ge a b
  | .bin .eq a b => mk .eq a b
  | .bin .lt a b => mk .lt a b
  | e => mk .eq e (.lit 1)

/-- A condition read back. -/
def raiseCond (h : Held) (cs : List KExpr) : Cond :=
  match cs with
  | [] => ⟨⟨.eq, .lit 1, .lit 1⟩, []⟩
  | c :: cs => ⟨raiseCmp h c, cs.map (raiseCmp h)⟩

/-- The end of a pass taken off a body: the groups before it, the clauses at their end, and the measure; `none` if the
    body ends. -/
def splitTail (gs : List Group) : List Group × Option (KExpr × Option KExpr) :=
  match gs.reverse with
  | .test _ :: .assert [.bin .lt (.bin .sub a b) (.bin .sub (.reg _) (.reg _))] :: .assert [_] :: r =>
    (r.reverse, some (a, some b))
  | .test _ :: .assert [.bin .lt a (.reg _)] :: r => (r.reverse, some (a, none))
  | _ => (gs, none)

/-- The groups are the clauses `cs`. -/
def areAsserts : List (List KExpr) → List Group → Bool
  | [], [] => true
  | c :: cs, .assert d :: gs => c == d && areAsserts cs gs
  | _, _ => false

/-- The clauses a list of groups begins with, and the rest. -/
def leading : List Group → List (List KExpr) × List Group
  | .assert cs :: r => let (a, b) := leading r; (cs :: a, b)
  | r => ([], r)

mutual
/-- The registers a group sets. -/
def Group.sets : Group → List Nat
  | .set r _ => [r]
  | .atom (.load x _ _) => [x]
  | .ite _ _ t _ e => setsAll t ++ setsAll e
  | .loop _ b => setsAll b
  | _ => []
/-- The registers the groups set. -/
def setsAll : List Group → List Nat
  | [] => []
  | g :: r => g.sets ++ setsAll r
end

/-- The place after a statement, if the checker accepts it. -/
def placeAfter (g : Decls) (f : Body → Body) (p : Place) : Option Place :=
  match (f .done).check g p with
  | .ok (w :: ws) => (merge w ws).toOption
  | _ => none

mutual
/-- The body groups of lines mean from a place; `num` gives the names of the channels and questions. -/
def raiseBody (g : Decls) (num : Nat → Name) : Nat → List Group → Held → Place → Option Body
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => some .done
  | _ + 1, .atom .stop :: _, _, _ => some .ret
  | n + 1, .set v e :: .set _ (.lit _) :: .atom (.send _ _ c) :: .atom (.ask z) :: r, h, p =>
    raiseStep g num n (.ask (varName z) (num c) (raiseNum h e)) r ((v, none) :: h) p
  | n + 1, .set _ e :: .set _ (.lit _) :: .atom (.send _ _ c) :: r, h, p =>
    raiseStep g num n (.send (num c) (raiseNum h e)) r h p
  | n + 1, .set _ e :: .atom (.load x a _) :: r, h, p =>
    if (findSlot p.vars (varName x)).isSome then
      raiseStep g num n (.setLoad (varName x) (varName a) (raiseNum h e)) r h p
    else raiseStep g num n (.letLoad (varName x) true (varName a) (raiseNum h e)) r ((x, none) :: h) p
  | n + 1, .set _ e :: .set _ f :: .atom (.store a _ _) :: r, h, p =>
    raiseStep g num n (.store (varName a) (raiseNum h e) (raiseNum h f)) r h p
  | n + 1, .set l e :: .set _ _ :: .atom (.allocS a _ _) :: .ite _ _ t _ _ :: r, h, p => do
    let e := Num.cast (raiseNum h e) .usize
    let (_, f) ← (e.eval false p.vars p.facts).toOption
    let s ← raiseBody g num n t h { p with facts := f }
    raiseStep g num n (.alloc (varName a) true e s) r ((l, some a) :: h) p
  | n + 1, .set _ (.lit i) :: .set _ _ :: .set _ _ :: .looks q :: .ite _ _ t _ _ :: .atom (.payload x _) :: r, h,
      p => do
    let s ← raiseBody g num n t h { p with vars := goneSlot p.vars (varName q) }
    raiseStep g num n (.poll (varName x) true (varName q) i s) r ((x, none) :: h) p
  | n + 1, .set x e :: r, h, p =>
    if (findSlot p.vars (varName x)).isSome then raiseStep g num n (.setNum (varName x) (raiseNum h e)) r h p
    else raiseStep g num n (.letNum (varName x) true (some .u64) (.cast (raiseNum h e) .u64)) r ((x, none) :: h) p
  | n + 1, .atom (.free a) :: r, h, p => raiseStep g num n (.free (varName a)) r h p
  | n + 1, .ite _ cs t els e :: r, h, p => do
    let c := raiseCond h cs
    let s ← raiseBody g num n t h { p with facts := ← (assumeAll false none p.vars c.all p.facts).toOption }
    if els then do
      let u ← raiseBody g num n e h { p with facts := ← (c.unless p.vars p.facts).toOption }
      raiseStep g num n (.alt c s u) r h p
    else raiseStep g num n (.ite c s) r h p
  | n + 1, .loop cs b :: r, h, p => raiseLoop g num n cs [] b r h p
  | n + 1, .assert cs :: r, h, p =>
    let (as, r') := leading (.assert cs :: r)
    let whole : Option Body := match r' with
      | .loop cs' b :: r'' => raiseLoop g num n cs' as b r'' h p
      | _ => none
    match whole with
    | some b => some b
    | none => raiseStep g num n (.assert (raiseCond h cs)) r h p
  | _ + 1, _, _, _ => none
/-- The statement `f` and the body the groups after it mean. -/
def raiseStep (g : Decls) (num : Nat → Name) : Nat → (Body → Body) → List Group → Held → Place → Option Body
  | 0, _, _, _, _ => none
  | n + 1, f, r, h, p =>
    if r.isEmpty then some (f .done) else do
      let k ← raiseBody g num n r h (← placeAfter g f p)
      return f k
/-- A loop with the invariants `invs`, and the groups `r` after it. -/
def raiseLoop (g : Decls) (num : Nat → Name) : Nat → List KExpr → List (List KExpr) → List Group → List Group →
    Held → Place → Option Body
  | 0, _, _, _, _, _, _ => none
  | n + 1, cs, invs, b, r, h, p => do
    let c := raiseCond h cs
    let is := invs.map (raiseCond h)
    let (b, m) := splitTail b
    let (mea, b) ← match m with
      | some (a, none) => pure (raiseNum h a, b.drop 1)
      | some (a, some e) => pure (Num.bin .sub (raiseNum h a) (raiseNum h e), b.drop 2)
      | none => match b with
        | .set _ a :: b => pure (raiseNum h a, b)
        | _ => none
    let b ← if m.isNone then pure b else
      if areAsserts invs (b.drop (b.length - invs.length)) then pure (b.take (b.length - invs.length)) else none
    let q ← (loopHead g c is mea ((setsAll b).map varName) p).toOption
    let s ← raiseBody g num n b h (← (loopBody c mea q).toOption)
    let f := Body.loop c is mea s
    let _ ← placeAfter g f p
    raiseStep g num n f r h p
end

/-- The numbers a header declares: its memory limit, the parties of its channels, and its questions. -/
def readHeader (ds : List (Option DeclLine)) : Option (Nat × List Nat × List Nat) := do
  let l ← ds.findSome? fun | some (.memLimit 0 n) => some n | _ => none
  let qs ← ds.findSome? fun | some (.asks 0 qs) => some qs | _ => none
  return (l, ds.filterMap (fun | some (.channel _ p _) => some p | _ => none), qs)

/-- A program that may have the core text `text`. -/
def raise (text : String) : Option Prog := do
  let (l, ps, qs) ← readHeader (declsOf text)
  let forms := (lineForms text).drop (headerLen text)
  let (gs, _) ← readGroups (forms.length + 1) forms
  let atoms := forms.flatMap fun | .atom s => (stmtOperands s).filterMap regOfOperand
                                 | .assign x _ => (regOfOperand x).toList | _ => []
  let regs := atoms.foldl (fun m r => max m (r + 1)) 0
  let depth := forms.foldl (fun m f => match f with
    | .assign _ e => max m (((readExpr e).map KExpr.depth).getD 0) | _ => m) 0
  let party (n : Nat) : Name := 'p' :: decimal n
  let link (n : Nat) : Name := 'c' :: decimal n
  let parties := (declLines text).filterMap fun | .outside n _ => some (party n) | _ => none
  let links := (ps.zip (List.range ps.length)).map fun x => (⟨link (x.2 + 1), qs.contains (x.2 + 1), party x.1⟩ : Link)
  let p : Prog := ⟨true, [("a".toList, l - regs - depth)], parties, links, "m".toList, "a".toList, .done⟩
  let b ← raiseBody p.decls link (16 * gs.length + 64 * forms.length + 64) gs.dropLast [] .start
  return { p with body := b }

/-- `p` is an accepted program with the core text `text`. -/
def Prog.fitsText (p : Prog) (text : String) : Bool :=
  p.accept.toOption.isSome && p.text == text && decide (text.toList.length ≤ textLimit)

/-- An accepted program with the core text `text`: the one read back from it, else the first of all programs up to the
    limit of size. The first way is quick; the second decides, and only its answer matters. The compiler needs neither:
    each text it gives out is accepted (`compile_accepts`). -/
def accepted? (text : String) : Option {p : Prog // p.fitsText text = true} :=
  let ask (p : Prog) := if h : p.fitsText text = true then some ⟨p, h⟩ else none
  (raise text).bind ask <|> ofProg sizeLimit ask

/-- The checker of core texts: there is an accepted program with this text. -/
def accepts (text : String) : Bool := (accepted? text).isSome

end Gabbro.Core.Lang.M0a
