module

public import Core.Trusted.Decl.Ast
public import Core.Trusted.Decl.TextWords

/-
  The forms of a program text and their fragments (PERFECT-MODEL §8.7). A program line is an instruction form (`Stmt`),
  an assignment `r = e` of an expression, or a line of a block: `if r {`, `} else {`, `while r {`, `}`. Each line
  elaborates to a fragment of instructions, and the fragments are placed one after another in line order, every line at
  the address after the fragments before it; a blank line takes no address, a header or unreadable line one address with
  no instruction. A jump or branch form names a line, and goes to that line's address. So a text of instruction forms
  only keeps one address per line, and a block or an expression is the code of its fragments. In an expression a decimal
  word is a constant, any other word a register; `+ - * / % < = & |` are the arithmetic operations (`=` compares),
  binding from `|` (loosest) to `* / %` (tightest), all to the left, with parentheses. An expression computes into
  registers above every register the text can name (`tempBase`), so it changes no register but the one assigned.
 -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A token of an expression: a word, an operation, a parenthesis, or a character no expression has. -/
inductive Tok where
  | word (w : List Char)
  | op (o : ArithOp)
  | lp
  | rp
  | bad

/-- The operation a character names in an expression. -/
def opOfChar (ch : Char) : Option ArithOp :=
  if ch == '+' then some .add else if ch == '-' then some .sub else if ch == '*' then some .mul
  else if ch == '/' then some .div else if ch == '%' then some .mod else if ch == '<' then some .lt
  else if ch == '=' then some .eq else if ch == '&' then some .land else if ch == '|' then some .lor
  else none

/-- One character of the tokenizer: extend the word, or end it and add the character's token. -/
def tokStep (st : List Tok × List Char) (ch : Char) : List Tok × List Char :=
  if isWordChar ch then (st.1, st.2 ++ [ch])
  else
    let ts := if st.2.isEmpty then st.1 else Tok.word st.2 :: st.1
    if ch == '(' then (Tok.lp :: ts, [])
    else if ch == ')' then (Tok.rp :: ts, [])
    else match opOfChar ch with
      | some o => (Tok.op o :: ts, [])
      | none => (if isSepChar ch then ts else Tok.bad :: ts, [])

/-- The tokens of an expression text. -/
def tokenize (cs : List Char) : List Tok :=
  let st := cs.foldl tokStep ([], [])
  (if st.2.isEmpty then st.1 else Tok.word st.2 :: st.1).reverse

/-- How tightly an operation binds. -/
def ArithOp.prec : ArithOp → Nat
  | .lor => 1
  | .land => 2
  | .eq => 3
  | .lt => 3
  | .add => 4
  | .sub => 4
  | .mul => 5
  | .div => 5
  | .mod => 5

/-- An expression: a constant, a register, or an operation on two expressions. -/
inductive Expr where
  | lit (n : Nat)
  | reg (w : List Char)
  | bin (o : ArithOp) (a b : Expr)

/-- A word of an expression: a decimal word is a constant, any other word a register. -/
def wordExpr (w : List Char) : Expr :=
  match natWord w with
  | some n => .lit n
  | none => .reg w

/-- The operations after a left operand that bind at least as tightly as `minPrec`, each with its right
    operand read by `sub` at the next tighter level (precedence climbing, `n` steps at most). -/
def climb (sub : Nat → List Tok → Option (Expr × List Tok)) : Nat → Nat → Expr → List Tok →
    Option (Expr × List Tok)
  | 0, _, _, _ => none
  | n + 1, minPrec, lhs, toks =>
    match toks with
    | Tok.op o :: rest =>
      if o.prec < minPrec then some (lhs, toks)
      else match sub (o.prec + 1) rest with
        | some (rhs, rest') => climb sub n minPrec (.bin o lhs rhs) rest'
        | none => none
    | [] => some (lhs, toks)
    | Tok.word _ :: _ => some (lhs, toks)
    | Tok.lp :: _ => some (lhs, toks)
    | Tok.rp :: _ => some (lhs, toks)
    | Tok.bad :: _ => some (lhs, toks)

/-- Read an expression whose operations bind at least as tightly as `minPrec` (`fuel` levels deep). -/
def parseExpr : Nat → Nat → List Tok → Option (Expr × List Tok)
  | 0, _, _ => none
  | fuel + 1, minPrec, toks =>
    let primary : Option (Expr × List Tok) :=
      match toks with
      | Tok.word w :: rest => some (wordExpr w, rest)
      | Tok.lp :: rest =>
        match parseExpr fuel 0 rest with
        | some (e, Tok.rp :: rest') => some (e, rest')
        | some (_, _) => none
        | none => none
      | Tok.op _ :: _ => none
      | Tok.rp :: _ => none
      | Tok.bad :: _ => none
      | [] => none
    match primary with
    | some (lhs, rest) => climb (fun mp ts => parseExpr fuel mp ts) (rest.length + 1) minPrec lhs rest
    | none => none

/-- The whole of an expression text, if it is one expression. -/
def parseWholeExpr (cs : List Char) : Option Expr :=
  let toks := tokenize cs
  match parseExpr (toks.length + 1) 0 toks with
  | some (e, []) => some e
  | some (_, _ :: _) => none
  | none => none

/-- The code that computes `e` into register `dst`, with scratch registers from `t` on: an operation computes
    its left operand into `t`, its right one into `t + 1` (each with scratch registers from `t + 2`), then
    combines them; a register is copied by `lor` with itself. -/
def compileExpr (names : List (List Char)) : Expr → Reg → Reg → List Instr
  | .lit n, dst, _ => [.const dst n]
  | .reg w, dst, _ => [.arith .lor dst (elaborateOperand names (.name w)) (elaborateOperand names (.name w))]
  | .bin o a b, dst, t =>
    compileExpr names a t (t + 2) ++ compileExpr names b (t + 1) (t + 2) ++ [.arith o dst t (t + 1)]

/-- A program line read as a form. -/
inductive LineForm where
  | empty
  | bad
  | atom (s : Stmt)
  | assign (r : Operand) (e : Expr)
  | ifL (r : Operand)
  | elseL
  | whileL (r : Operand)
  | endL

/-- The block form of a line with a brace: `if r {` and `while r {` open a block, `} else {` turns an `if`
    to its other branch, `}` closes a block; a line with a brace count other than (1, 0), (0, 1) or (1, 1) is bad. -/
def blockForm (opens closes : Nat) (words : List (List Char)) : LineForm :=
  match opens, closes, words with
  | 1, 0, [w, r] =>
    if w == "if".toList then .ifL (parseOperand r)
    else if w == "while".toList then .whileL (parseOperand r) else .bad
  | 1, 1, [w] => if w == "else".toList then .elseL else .bad
  | 0, 1, [] => .endL
  | _, _, _ => .bad

/-- Read one program line: a block line where it has a brace (`{` only as its last character that is no separator, `}`
only as its first, so `{ else }` and `{ if r` are bad), an assignment where it has `=` and one unparenthesised
word before it, otherwise an instruction form of word and separator characters only; a line of no words is empty, any
other line is bad (so is a declaration line, which only the header may hold). -/
def classifyLine (line : List Char) : LineForm :=
  let words := splitChars (fun ch => !isWordChar ch) line
  if line.contains '{' || line.contains '}' then
    let cs := line.filter fun ch => !isSepChar ch
    if line.all (fun ch => isWordChar ch || isSepChar ch || ch == '{' || ch == '}') &&
        (!line.contains '{' || cs.getLast? == some '{') && (!line.contains '}' || cs.head? == some '}') then
      blockForm (line.countP (· == '{')) (line.countP (· == '}')) words
    else .bad
  else if line.contains '=' then
    match splitChars (fun ch => !isWordChar ch) (line.takeWhile (· != '=')),
        parseWholeExpr ((line.dropWhile (· != '=')).drop 1) with
    | [r], some e =>
      if (line.takeWhile (· != '=')).all (fun ch => isWordChar ch || isSepChar ch) then
        .assign (parseOperand r) e
      else .bad
    | _, _ => .bad
  else if line.all (fun ch => isWordChar ch || isSepChar ch) then
    match parseLine line with
    | some s => .atom s
    | none => if words.isEmpty then .empty else .bad
  else .bad

/-- The raw lines of a program text, after comments are stripped. -/
def rawLines (text : String) : List (List Char) := splitCharsAll (· == '\n') (stripText 0 text.toList)

/-- The forms of every raw line of a text. -/
def lineForms (text : String) : List LineForm := (rawLines text).map classifyLine

/-- The number of header lines of a text: its leading empty and `declare` lines. -/
def headerLen (text : String) : Nat := ((rawLines text).takeWhile headerLine).length

/-- The register operands of a form, as written. -/
def stmtOperands : Stmt → List Operand
  | .const r _ => [r] | .arith _ r a b => [r, a, b] | .jump _ => [] | .branch r _ => [r]
  | .alloc k size _ _ _ _ => [k, size] | .allocS k st size _ _ _ _ => [k, st, size]
  | .free k => [k] | .quarantine k => [k] | .revoke k => [k]
  | .erase k => [k] | .persist k => [k] | .protect k => [k]
  | .load r k off _ _ _ part => [r, k, off] ++ (part.map Prod.fst).toList
  | .store k off v _ _ _ auth part => [k, off, v] ++ auth.toList ++ (part.map Prod.fst).toList
  | .rmw op r k off v _ _ _ part => [r, k, off, v] ++ op.regs ++ (part.map Prod.fst).toList | .fence _ => []
  | .send qid payload _ _ _ auth => [qid, payload] ++ auth.toList
  | .ask qid => [qid] | .join c => [c] | .stop => []
  | .take m qid => [m, qid] | .pick k i => [k, i]
  | .grant k dst auth => [k, dst] ++ auth.toList
  | .spawn st c _ => [st, c] | .switchDomain _ => [] | .clock r => [r]
  | .crypto key nonce _ algo => [key] ++ nonce.toList ++ algo.toList
  | .wrap key dest => [key, dest] | .lock _ _ => [] | .unlock _ => []
  | .ctEq r a b => [r, a, b] | .mark _ => [] | .require _ => []
  | .assert r => [r] | .msgPayload r m => [r, m] | .preempt r => [r]
  | .msgPresent r m => [r, m] | .share k dst => [k, dst]
  | .hash r a b => [r, a, b] | .mac r key data _ => [r, key, data]
  | .flushTiming => [] | .allocP k st pages _ _ _ => [k, st, pages]

/-- The number, or name, a register operand names, if any. -/
def operandNum : Operand → Option Nat
  | .num n => some n
  | .name _ => none

/-- The register operands a line names (an assignment contributes its target). -/
def lineOperands : LineForm → List Operand
  | .atom s => stmtOperands s
  | .assign r _ => [r]
  | .ifL r => [r]
  | .whileL r => [r]
  | _ => []

/-- The names an expression reads. -/
def Expr.names : Expr → List (List Char)
  | .lit _ => []
  | .reg w => [w]
  | .bin _ a b => a.names ++ b.names

/-- Every register a line writes as a word is a name: no digit comes first (so `0x10` and `1_000`, no decimal numbers,
    are refused), and it is not `none`, which as an optional operand means an absent one. -/
def namesRead (f : LineForm) : Bool :=
  ((lineOperands f).filterMap (fun | .name w => some w | .num _ => none) ++
    match f with | .assign _ e => e.names | _ => []).all fun w => w != "none".toList && !w.head?.any Char.isDigit

/-- The numeric registers a line names in register position. -/
def lineRegNums (f : LineForm) : List Nat := (lineOperands f).filterMap operandNum

/-- The greatest numeric register the text names in register position. -/
def maxRegNum (text : String) : Nat :=
  ((lineForms text).flatMap lineRegNums).foldl max 0

/-- The register names of a text above every numeric register it names: the allocation a named
    register elaborates under, so a name and a number never denote the same register. The dummy
    word `[' ']` cannot occur in `regNames` (its words hold no separator), so a name's index in
    this list is `maxRegNum text + 1` plus its index in `regNames text`. -/
def namedRegs (text : String) : List (List Char) :=
  ((List.range (maxRegNum text + 1)).map fun _ => [' ']) ++ regNames text

/-- The first register above every register named in register position: expression scratch lies here. -/
def tempBase (text : String) : Reg :=
  (namedRegs text).length + 1

/-- The index of the line that closes the block opened before `j` (`d` blocks deep): the first `} else {` or
    `}` at depth zero. -/
def closeScan : List LineForm → Nat → Nat → Option Nat
  | [], _, _ => none
  | f :: rest, j, d =>
    match f with
    | .ifL _ => closeScan rest (j + 1) (d + 1)
    | .whileL _ => closeScan rest (j + 1) (d + 1)
    | .endL => if d = 0 then some j else closeScan rest (j + 1) (d - 1)
    | .elseL => if d = 0 then some j else closeScan rest (j + 1) d
    | .empty => closeScan rest (j + 1) d
    | .bad => closeScan rest (j + 1) d
    | .atom _ => closeScan rest (j + 1) d
    | .assign _ _ => closeScan rest (j + 1) d

/-- The line closing the block opened at line `i`. -/
def closeOf (fs : List LineForm) (i : Nat) : Option Nat := closeScan (fs.drop (i + 1)) (i + 1) 0

/-- Line `j` is a `} else {`. -/
def isElseAt (fs : List LineForm) (j : Nat) : Bool :=
  match fs[j]? with
  | some .elseL => true
  | some .empty => false
  | some .bad => false
  | some (.atom _) => false
  | some (.assign _ _) => false
  | some (.ifL _) => false
  | some (.whileL _) => false
  | some .endL => false
  | none => false

/-- The line that opens the block the `}` at line `k` closes: the nearest line before it that opens a
    block (`if` or `while`) closed by it, directly or, for an `if`, through its `} else {`. -/
def openerOf (fs : List LineForm) (k : Nat) : Option Nat :=
  (List.range k).reverse.find? fun i => match fs[i]? with
    | some (.ifL _) => closeOf fs i == some k ||
        ((closeOf fs i).bind fun j => if isElseAt fs j then closeOf fs j else none) == some k
    | some (.whileL _) => closeOf fs i == some k
    | some .empty => false
    | some .bad => false
    | some (.atom _) => false
    | some (.assign _ _) => false
    | some .elseL => false
    | some .endL => false
    | none => false

/-- The number of addresses the fragment of a line takes. -/
def LineForm.size (names : List (List Char)) (tb : Reg) : LineForm → Nat
  | .assign r e => (compileExpr names e (elaborateOperand names r) tb).length
  | .ifL _ => 2
  | .whileL _ => 2
  | .empty => 0
  | .bad => 1
  | .atom _ => 1
  | .elseL => 1
  | .endL => 1

/-- The address of line `t`: the sizes of the fragments before it; past the last line, one address a line. -/
def addrIn (sizes : List Nat) (t : Nat) : Nat := (sizes.take t).sum + (t - sizes.length)

/-- An instruction form with the lines its jump and branch name moved to their addresses. -/
def Stmt.relocate (addr : Nat → Nat) : Stmt → Stmt
  | .jump t => .jump (addr t)
  | .branch r t => .branch r (addr t)
  | s => s

/-- The fragment of line `i` with form `f`, each instruction with the line whose instruction form it is
    (a block line or an assignment performs no effect, so it carries no line). -/
def lineFragment (text : String) (fs : List LineForm) (addr : Nat → Nat) (i : Nat) :
    LineForm → List (Option Instr × Option Nat)
  | .empty => []
  | .bad => [(none, none)]
  | .atom s => [(some (elaborateStmt (namedRegs text) (s.relocate addr)), some i)]
  | .assign r e =>
    (compileExpr (namedRegs text) e (elaborateOperand (namedRegs text) r) (tempBase text)).map fun x => (some x, none)
  | .ifL r => match (closeOf fs i).bind fun j => (fs[j]?).map (j, ·) with
    | some (j, .elseL) => [(some (.branch (elaborateOperand (namedRegs text) r) (addr i + 2)), none),
        (some (.jump (addr j + 1)), none)]
    | some (j, .endL) => [(some (.branch (elaborateOperand (namedRegs text) r) (addr i + 2)), none),
        (some (.jump (addr j + 1)), none)]
    | _ => [(none, none), (none, none)]
  | .elseL => match (closeOf fs i).bind fun k => (fs[k]?).map (k, ·) with
    | some (k, .endL) => [(some (.jump (addr k)), none)]
    | _ => [(none, none)]
  | .whileL r => match (closeOf fs i).bind fun k => (fs[k]?).map (k, ·) with
    | some (k, .endL) => [(some (.branch (elaborateOperand (namedRegs text) r) (addr i + 2)), none),
        (some (.jump (addr k + 1)), none)]
    | _ => [(none, none), (none, none)]
  | .endL => match (openerOf fs i).bind fun j => (fs[j]?).map (j, ·) with
    | some (j, .whileL _) => [(some (.jump (addr j)), none)]
    | some (_, .ifL _) => [(some (.jump (addr i + 1)), none)]
    | _ => [(none, none)]

/-- The placed program of a text: the fragments of its lines in order, each instruction with its site. -/
def placed (text : String) : List (Option Instr × Option Nat) :=
  let fs := lineForms text
  let sizes := fs.map (LineForm.size (namedRegs text) (tempBase text))
  (List.range fs.length).flatMap fun i => (fs[i]?.map (lineFragment text fs (addrIn sizes) i)).getD []

/-- The address of line `l` of a text. -/
def addrOfText (text : String) (l : Nat) : Nat :=
  addrIn ((lineForms text).map (LineForm.size (namedRegs text) (tempBase text))) l

/-- The line whose instruction form the instruction at address `pc` is, if it is one. -/
def lineOfAddr (text : String) (pc : Nat) : Option Nat := ((placed text)[pc]?).bind Prod.snd

/-- Every successor (over `Instr.succs`) of every instruction of the fragment standing at
    `base + j` reaches an instruction of the placed text (never the halt address just past the last
    line, where no instruction stands, and never the address of a blank or bad line). -/
def fragSuccsOkFrom (text : String) (base j : Nat) : List (Option Instr × Option Nat) → Bool
  | [] => true
  | x :: xs => (x.1.elim true fun ins =>
      (ins.succs (base + j)).all fun q => ((placed text)[q]?.bind Prod.fst).isSome) &&
    fragSuccsOkFrom text base (j + 1) xs

/-- A line is read completely: empty, or a form whose fragment has every instruction (a bad/unclosed line has none),
    does not allocate without a failure channel, and every successor of every fragment instruction reaches an
    instruction of the placed text — never the halt address past the last line. So a jump/branch is read only where
    target (and branch fall-through) stand on instructions, an assignment only where the instruction after its last
    fragment instruction does, a structured line only where every successor does. A channel-less `alloc` is not read
    (the provider may refuse any allocation; programs use `allocS`/`allocP` and branch on status). -/
def lineReads (text : String) (fs : List LineForm) (sizes : List Nat) (i : Nat) (f : LineForm) : Bool :=
  match f with
  | .empty => true
  | .bad => false
  | .atom (.alloc ..) => false
  | .atom _ => fragSuccsOkFrom text (addrIn sizes i) 0 (lineFragment text fs (addrIn sizes) i f)
  | .assign _ _ => fragSuccsOkFrom text (addrIn sizes i) 0 (lineFragment text fs (addrIn sizes) i f)
  | .ifL _ => (lineFragment text fs (addrIn sizes) i f).all (·.1.isSome) &&
      fragSuccsOkFrom text (addrIn sizes i) 0 (lineFragment text fs (addrIn sizes) i f)
  | .elseL => (lineFragment text fs (addrIn sizes) i f).all (·.1.isSome) &&
      fragSuccsOkFrom text (addrIn sizes i) 0 (lineFragment text fs (addrIn sizes) i f)
  | .whileL _ => (lineFragment text fs (addrIn sizes) i f).all (·.1.isSome) &&
      fragSuccsOkFrom text (addrIn sizes i) 0 (lineFragment text fs (addrIn sizes) i f)
  | .endL => (lineFragment text fs (addrIn sizes) i f).all (·.1.isSome) &&
      fragSuccsOkFrom text (addrIn sizes i) 0 (lineFragment text fs (addrIn sizes) i f)

/-- A text is well formed: it strips, every character of it is a newline, a tab or printable ASCII (so no look-alike
    letter, bidirectional control or non-breaking space makes it read other than it looks), its declarations are well
    formed, every line past the header is read completely and writes registers as numbers or names (`namesRead`), and
    every declared entry reaches an instruction (never the halt address at the end of the placed program). Named
    registers elaborate above every numeric register (`namedRegs`), so the two never collide and no text is refused for
    the collision. -/
def WellFormedText (text : String) : Prop :=
  (stripText? 0 text.toList).isSome ∧
  (∀ c ∈ text.toList, c = '\n' ∨ c = '\t' ∨ (32 ≤ c.toNat ∧ c.toNat ≤ 126)) ∧ DeclsWellFormed text ∧
  (∀ i f, (lineForms text)[i]? = some f → i < headerLen text ∨
    lineReads text (lineForms text)
      ((lineForms text).map (LineForm.size (namedRegs text) (tempBase text))) i f = true ∧ namesRead f = true) ∧
  ∀ c l, (c, l) ∈ entriesOfText text →
    ((placed text)[addrOfText text l]?.bind Prod.fst).isSome = true

end Gabbro.Core.Ref
