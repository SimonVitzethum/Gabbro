module

public import Core.Trusted.Decl.TextWords
public import Core.Trusted.Decl.WellFormed
public import Core.Trusted.Instr

/-
  The surface AST of the language at skeleton depth (PERFECT-MODEL §8, M1 foundations): one form per program line,
  each form carrying the operands its words name — a decimal word is the number itself, any other word in a register
  position is the register the text names there. The forms are data; what they mean is their elaboration into the
  instruction inventory (`elaborateStmt`, one short rule per form), and which token streams are forms is the parse
  framework's business, built on `parseLine`'s dispatch. The surface forms of `dokumente/SYNTAX.md` beyond this
  skeleton are inventoried in `Core.Ast.Inventory` and open until their translation into this skeleton exists
  (PERFECT-MODEL §8.7); what is stated here is the AST the elaboration reads. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A decimal natural written as a word, if the word is one. -/
def natWord (w : List Char) : Option Nat :=
  if w.isEmpty then none
  else w.foldl (fun o ch => o.bind fun n => if ch.isDigit then some (n * 10 + (ch.toNat - '0'.toNat)) else none) (some
    0)

/-- The register names of a program text in order of first appearance: the allocation a register word
    draws its index from. Every word of every program line is a candidate name, so distinct non-decimal
    names get distinct indices and the same name the same index, which is all the skeleton reading needs;
    the text elaboration shifts these indices above every numeric register (`Form.namedRegs`). -/
def regNames (text : String) : List (List Char) :=
  (((splitChars (· == '\n') (stripText 0 text.toList)).dropWhile headerLine).flatMap fun line =>
    splitChars (fun ch => !(ch.isAlphanum || ch == '_' || (127 < ch.toNat && ch.toNat ≠ 160))) line).foldl
      (fun acc w => if acc.contains w then acc else acc ++ [w]) []

/-- The memory order a word names. -/
def orderOfWord (w : List Char) : Option Order :=
  if w == "na".toList then some .na
  else if w == "rlx".toList then some .rlx
  else if w == "acq".toList then some .acq
  else if w == "rel".toList then some .rel
  else if w == "acqRel".toList then some .acqRel
  else if w == "sc".toList then some .sc
  else if w == "beforeDevice".toList then some .beforeDevice
  else if w == "afterDevice".toList then some .afterDevice
  else none

/-- The arithmetic operation a word names. -/
def arithOfWord (w : List Char) : Option ArithOp :=
  if w == "add".toList then some .add
  else if w == "sub".toList then some .sub
  else if w == "mul".toList then some .mul
  else if w == "div".toList then some .div
  else if w == "mod".toList then some .mod
  else if w == "eq".toList then some .eq
  else if w == "lt".toList then some .lt
  else if w == "land".toList then some .land
  else if w == "lor".toList then some .lor
  else none

/-- An operand of a form, as written: a decimal number, or the name of a register. -/
inductive Operand where
  | num (n : Nat)
  | name (w : List Char)
  deriving DecidableEq

/-- Parse an operand word: decimal words are numbers, every other word is a register name. -/
def parseOperand (w : List Char) : Operand :=
  match natWord w with
  | some n => .num n
  | none => .name w

/-- Elaborate an operand to a register index under a name allocation: a number is itself, a name is
    its index by first appearance. -/
def elaborateOperand (names : List (List Char)) : Operand → Reg
  | .num n => n
  | .name w => names.findIdx (· == w)

/-- An optional operand as written: the word `none` for absent, any other word present. -/
def parseOptOperand (w : List Char) : Option Operand :=
  if w == "none".toList then none else some (parseOperand w)

/-- One form of the language at skeleton depth: an instruction with its operands as written.
    Allocation layouts are not written in the form; the elaboration gives every allocation the total
    layout of one word of type `0` at every offset, so only the runtime size bounds its accesses. -/
inductive Stmt where
  | const (r : Operand) (n : Nat)
  | arith (o : ArithOp) (r a b : Operand)
  | jump (t : Nat)
  | branch (r : Operand) (t : Nat)
  | alloc (k size : Operand) (label kind purpose : Nat) (exec : Bool)
  | allocS (k st size : Operand) (label kind purpose : Nat) (exec : Bool)
  | free (k : Operand)
  | load (r k off : Operand) (order : Order) (ty width : Nat) (part : Option (Operand × Nat) := none)
  | store (k off v : Operand) (order : Order) (ty width : Nat) (auth : Option Operand)
      (part : Option (Operand × Nat) := none)
  | rmw (op : RmwOp Operand) (r k off v : Operand) (order : Order) (ty width : Nat)
      (part : Option (Operand × Nat) := none)
  | fence (order : Order)
  | send (qid payload : Operand) (label channel : Nat) (released : Bool) (auth : Option Operand)
  | ask (qid : Operand)
  | take (m qid : Operand)
  | grant (k dst : Operand) (auth : Option Operand)
  | pick (k i : Operand)
  | quarantine (k : Operand)
  | revoke (k : Operand)
  | erase (k : Operand)
  | persist (k : Operand)
  | protect (k : Operand)
  | spawn (st c : Operand) (d : Nat)
  | join (c : Operand)
  | stop
  | switchDomain (d : Nat)
  | clock (r : Operand)
  | crypto (key : Operand) (nonce : Option Operand) (purpose : Nat) (algo : Option Operand)
  | wrap (key dest : Operand)
  | lock (l rank : Nat)
  | unlock (l : Nat)
  | ctEq (r a b : Operand)
  | mark (p : Nat)
  | require (p : Nat)
  | assert (r : Operand)
  | msgPayload (r m : Operand)
  | msgPresent (r m : Operand)
  | share (k dst : Operand)
  | hash (r a b : Operand)
  | mac (r key data : Operand) (purpose : Nat)
  | flushTiming
  | preempt (r : Operand)
  | allocP (k st pages : Operand) (label purpose : Nat) (device : Bool := false)
  deriving DecidableEq

/-- The width of an access as written: the words of its slot and, if it covers a part of the word, the register of the
    first byte and the number of bytes. -/
def elaborateWidth (names : List (List Char)) (width : Nat) (part : Option (Operand × Nat)) : Width :=
  { words := width, part := part.map fun p => (elaborateOperand names p.1, p.2) }

/-- The operation a word names, with the operands after it: `cas` and `casweak` name the register of the expected number
    first. -/
def parseRmw (w : List Char) (rest : List (List Char)) : Option (RmwOp Operand × List (List Char)) :=
  match [("swap", RmwOp.swap), ("fetchadd", .add), ("fetchand", .land), ("fetchor", .lor), ("fetchxor", .lxor),
      ("fetchmin", .min), ("fetchmax", .max), ("fetchmins", .smin), ("fetchmaxs", .smax)].find? fun p =>
        w == p.1.toList with
  | some p => some (p.2, rest)
  | none => match rest with
    | e :: rest => if w == "cas".toList ∨ w == "casweak".toList then
        some (.cas (parseOperand e) (w == "casweak".toList), rest) else none
    | [] => none

/-- An operation with its register elaborated. -/
def RmwOp.elaborate (names : List (List Char)) : RmwOp Operand → RmwOp Reg
  | .swap => .swap | .add => .add | .land => .land | .lor => .lor | .lxor => .lxor
  | .min => .min | .max => .max | .smin => .smin | .smax => .smax
  | .cas e weak => .cas (elaborateOperand names e) weak

/-- The elaboration of a form under a register-name allocation: the instruction it means. -/
def elaborateStmt (names : List (List Char)) : Stmt → Instr
  | .const r n => .const (elaborateOperand names r) n
  | .arith o r a b => .arith o (elaborateOperand names r) (elaborateOperand names a) (elaborateOperand names b)
  | .jump t => .jump t
  | .branch r t => .branch (elaborateOperand names r) t
  | .alloc k size label kind purpose exec =>
    .alloc (elaborateOperand names k) (elaborateOperand names size) label kind purpose
      (fun _ => some (0, 1)) exec
  | .allocS k st size label kind purpose exec =>
    .allocS (elaborateOperand names k) (elaborateOperand names st) (elaborateOperand names size) label kind
      purpose (fun _ => some (0, 1)) exec
  | .free k => .free (elaborateOperand names k)
  | .load r k off order ty width part =>
    .load (elaborateOperand names r) (elaborateOperand names k) (elaborateOperand names off) order ty
      (elaborateWidth names width part)
  | .store k off v order ty width auth part =>
    .store (elaborateOperand names k) (elaborateOperand names off) (elaborateOperand names v) order ty
      (elaborateWidth names width part) (auth.map (elaborateOperand names))
  | .rmw op r k off v order ty width part =>
    .rmw (op.elaborate names) (elaborateOperand names r) (elaborateOperand names k) (elaborateOperand names off)
      (elaborateOperand names v) order ty (elaborateWidth names width part)
  | .fence order => .fence order
  | .send qid payload label channel released auth =>
    .send (elaborateOperand names qid) (elaborateOperand names payload) label channel released
      (auth.map (elaborateOperand names))
  | .ask qid => .ask (elaborateOperand names qid)
  | .take m qid => .take (elaborateOperand names m) (elaborateOperand names qid)
  | .grant k dst auth =>
    .grant (elaborateOperand names k) (elaborateOperand names dst) (auth.map (elaborateOperand names))
  | .pick k i => .pick (elaborateOperand names k) (elaborateOperand names i)
  | .quarantine k => .quarantine (elaborateOperand names k)
  | .revoke k => .revoke (elaborateOperand names k)
  | .erase k => .erase (elaborateOperand names k)
  | .persist k => .persist (elaborateOperand names k)
  | .protect k => .protect (elaborateOperand names k)
  | .spawn st c d => .spawn (elaborateOperand names st) (elaborateOperand names c) d
  | .join c => .join (elaborateOperand names c)
  | .stop => .stop
  | .switchDomain d => .switchDomain d
  | .clock r => .clock (elaborateOperand names r)
  | .crypto key nonce purpose algo =>
    .crypto (elaborateOperand names key) (nonce.map (elaborateOperand names)) purpose
      (algo.map (elaborateOperand names))
  | .wrap key dest => .wrap (elaborateOperand names key) (elaborateOperand names dest)
  | .lock l rank => .lock l rank
  | .unlock l => .unlock l
  | .ctEq r a b => .ctEq (elaborateOperand names r) (elaborateOperand names a) (elaborateOperand names b)
  | .mark p => .mark p
  | .require p => .require p
  | .assert r => .assert (elaborateOperand names r)
  | .msgPayload r m => .msgPayload (elaborateOperand names r) (elaborateOperand names m)
  | .msgPresent r m => .msgPresent (elaborateOperand names r) (elaborateOperand names m)
  | .share k dst => .share (elaborateOperand names k) (elaborateOperand names dst)
  | .hash r a b => .hash (elaborateOperand names r) (elaborateOperand names a) (elaborateOperand names b)
  | .mac r key data purpose =>
    .mac (elaborateOperand names r) (elaborateOperand names key) (elaborateOperand names data) purpose
  | .flushTiming => .flushTiming
  | .preempt r => .preempt (elaborateOperand names r)
  | .allocP k st pages label purpose device =>
    .allocP (elaborateOperand names k) (elaborateOperand names st) (elaborateOperand names pages) label
      { purpose := purpose, device := device }

/-- The executable mark of an allocation line: a trailing `x` word, the operands before it. -/
def execFlag (words : List (List Char)) : Bool × List (List Char) :=
  match words.getLast? with
  | some w => if w == "x".toList then (true, words.dropLast) else (false, words)
  | none => (false, words)

/-- Parse one program line to the form its head word names, one word per form: operands are read as written (decimal
    words are numbers, other words are register names, `none` is an absent optional register), and
    a line whose head word names no form, or whose operands do not parse, has no parse. An access of a part of a word
    ends with the register of the first byte and the number of bytes. -/
def parseLineWords (words : List (List Char)) : Option Stmt :=
  match words with
  | [] => none
  | w :: rest =>
    if w == "const".toList then
      match rest with
      | [r, n] => do return .const (parseOperand r) (← natWord n)
      | _ => none
    else if w == "arith".toList then
      match rest with
      | [op, r, a, b] => do return .arith (← arithOfWord op) (parseOperand r) (parseOperand a) (parseOperand b)
      | _ => none
    else if w == "jump".toList then
      match rest with
      | [t] => do return .jump (← natWord t)
      | _ => none
    else if w == "branch".toList then
      match rest with
      | [r, t] => do return .branch (parseOperand r) (← natWord t)
      | _ => none
    else if w == "alloc".toList then
      let (exec, ops) := execFlag rest
      match ops with
      | [k, size, label, kind, purpose] => do
        return .alloc (parseOperand k) (parseOperand size) (← natWord label) (← natWord kind)
          (← natWord purpose) exec
      | _ => none
    else if w == "allocS".toList then
      let (exec, ops) := execFlag rest
      match ops with
      | [k, st, size, label, kind, purpose] => do
        return .allocS (parseOperand k) (parseOperand st) (parseOperand size) (← natWord label)
          (← natWord kind) (← natWord purpose) exec
      | _ => none
    else if w == "free".toList then
      match rest with
      | [k] => some (.free (parseOperand k))
      | _ => none
    else if w == "load".toList then
      match rest with
      | [r, k, off, ord, ty, width] => do
        return .load (parseOperand r) (parseOperand k) (parseOperand off) (← orderOfWord ord)
          (← natWord ty) (← natWord width)
      | [r, k, off, ord, ty, width, first, len] => do
        return .load (parseOperand r) (parseOperand k) (parseOperand off) (← orderOfWord ord)
          (← natWord ty) (← natWord width) (some (parseOperand first, ← natWord len))
      | _ => none
    else if w == "store".toList then
      match rest with
      | [k, off, v, ord, ty, width] => do
        return .store (parseOperand k) (parseOperand off) (parseOperand v) (← orderOfWord ord)
          (← natWord ty) (← natWord width) none
      | [k, off, v, ord, ty, width, auth] => do
        return .store (parseOperand k) (parseOperand off) (parseOperand v) (← orderOfWord ord)
          (← natWord ty) (← natWord width) (parseOptOperand auth)
      | [k, off, v, ord, ty, width, auth, first, len] => do
        return .store (parseOperand k) (parseOperand off) (parseOperand v) (← orderOfWord ord)
          (← natWord ty) (← natWord width) (parseOptOperand auth) (some (parseOperand first, ← natWord len))
      | _ => none
    else if let some (op, rest) := parseRmw w rest then
      match rest with
      | [r, k, off, v, ord, ty, width] => do
        return .rmw op (parseOperand r) (parseOperand k) (parseOperand off) (parseOperand v)
          (← orderOfWord ord) (← natWord ty) (← natWord width)
      | [r, k, off, v, ord, ty, width, first, len] => do
        return .rmw op (parseOperand r) (parseOperand k) (parseOperand off) (parseOperand v)
          (← orderOfWord ord) (← natWord ty) (← natWord width) (some (parseOperand first, ← natWord len))
      | _ => none
    else if w == "fence".toList then
      match rest with
      | [ord] => do return .fence (← orderOfWord ord)
      | _ => none
    else if w == "send".toList then
      match rest with
      | [qid, payload, label, channel, released] => do
        return .send (parseOperand qid) (parseOperand payload) (← natWord label) (← natWord channel)
          ((← natWord released) != 0) none
      | [qid, payload, label, channel, released, auth] => do
        return .send (parseOperand qid) (parseOperand payload) (← natWord label) (← natWord channel)
          ((← natWord released) != 0) (parseOptOperand auth)
      | _ => none
    else if w == "ask".toList then
      match rest with
      | [qid] => some (.ask (parseOperand qid))
      | _ => none
    else if w == "take".toList then
      match rest with
      | [m, qid] => some (.take (parseOperand m) (parseOperand qid))
      | _ => none
    else if w == "grant".toList then
      match rest with
      | [k, dst] => some (.grant (parseOperand k) (parseOperand dst) none)
      | [k, dst, auth] => some (.grant (parseOperand k) (parseOperand dst) (parseOptOperand auth))
      | _ => none
    else if w == "pick".toList then
      match rest with
      | [k, i] => some (.pick (parseOperand k) (parseOperand i))
      | _ => none
    else if w == "quarantine".toList then
      match rest with
      | [k] => some (.quarantine (parseOperand k))
      | _ => none
    else if w == "revoke".toList then
      match rest with
      | [k] => some (.revoke (parseOperand k))
      | _ => none
    else if w == "erase".toList then
      match rest with
      | [k] => some (.erase (parseOperand k))
      | _ => none
    else if w == "persist".toList then
      match rest with
      | [k] => some (.persist (parseOperand k))
      | _ => none
    else if w == "protect".toList then
      match rest with
      | [k] => some (.protect (parseOperand k))
      | _ => none
    else if w == "spawn".toList then
      match rest with
      | [st, c, d] => do return .spawn (parseOperand st) (parseOperand c) (← natWord d)
      | _ => none
    else if w == "join".toList then
      match rest with
      | [c] => some (.join (parseOperand c))
      | _ => none
    else if w == "stop".toList then
      match rest with
      | [] => some .stop
      | _ => none
    else if w == "switchDomain".toList then
      match rest with
      | [d] => do return .switchDomain (← natWord d)
      | _ => none
    else if w == "clock".toList then
      match rest with
      | [r] => some (.clock (parseOperand r))
      | _ => none
    else if w == "crypto".toList then
      match rest with
      | [key, nonce, purpose, algo] => do
        return .crypto (parseOperand key) (parseOptOperand nonce) (← natWord purpose)
          (parseOptOperand algo)
      | _ => none
    else if w == "wrap".toList then
      match rest with
      | [key, dest] => some (.wrap (parseOperand key) (parseOperand dest))
      | _ => none
    else if w == "lock".toList then
      match rest with
      | [l, rank] => do return .lock (← natWord l) (← natWord rank)
      | _ => none
    else if w == "unlock".toList then
      match rest with
      | [l] => do return .unlock (← natWord l)
      | _ => none
    else if w == "ctEq".toList then
      match rest with
      | [r, a, b] => some (.ctEq (parseOperand r) (parseOperand a) (parseOperand b))
      | _ => none
    else if w == "mark".toList then
      match rest with
      | [p] => do return .mark (← natWord p)
      | _ => none
    else if w == "require".toList then
      match rest with
      | [p] => do return .require (← natWord p)
      | _ => none
    else if w == "assert".toList then
      match rest with
      | [r] => some (.assert (parseOperand r))
      | _ => none
    else if w == "msgPayload".toList then
      match rest with
      | [r, m] => some (.msgPayload (parseOperand r) (parseOperand m))
      | _ => none
    else if w == "msgPresent".toList then
      match rest with
      | [r, m] => some (.msgPresent (parseOperand r) (parseOperand m))
      | _ => none
    else if w == "share".toList then
      match rest with
      | [k, dst] => some (.share (parseOperand k) (parseOperand dst))
      | _ => none
    else if w == "hash".toList then
      match rest with
      | [r, a, b] => some (.hash (parseOperand r) (parseOperand a) (parseOperand b))
      | _ => none
    else if w == "mac".toList then
      match rest with
      | [r, key, data, purpose] => do
        return .mac (parseOperand r) (parseOperand key) (parseOperand data) (← natWord purpose)
      | _ => none
    else if w == "flushTiming".toList then
      match rest with
      | [] => some .flushTiming
      | _ => none
    else if w == "preempt".toList then
      match rest with
      | [r] => some (.preempt (parseOperand r))
      | _ => none
    else if w == "allocP".toList then
      match rest with
      | [k, st, pages, label, purpose] => do
        return .allocP (parseOperand k) (parseOperand st) (parseOperand pages) (← natWord label) (← natWord purpose)
      | [k, st, pages, label, purpose, kind] => do
        guard (kind == "device".toList)
        return .allocP (parseOperand k) (parseOperand st) (parseOperand pages) (← natWord label) (← natWord purpose)
          true
      | _ => none
    else none

/-- Parse one program line: a line of word and separator characters only, split to words and dispatched
    on its head word; any other line has no parse. -/
def parseLine (line : List Char) : Option Stmt :=
  if line.all (fun ch => isWordChar ch || isSepChar ch) then
    parseLineWords (splitChars (fun ch => !isWordChar ch) line)
  else none

end Gabbro.Core.Ref
