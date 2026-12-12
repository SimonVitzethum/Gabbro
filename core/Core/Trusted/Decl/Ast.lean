module

public import Core.Trusted.Decl.TextWords
public import Core.Trusted.Decl.WellFormed
public import Core.Trusted.Instr

/-
  The surface AST of the language at skeleton depth (PERFECT-MODEL §8, M1 foundations): one form per
  program line, each form carrying the operands its words name — a decimal word is the number itself,
  any other word in a register position is the register the text names there. The forms are data; what
  they mean is their elaboration into the instruction inventory (`elaborateStmt`, one short rule per
  form), and which token streams are forms is the parse framework's business, built on `parseLine`'s
  dispatch. The full surface syntax (named registers bound and scoped, expressions, the forms of
  `SYNTAX.md`) elaborates to this skeleton by the text step's inventory; what is stated here is the
  AST the elaboration reads.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A decimal natural written as a word, if the word is one. -/
def natWord (w : List Char) : Option Nat :=
  if w.isEmpty then none
  else w.foldl (fun o ch => o.bind fun n => if ch.isDigit then some (n * 10 + (ch.toNat - '0'.toNat)) else none) (some 0)

/-- The register names of a program text in order of first appearance: the allocation a register word
    draws its index from. Every word of every program line is a candidate name, so distinct non-decimal
    names get distinct indices and the same name the same index, which is all the skeleton reading needs
    (a decimal word in a register position is that index itself, by convention). -/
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
    Allocation layouts are not written in the form; the elaboration assigns `rawLayout` of the size
    operand's index as the extent (see `Elaborate`). -/
inductive Stmt where
  | const (r : Operand) (n : Nat)
  | arith (o : ArithOp) (r a b : Operand)
  | jump (t : Nat)
  | branch (r : Operand) (t : Nat)
  | alloc (k size : Operand) (label kind purpose : Nat) (exec : Bool)
  | allocS (k st size : Operand) (label kind purpose : Nat) (exec : Bool)
  | free (k : Operand)
  | load (r k off : Operand) (order : Order) (ty width : Nat)
  | store (k off v : Operand) (order : Order) (ty width : Nat) (auth : Option Operand)
  | swap (r k off v : Operand) (order : Order) (ty width : Nat)
  | fence (order : Order)
  | send (qid payload : Operand) (label channel : Nat) (released : Bool) (auth : Option Operand)
  | ask (qid : Operand)
  | take (m qid : Operand)
  | grant (k to : Operand) (auth : Option Operand)
  | pick (k i : Operand)
  | quarantine (k : Operand)
  | revoke (k : Operand)
  | erase (k : Operand)
  | persist (k : Operand)
  | protect (k : Operand)
  | spawn (c : Operand) (d : Nat)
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
  | share (k to : Operand)
  | hash (r a b : Operand)
  | mac (r key data : Operand) (purpose : Nat)
  | flushTiming
  | preempt (r : Operand)
  deriving DecidableEq

/-- The elaboration of a form under a register-name allocation: the instruction it means. -/
def elaborateStmt (names : List (List Char)) : Stmt → Instr
  | .const r n => .const (elaborateOperand names r) n
  | .arith o r a b => .arith o (elaborateOperand names r) (elaborateOperand names a) (elaborateOperand names b)
  | .jump t => .jump t
  | .branch r t => .branch (elaborateOperand names r) t
  | .alloc k size label kind purpose exec =>
    .alloc (elaborateOperand names k) (elaborateOperand names size) label kind purpose
      (rawLayout (elaborateOperand names size)) exec
  | .allocS k st size label kind purpose exec =>
    .allocS (elaborateOperand names k) (elaborateOperand names st) (elaborateOperand names size) label kind
      purpose (rawLayout (elaborateOperand names size)) exec
  | .free k => .free (elaborateOperand names k)
  | .load r k off order ty width =>
    .load (elaborateOperand names r) (elaborateOperand names k) (elaborateOperand names off) order ty width
  | .store k off v order ty width auth =>
    .store (elaborateOperand names k) (elaborateOperand names off) (elaborateOperand names v) order ty width
      (auth.map (elaborateOperand names))
  | .swap r k off v order ty width =>
    .swap (elaborateOperand names r) (elaborateOperand names k) (elaborateOperand names off)
      (elaborateOperand names v) order ty width
  | .fence order => .fence order
  | .send qid payload label channel released auth =>
    .send (elaborateOperand names qid) (elaborateOperand names payload) label channel released
      (auth.map (elaborateOperand names))
  | .ask qid => .ask (elaborateOperand names qid)
  | .take m qid => .take (elaborateOperand names m) (elaborateOperand names qid)
  | .grant k to auth =>
    .grant (elaborateOperand names k) (elaborateOperand names to) (auth.map (elaborateOperand names))
  | .pick k i => .pick (elaborateOperand names k) (elaborateOperand names i)
  | .quarantine k => .quarantine (elaborateOperand names k)
  | .revoke k => .revoke (elaborateOperand names k)
  | .erase k => .erase (elaborateOperand names k)
  | .persist k => .persist (elaborateOperand names k)
  | .protect k => .protect (elaborateOperand names k)
  | .spawn c d => .spawn (elaborateOperand names c) d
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
  | .share k to => .share (elaborateOperand names k) (elaborateOperand names to)
  | .hash r a b => .hash (elaborateOperand names r) (elaborateOperand names a) (elaborateOperand names b)
  | .mac r key data purpose =>
    .mac (elaborateOperand names r) (elaborateOperand names key) (elaborateOperand names data) purpose
  | .flushTiming => .flushTiming
  | .preempt r => .preempt (elaborateOperand names r)

/-- The executable mark of an allocation line: a trailing `x` word, the operands before it. -/
def execFlag (words : List (List Char)) : Bool × List (List Char) :=
  match words.getLast? with
  | some w => if w == "x".toList then (true, words.dropLast) else (false, words)
  | none => (false, words)

/-- Parse one program line to the form its head word names: operands are read as written (decimal
    words are numbers, other words are register names, `none` is an absent optional register), and
    a line whose head word names no form, or whose operands do not parse, has no parse. -/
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
    else if w == "alloc".toList || w == "new".toList || w == "insert".toList ||
        w == "region".toList || w == "table".toList || w == "arena".toList then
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
    else if w == "free".toList || w == "remove".toList || w == "drop".toList ||
        w == "delete".toList || w == "reset".toList then
      match rest with
      | [k] => some (.free (parseOperand k))
      | _ => none
    else if w == "load".toList then
      match rest with
      | [r, k, off, ord, ty, width] => do
        return .load (parseOperand r) (parseOperand k) (parseOperand off) (← orderOfWord ord)
          (← natWord ty) (← natWord width)
      | _ => none
    else if w == "store".toList then
      match rest with
      | [k, off, v, ord, ty, width] => do
        return .store (parseOperand k) (parseOperand off) (parseOperand v) (← orderOfWord ord)
          (← natWord ty) (← natWord width) none
      | [k, off, v, ord, ty, width, auth] => do
        return .store (parseOperand k) (parseOperand off) (parseOperand v) (← orderOfWord ord)
          (← natWord ty) (← natWord width) (parseOptOperand auth)
      | _ => none
    else if w == "swap".toList then
      match rest with
      | [r, k, off, v, ord, ty, width] => do
        return .swap (parseOperand r) (parseOperand k) (parseOperand off) (parseOperand v)
          (← orderOfWord ord) (← natWord ty) (← natWord width)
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
      | [k, to] => some (.grant (parseOperand k) (parseOperand to) none)
      | [k, to, auth] => some (.grant (parseOperand k) (parseOperand to) (parseOptOperand auth))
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
      | [c, d] => do return .spawn (parseOperand c) (← natWord d)
      | _ => none
    else if w == "join".toList then
      match rest with
      | [c] => some (.join (parseOperand c))
      | _ => none
    else if w == "stop".toList then
      match rest with
      | [] => some .stop
      | _ => none
    else if w == "switchDomain".toList || w == "enter".toList then
      match rest with
      | [d] => do return .switchDomain (← natWord d)
      | _ => none
    else if w == "clock".toList then
      match rest with
      | [r] => some (.clock (parseOperand r))
      | _ => none
    else if w == "crypto".toList || w == "encrypt".toList || w == "decrypt".toList ||
        w == "sign".toList || w == "verify".toList then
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
    else if w == "mark".toList || w == "advances".toList then
      match rest with
      | [p] => do return .mark (← natWord p)
      | _ => none
    else if w == "require".toList || w == "retires".toList then
      match rest with
      | [p] => do return .require (← natWord p)
      | _ => none
    else if w == "order".toList then
      match rest with
      | [p] => do return .mark (← natWord p)
      | _ => none
    else if w == "assert".toList || w == "requires".toList || w == "ensures".toList ||
        w == "maintains".toList || w == "invariant".toList || w == "check".toList then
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
      | [k, to] => some (.share (parseOperand k) (parseOperand to))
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
    else none

/-- Parse one program line: split it to words and dispatch on its head word. -/
def parseLine (line : List Char) : Option Stmt :=
  parseLineWords (splitChars (fun ch => !(ch.isAlphanum || ch == '_' || (127 < ch.toNat && ch.toNat ≠ 160))) line)

/-- The parse relation of the framework: a word list parses to a form when the dispatch reads it so.
    Each surface constructor that enters adds its rule here as the parse function gains its arm; the
    skeleton forms are already all present, so the relation is total on their word lists. -/
def ParseStmt (words : List (List Char)) (s : Stmt) : Prop :=
  parseLineWords words = some s

/-- A text is well formed at skeleton depth: it strips, its declarations are well formed, and every
    raw line past the header either is empty of words or parses to a form. -/
def WellFormedText (text : String) : Prop :=
  (stripText? 0 text.toList).isSome ∧ DeclsWellFormed text ∧
  ∀ pc line, (splitCharsAll (· == '\n') (stripText 0 text.toList))[pc]? = some line →
    pc < ((splitCharsAll (· == '\n') (stripText 0 text.toList)).takeWhile headerLine).length ∨
    (splitChars (fun ch => !(ch.isAlphanum || ch == '_' || (127 < ch.toNat && ch.toNat ≠ 160))) line) = [] ∨
    (parseLine line).isSome

end Gabbro.Core.Ref

/-- The decimal word of a number, most significant digit first. -/
def numWord : Nat → List Char
  | 0 => ['0']
  | n + 1 => numWord ((n + 1) / 10) ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _ (by decide))]
termination_by n => n
decreasing_by
  have h10 : 1 < 10 := by decide
  simp_wf
  exact Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.succ_pos _) h10) (Nat.le_succ _)

/-- The value of a digit word as the fold in `natWord` accumulates it. -/
def digitsValue : List Char → Nat
  | [] => 0
  | c :: rest => (c.toNat - '0'.toNat) * 10 ^ rest.length + digitsValue rest

theorem natWord_digitsValue {ws : List Char} (hws : ∀ c ∈ ws, c.isDigit) {init : Nat} :
    ws.foldl (fun o ch => o.bind fun m => if ch.isDigit then some (m * 10 + (ch.toNat - '0'.toNat)) else none)
        (some init) = some (init * 10 ^ ws.length + digitsValue ws) := by
  induction ws generalizing init with
  | nil => simp [digitsValue]
  | cons c rest ih =>
    have hc : c.isDigit := hws c (by simp)
    have hrest : ∀ x ∈ rest, x.isDigit := fun x hx => hws x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, hc, if_true, Option.bind_some, digitsValue, List.length_cons, pow_succ,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    exact congrArg (fun y => some (y + digitsValue rest)) (Nat.add_comm _ _).symm

theorem digitsValue_append_digit {ws : List Char} {d : Nat} (hd : d < 10) :
    digitsValue (ws ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][d]'hd]) =
      digitsValue ws * 10 + d := by
  induction ws with
  | nil =>
    interval_cases d <;> rfl
  | cons c rest ih =>
    simp only [List.cons_append, digitsValue, List.length_cons, List.length_append, List.length_singleton,
      pow_succ, ih, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem numWord_digitsValue (n : Nat) :
    digitsValue (numWord n) = n ∧ ∀ c ∈ numWord n, c.isDigit := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨rfl, by simp [numWord]⟩
    | succ n =>
      have hlt : (n + 1) / 10 < n + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
      have hdig : (n + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
      have h1 : numWord (n + 1) = numWord ((n + 1) / 10) ++
          [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'hdig] := rfl
      obtain ⟨ihv, ihd⟩ := ih _ hlt
      constructor
      · rw [h1, digitsValue_append_digit hdig, ihv, Nat.mul_comm ((n + 1) / 10) 10, Nat.add_comm]
        exact Nat.mod_add_div _ _
      · intro c hc
        rw [h1] at hc
        rcases List.mem_append.mp hc with hm | hm
        · exact ihd c hm
        · have h2 : c = ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'hdig := by
            simpa using hm
          rw [h2]
          have h3 : (n + 1) % 10 < 10 := hdig
          interval_cases h : (n + 1) % 10 <;> rfl

theorem natWord_numWord (n : Nat) : natWord (numWord n) = some n := by
  obtain ⟨hval, hdig⟩ := numWord_digitsValue n
  have hne : numWord n ≠ [] := by
    cases n with
    | zero => simp [numWord]
    | succ n =>
      have h1 : numWord (n + 1) = numWord ((n + 1) / 10) ++
          [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _ (by decide))] := rfl
      rw [h1]
      exact List.append_ne_nil_of_ne_nil_left (by
        cases h2 : numWord ((n + 1) / 10) with
        | nil =>
          have h3 : numWord ((n + 1) / 10) = [] := h2
          have h4 := (numWord_digitsValue ((n + 1) / 10)).1
          rw [h3] at h4
          simp [digitsValue] at h4
          omega
        | cons y ys => simp [h2])
  unfold natWord
  rw [if_neg hne]
  rw [show (numWord n).foldl (fun o ch => o.bind fun m =>
      if ch.isDigit then some (m * 10 + (ch.toNat - '0'.toNat)) else none) (some 0) =
      some (0 * 10 ^ (numWord n).length + digitsValue (numWord n)) from natWord_digitsValue hdig]
  simp [hval]

end Gabbro.Core.Ref

/-- The decimal word of a number, most significant digit first. -/
def numWord : Nat → List Char
  | 0 => ['0']
  | n + 1 => numWord ((n + 1) / 10) ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _ (by decide))]
termination_by n => n
decreasing_by
  have h10 : 1 < 10 := by decide
  simp_wf
  exact Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.succ_pos _) h10) (Nat.le_succ _)

/-- The value of a digit word as the fold in `natWord` accumulates it. -/
def digitsValue : List Char → Nat
  | [] => 0
  | c :: rest => (c.toNat - '0'.toNat) * 10 ^ rest.length + digitsValue rest

theorem natWord_digitsValue {ws : List Char} (hws : ∀ c ∈ ws, c.isDigit) {init : Nat} :
    ws.foldl (fun o ch => o.bind fun m => if ch.isDigit then some (m * 10 + (ch.toNat - '0'.toNat)) else none)
        (some init) = some (init * 10 ^ ws.length + digitsValue ws) := by
  induction ws generalizing init with
  | nil => simp [digitsValue]
  | cons c rest ih =>
    have hc : c.isDigit := hws c (by simp)
    have hrest : ∀ x ∈ rest, x.isDigit := fun x hx => hws x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, hc, if_true, Option.bind_some]
    rw [ih hrest]
    simp only [digitsValue, List.length_cons, pow_succ]
    rw [Nat.add_mul, ← Nat.mul_assoc]
    exact congrArg (fun y => some (y + digitsValue rest)) (Nat.add_comm _ _).symm

theorem digitsValue_append_digit {ws : List Char} {d : Nat} (hd : d < 10) :
    digitsValue (ws ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][d]'hd]) =
      digitsValue ws * 10 + d := by
  induction ws with
  | nil =>
    interval_cases d <;> rfl
  | cons c rest ih =>
    simp only [List.cons_append, digitsValue, List.length_cons, pow_succ]
    rw [ih, Nat.mul_add, Nat.add_mul]
    have h1 : (c.toNat - '0'.toNat) * (10 ^ rest.length * 10) =
        (c.toNat - '0'.toNat) * 10 ^ rest.length * 10 := by rw [pow_succ]; exact (Nat.mul_assoc _ _ _).symm
    omega

theorem natWord_numWord (n : Nat) : natWord (numWord n) = some n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have hlt : (n + 1) / 10 < n + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
      have hdig : ∀ c ∈ numWord (n + 1), c.isDigit := by
        intro c hc
        have h1 : numWord (n + 1) = numWord ((n + 1) / 10) ++
            [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _ (by decide))] := rfl
        rw [h1] at hc
        rcases List.mem_append.mp hc with hm | hm
        · exact (ih _ hlt) ▸ (by
            have h2 : natWord (numWord ((n + 1) / 10)) = some ((n + 1) / 10) := ih _ hlt
            sorry)
        · sorry
      sorry

end Gabbro.Core.Ref

/-- The decimal word of a number, most significant digit first. -/
def numWord : Nat → List Char
  | 0 => ['0']
  | n + 1 => numWord ((n + 1) / 10) ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'\(by omega)]
termination_by n => n
decreasing_by
  have h10 : 1 < 10 := by decide
  simp_wf
  exact Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.succ_pos n) h10) (Nat.le_succ _)

theorem natWord_numWord (n : Nat) : natWord (numWord n) = some n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have hlt : (n + 1) / 10 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      have h1 : numWord (n + 1) = numWord ((n + 1) / 10) ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(by omega)] := rfl
      rw [h1]
      unfold natWord
      sorry

end Gabbro.Core.Ref
