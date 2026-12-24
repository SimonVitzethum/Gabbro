module

public import Core.Trusted.Decl.Ast

/-
  Printing at skeleton depth: the decimal word of a numeral and its round trip through `natWord`,
  the canonical word list of each form (`printStmt`), and the printable forms the round trip in
  `Decl/RoundTrip` preserves.
  Staged: this module enters the trusted base with the round trip leg, when a goal leg reads it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The decimal word of a number, most significant digit first. -/
def numWord : Nat → List Char
  | 0 => ['0']
  | n + 1 => numWord ((n + 1) / 10) ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _
    (Nat.succ_pos 9))]
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos _) (Nat.succ_le_succ (Nat.succ_pos 8))

/-- The value of a digit word as the fold in `natWord` accumulates it. -/
def digitsValue : List Char → Nat
  | [] => 0
  | c :: rest => (c.toNat - '0'.toNat) * 10 ^ rest.length + digitsValue rest

/-- The word of a memory order, as `orderOfWord` reads it. -/
def wordOfOrder : Order → List Char
  | .na => "na".toList
  | .rlx => "rlx".toList
  | .acq => "acq".toList
  | .rel => "rel".toList
  | .acqRel => "acqRel".toList
  | .sc => "sc".toList
  | .beforeDevice => "beforeDevice".toList
  | .afterDevice => "afterDevice".toList

/-- The word of an arithmetic operation, as `arithOfWord` reads it. -/
def wordOfArith : ArithOp → List Char
  | .add => "add".toList
  | .sub => "sub".toList
  | .mul => "mul".toList
  | .div => "div".toList
  | .mod => "mod".toList
  | .eq => "eq".toList
  | .lt => "lt".toList
  | .land => "land".toList
  | .lor => "lor".toList

/-- The word of an operand: a numeral is its decimal word, a name is itself. -/
def printOperand : Operand → List Char
  | .num n => numWord n
  | .name w => w

/-- The word of an optional operand: absent is the word `none`, present is the operand's word. -/
def printOptOperand : Option Operand → List Char
  | none => "none".toList
  | some op => printOperand op

/-- The trailing words of an optional operand in a form whose short shape omits it: nothing when
    absent, the operand's word when present. -/
def optSuffix : Option Operand → List (List Char)
  | none => []
  | some op => [printOperand op]

/-- The trailing executable mark of an allocation form. -/
def execSuffix : Bool → List (List Char)
  | true => ["x".toList]
  | false => []

/-- The trailing words of an access of a part of a word: the first byte and the number of bytes. -/
def partSuffix : Option (Operand × Nat) → List (List Char)
  | none => []
  | some p => [printOperand p.1, numWord p.2]

/-- The trailing words of a store: an absent authority is written only before a part. -/
def storeSuffix (auth : Option Operand) : Option (Operand × Nat) → List (List Char)
  | none => optSuffix auth
  | some p => [printOptOperand auth, printOperand p.1, numWord p.2]

/-- The trailing word of a page allocation of device memory. -/
def deviceSuffix : Bool → List (List Char)
  | true => ["device".toList]
  | false => []

/-- The word of a released flag: `1` when released, `0` otherwise, as the parse reads it back
    through `(· != 0)`. -/
def boolWord (b : Bool) : List Char :=
  numWord (if b then 1 else 0)

/-- The head words of a read-modify-write, as `parseRmw` reads them: an exchange names the register of the expected
    number first. -/
def rmwWords : RmwOp Operand → List (List Char)
  | .swap => ["swap".toList] | .add => ["fetchadd".toList] | .land => ["fetchand".toList]
  | .lor => ["fetchor".toList] | .lxor => ["fetchxor".toList] | .min => ["fetchmin".toList]
  | .max => ["fetchmax".toList] | .smin => ["fetchmins".toList] | .smax => ["fetchmaxs".toList]
  | .cas e weak => [if weak then "casweak".toList else "cas".toList, printOperand e]

/-- The canonical word list of a form: its head word and its operands as written, in the order the
    parse dispatch reads them. The allocation forms carry their executable mark as a trailing word,
    which the dispatch lifts out with `execFlag` before reading the operands. -/
def printStmt : Stmt → List (List Char)
  | .const r n => ["const".toList, printOperand r, numWord n]
  | .arith o r a b => ["arith".toList, wordOfArith o, printOperand r, printOperand a, printOperand b]
  | .jump t => ["jump".toList, numWord t]
  | .branch r t => ["branch".toList, printOperand r, numWord t]
  | .alloc k size label kind purpose exec =>
    "alloc".toList :: printOperand k :: printOperand size :: numWord label :: numWord kind ::
      numWord purpose :: execSuffix exec
  | .allocS k st size label kind purpose exec =>
    "allocS".toList :: printOperand k :: printOperand st :: printOperand size :: numWord label ::
      numWord kind :: numWord purpose :: execSuffix exec
  | .free k => ["free".toList, printOperand k]
  | .load r k off order ty width part =>
    "load".toList :: printOperand r :: printOperand k :: printOperand off :: wordOfOrder order :: numWord ty ::
      numWord width :: partSuffix part
  | .store k off v order ty width auth part =>
    "store".toList :: printOperand k :: printOperand off :: printOperand v :: wordOfOrder order ::
      numWord ty :: numWord width :: storeSuffix auth part
  | .rmw op r k off v order ty width part =>
    rmwWords op ++ printOperand r :: printOperand k :: printOperand off :: printOperand v :: wordOfOrder order ::
      numWord ty :: numWord width :: partSuffix part
  | .fence order => ["fence".toList, wordOfOrder order]
  | .send qid payload label channel released auth =>
    "send".toList :: printOperand qid :: printOperand payload :: numWord label :: numWord channel ::
      boolWord released :: optSuffix auth
  | .ask qid => ["ask".toList, printOperand qid]
  | .take m qid => ["take".toList, printOperand m, printOperand qid]
  | .grant k dst auth => "grant".toList :: printOperand k :: printOperand dst :: optSuffix auth
  | .pick k i => ["pick".toList, printOperand k, printOperand i]
  | .quarantine k => ["quarantine".toList, printOperand k]
  | .revoke k => ["revoke".toList, printOperand k]
  | .erase k => ["erase".toList, printOperand k]
  | .persist k => ["persist".toList, printOperand k]
  | .protect k => ["protect".toList, printOperand k]
  | .spawn st c d => ["spawn".toList, printOperand st, printOperand c, numWord d]
  | .join c => ["join".toList, printOperand c]
  | .stop => ["stop".toList]
  | .switchDomain d => ["switchDomain".toList, numWord d]
  | .clock r => ["clock".toList, printOperand r]
  | .crypto key nonce purpose algo =>
    ["crypto".toList, printOperand key, printOptOperand nonce, numWord purpose, printOptOperand algo]
  | .wrap key dest => ["wrap".toList, printOperand key, printOperand dest]
  | .lock l rank => ["lock".toList, numWord l, numWord rank]
  | .unlock l => ["unlock".toList, numWord l]
  | .ctEq r a b => ["ctEq".toList, printOperand r, printOperand a, printOperand b]
  | .mark p => ["mark".toList, numWord p]
  | .require p => ["require".toList, numWord p]
  | .assert r => ["assert".toList, printOperand r]
  | .msgPayload r m => ["msgPayload".toList, printOperand r, printOperand m]
  | .msgPresent r m => ["msgPresent".toList, printOperand r, printOperand m]
  | .share k dst => ["share".toList, printOperand k, printOperand dst]
  | .hash r a b => ["hash".toList, printOperand r, printOperand a, printOperand b]
  | .mac r key data purpose =>
    ["mac".toList, printOperand r, printOperand key, printOperand data, numWord purpose]
  | .flushTiming => ["flushTiming".toList]
  | .preempt r => ["preempt".toList, printOperand r]
  | .allocP k st pages label purpose device =>
    "allocP".toList :: printOperand k :: printOperand st :: printOperand pages :: numWord label :: numWord purpose ::
      deviceSuffix device

/-- An operand printing and re-parsing preserve: a numeral always; a name exactly when it is not
    itself a decimal word (a decimal name would re-parse as the numeral). -/
def OperandOk : Operand → Prop
  | .num _ => True
  | .name w => natWord w = none

/-- An optional operand printing and re-parsing preserve: present, it must in addition not print to
    the word `none`, which re-parses as absent. -/
def OptPrintable : Option Operand → Prop
  | none => True
  | some op => OperandOk op ∧ printOperand op ≠ "none".toList

/-- A part printing and re-parsing preserve. -/
def PartPrintable : Option (Operand × Nat) → Prop
  | none => True
  | some p => OperandOk p.1

/-- A form printing and re-parsing preserve: every operand of it is printable. -/
def StmtPrintable : Stmt → Prop
  | .const r _ => OperandOk r
  | .arith _ r a b => OperandOk r ∧ OperandOk a ∧ OperandOk b
  | .jump _ => True
  | .branch r _ => OperandOk r
  | .alloc k size _ _ _ _ => OperandOk k ∧ OperandOk size
  | .allocS k st size _ _ _ _ => OperandOk k ∧ OperandOk st ∧ OperandOk size
  | .free k => OperandOk k
  | .load r k off _ _ _ part => OperandOk r ∧ OperandOk k ∧ OperandOk off ∧ PartPrintable part
  | .store k off v _ _ _ auth part =>
    OperandOk k ∧ OperandOk off ∧ OperandOk v ∧ OptPrintable auth ∧ PartPrintable part
  | .rmw op r k off v _ _ _ part =>
    (∀ e ∈ op.regs, OperandOk e) ∧ OperandOk r ∧ OperandOk k ∧ OperandOk off ∧ OperandOk v ∧ PartPrintable part
  | .fence _ => True
  | .send qid payload _ _ _ auth => OperandOk qid ∧ OperandOk payload ∧ OptPrintable auth
  | .ask qid => OperandOk qid
  | .take m qid => OperandOk m ∧ OperandOk qid
  | .grant k dst auth => OperandOk k ∧ OperandOk dst ∧ OptPrintable auth
  | .pick k i => OperandOk k ∧ OperandOk i
  | .quarantine k => OperandOk k
  | .revoke k => OperandOk k
  | .erase k => OperandOk k
  | .persist k => OperandOk k
  | .protect k => OperandOk k
  | .spawn st c _ => OperandOk st ∧ OperandOk c
  | .join c => OperandOk c
  | .stop => True
  | .switchDomain _ => True
  | .clock r => OperandOk r
  | .crypto key nonce _ algo => OperandOk key ∧ OptPrintable nonce ∧ OptPrintable algo
  | .wrap key dest => OperandOk key ∧ OperandOk dest
  | .lock _ _ => True
  | .unlock _ => True
  | .ctEq r a b => OperandOk r ∧ OperandOk a ∧ OperandOk b
  | .mark _ => True
  | .require _ => True
  | .assert r => OperandOk r
  | .msgPayload r m => OperandOk r ∧ OperandOk m
  | .msgPresent r m => OperandOk r ∧ OperandOk m
  | .share k dst => OperandOk k ∧ OperandOk dst
  | .hash r a b => OperandOk r ∧ OperandOk a ∧ OperandOk b
  | .mac r key data _ => OperandOk r ∧ OperandOk key ∧ OperandOk data
  | .flushTiming => True
  | .preempt r => OperandOk r
  | .allocP k st pages _ _ _ => OperandOk k ∧ OperandOk st ∧ OperandOk pages

end Gabbro.Core.Ref
