module

public import Core.Trusted.Decl.Ast
import Mathlib.Tactic.IntervalCases

/-
  Printing at skeleton depth: the decimal word of a numeral and its round trip through `natWord`,
  the canonical word list of each form (`printStmt`), and the printable forms the round trip in
  `Decl/RoundTrip` preserves.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The decimal word of a number, most significant digit first. -/
def numWord : Nat → List Char
  | 0 => ['0']
  | n + 1 => numWord ((n + 1) / 10) ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _ (by decide))]
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos _) (by decide)

/-- The value of a digit word as the fold in `natWord` accumulates it. -/
def digitsValue : List Char → Nat
  | [] => 0
  | c :: rest => (c.toNat - '0'.toNat) * 10 ^ rest.length + digitsValue rest

theorem natWord_of_ne_nil {w : List Char} (hw : w ≠ []) :
    natWord w = w.foldl (fun o ch => o.bind fun m =>
      if ch.isDigit then some (m * 10 + (ch.toNat - '0'.toNat)) else none) (some 0) := by
  unfold natWord
  rw [ite_eq_right (by rw [List.isEmpty_iff]; exact hw)]

theorem natWord_digitsValue {ws : List Char} (hws : ∀ c ∈ ws, c.isDigit) {init : Nat} :
    ws.foldl (fun o ch => o.bind fun m => if ch.isDigit then some (m * 10 + (ch.toNat - '0'.toNat)) else none)
        (some init) = some (init * 10 ^ ws.length + digitsValue ws) := by
  induction ws generalizing init with
  | nil => simp only [List.foldl_nil, List.length_nil, digitsValue, pow_zero, Nat.mul_one, Nat.add_zero]
  | cons c rest ih =>
    have hc : c.isDigit := hws c List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.isDigit := fun x hx => hws x (List.mem_cons_of_mem _ hx)
    have hpow : ∀ k : Nat, 10 ^ (k + 1) = 10 ^ k * 10 := fun k => rfl
    simp only [List.foldl_cons, hc, ite_true, Option.bind_some, digitsValue, List.length_cons, hpow,
      ih hrest, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc]

theorem digitsValue_append_digit {ws : List Char} {d : Nat} (hd : d < 10) :
    digitsValue (ws ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][d]'hd]) =
      digitsValue ws * 10 + d := by
  induction ws with
  | nil =>
    interval_cases d <;> rfl
  | cons c rest ih =>
    have hpow : ∀ k : Nat, 10 ^ (k + 1) = 10 ^ k * 10 := fun k => rfl
    simp only [List.cons_append, digitsValue, List.length_cons, List.length_append, List.length_nil,
      Nat.zero_add, hpow, ih, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem numWord_digitsValue (n : Nat) :
    digitsValue (numWord n) = n ∧ ∀ c ∈ numWord n, c.isDigit := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have h0 : numWord 0 = ['0'] := by simp only [numWord]
      rw [h0]
      constructor
      · rfl
      · intro c hc
        simp only [List.mem_singleton] at hc
        rw [hc]
        rfl
    | succ n =>
      have hlt : (n + 1) / 10 < n + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
      have hdig : (n + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
      have h1 : numWord (n + 1) = numWord ((n + 1) / 10) ++
          [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'hdig] := by simp only [numWord]
      obtain ⟨ihv, ihd⟩ := ih _ hlt
      constructor
      · calc digitsValue (numWord (n + 1))
            = digitsValue (numWord ((n + 1) / 10)) * 10 + (n + 1) % 10 := by
              rw [h1]; exact digitsValue_append_digit hdig
          _ = n + 1 := by
              rw [ihv, Nat.mul_comm ((n + 1) / 10) 10, Nat.add_comm]
              exact Nat.mod_add_div _ _
      · intro c hc
        rw [h1] at hc
        rcases List.mem_append.mp hc with hm | hm
        · exact ihd c hm
        · have h2 : c = ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'hdig := by
            simpa using hm
          rw [h2]
          interval_cases h : (n + 1) % 10 <;> rfl

theorem numWord_ne_nil (n : Nat) : numWord n ≠ [] := by
  cases n with
  | zero =>
    have h0 : numWord 0 = ['0'] := by simp only [numWord]
    rw [h0]
    exact List.cons_ne_nil _ _
  | succ n =>
    intro hcon
    have h1 : numWord (n + 1) = numWord ((n + 1) / 10) ++
        [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _ (by decide))] := by
      simp only [numWord]
    have hlen := congrArg List.length hcon
    rw [h1] at hlen
    simp only [List.length_append, List.length_singleton, List.length_nil] at hlen
    exact absurd hlen (Nat.succ_ne_zero _)

theorem natWord_numWord (n : Nat) : natWord (numWord n) = some n := by
  obtain ⟨hval, hdig⟩ := numWord_digitsValue n
  rw [natWord_of_ne_nil (numWord_ne_nil n), natWord_digitsValue hdig, hval, Nat.zero_mul,
    Nat.zero_add]



/-- The word of a memory order, as `orderOfWord` reads it. -/
def wordOfOrder : Order → List Char
  | .na => "na".toList
  | .rlx => "rlx".toList
  | .acq => "acq".toList
  | .rel => "rel".toList
  | .acqRel => "acqRel".toList
  | .sc => "sc".toList

theorem orderOfWord_wordOfOrder (o : Order) : orderOfWord (wordOfOrder o) = some o := by
  cases o <;> rfl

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

theorem arithOfWord_wordOfArith (o : ArithOp) : arithOfWord (wordOfArith o) = some o := by
  cases o <;> rfl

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

/-- The word of a released flag: `1` when released, `0` otherwise, as the parse reads it back
    through `(· != 0)`. -/
def boolWord (b : Bool) : List Char :=
  numWord (if b then 1 else 0)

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
  | .load r k off order ty width =>
    ["load".toList, printOperand r, printOperand k, printOperand off, wordOfOrder order, numWord ty,
      numWord width]
  | .store k off v order ty width auth =>
    "store".toList :: printOperand k :: printOperand off :: printOperand v :: wordOfOrder order ::
      numWord ty :: numWord width :: optSuffix auth
  | .swap r k off v order ty width =>
    ["swap".toList, printOperand r, printOperand k, printOperand off, printOperand v, wordOfOrder order,
      numWord ty, numWord width]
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
  | .spawn c d => ["spawn".toList, printOperand c, numWord d]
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

/-- A form printing and re-parsing preserve: every operand of it is printable. -/
def StmtPrintable : Stmt → Prop
  | .const r _ => OperandOk r
  | .arith _ r a b => OperandOk r ∧ OperandOk a ∧ OperandOk b
  | .jump _ => True
  | .branch r _ => OperandOk r
  | .alloc k size _ _ _ _ => OperandOk k ∧ OperandOk size
  | .allocS k st size _ _ _ _ => OperandOk k ∧ OperandOk st ∧ OperandOk size
  | .free k => OperandOk k
  | .load r k off _ _ _ => OperandOk r ∧ OperandOk k ∧ OperandOk off
  | .store k off v _ _ _ auth => OperandOk k ∧ OperandOk off ∧ OperandOk v ∧ OptPrintable auth
  | .swap r k off v _ _ _ => OperandOk r ∧ OperandOk k ∧ OperandOk off ∧ OperandOk v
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
  | .spawn c _ => OperandOk c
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

theorem parseOperand_printOperand {op : Operand} (h : OperandOk op) :
    parseOperand (printOperand op) = op := by
  cases op with
  | num n =>
    simp only [printOperand, parseOperand, natWord_numWord]
  | name w =>
    have hw : natWord w = none := h
    simp only [printOperand, parseOperand, hw]

theorem parseOptOperand_printOptOperand {o : Option Operand} (h : OptPrintable o) :
    parseOptOperand (printOptOperand o) = o := by
  cases o with
  | none => rfl
  | some op =>
    obtain ⟨hok, hne⟩ := h
    simp only [printOptOperand, parseOptOperand, beq_iff_eq, hne, ite_false,
      parseOperand_printOperand hok]

theorem numWord_ne_of_mem_nondigit {n : Nat} {w : List Char} {c : Char}
    (hc : c ∈ w) (hd : ¬ c.isDigit) : numWord n ≠ w := by
  intro h
  rw [← h] at hc
  exact hd ((numWord_digitsValue n).2 c hc)



/-- The letter `n` is not a digit. -/
theorem char_n_not_digit : ¬ 'n'.isDigit := by
  have hfalse : 'n'.isDigit = false := rfl
  simp only [hfalse, Bool.false_eq_true, not_false_eq_true]

/-- A numeral's decimal word is never the word `none`. -/
theorem numWord_ne_none_word (n : Nat) : numWord n ≠ "none".toList :=
  numWord_ne_of_mem_nondigit (c := 'n') List.mem_cons_self char_n_not_digit

/-- A numeral as an optional operand is printable. -/
theorem optPrintable_num (n : Nat) : OptPrintable (some (.num n)) :=
  ⟨trivial, numWord_ne_none_word n⟩

/-- Every constructor has a printable instance (numeral operands throughout): the joint
    satisfiability of `StmtPrintable` per form. -/
theorem stmtPrintable_const : StmtPrintable (.const (.num 0) 0) := trivial
theorem stmtPrintable_arith : StmtPrintable (.arith .add (.num 0) (.num 0) (.num 0)) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_jump : StmtPrintable (.jump 0) := trivial
theorem stmtPrintable_branch : StmtPrintable (.branch (.num 0) 0) := trivial
theorem stmtPrintable_alloc : StmtPrintable (.alloc (.num 0) (.num 0) 0 0 0 false) := ⟨trivial, trivial⟩
theorem stmtPrintable_allocS : StmtPrintable (.allocS (.num 0) (.num 0) (.num 0) 0 0 0 false) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_free : StmtPrintable (.free (.num 0)) := trivial
theorem stmtPrintable_load : StmtPrintable (.load (.num 0) (.num 0) (.num 0) .na 0 0) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_store : StmtPrintable (.store (.num 0) (.num 0) (.num 0) .na 0 0 (some (.num 0))) := ⟨trivial, trivial, trivial, optPrintable_num 0⟩
theorem stmtPrintable_swap : StmtPrintable (.swap (.num 0) (.num 0) (.num 0) (.num 0) .na 0 0) := ⟨trivial, trivial, trivial, trivial⟩
theorem stmtPrintable_fence : StmtPrintable (.fence .na) := trivial
theorem stmtPrintable_send : StmtPrintable (.send (.num 0) (.num 0) 0 0 false (some (.num 0))) := ⟨trivial, trivial, optPrintable_num 0⟩
theorem stmtPrintable_ask : StmtPrintable (.ask (.num 0)) := trivial
theorem stmtPrintable_take : StmtPrintable (.take (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_grant : StmtPrintable (.grant (.num 0) (.num 0) (some (.num 0))) := ⟨trivial, trivial, optPrintable_num 0⟩
theorem stmtPrintable_pick : StmtPrintable (.pick (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_quarantine : StmtPrintable (.quarantine (.num 0)) := trivial
theorem stmtPrintable_revoke : StmtPrintable (.revoke (.num 0)) := trivial
theorem stmtPrintable_erase : StmtPrintable (.erase (.num 0)) := trivial
theorem stmtPrintable_persist : StmtPrintable (.persist (.num 0)) := trivial
theorem stmtPrintable_protect : StmtPrintable (.protect (.num 0)) := trivial
theorem stmtPrintable_spawn : StmtPrintable (.spawn (.num 0) 0) := trivial
theorem stmtPrintable_join : StmtPrintable (.join (.num 0)) := trivial
theorem stmtPrintable_stop : StmtPrintable (.stop) := trivial
theorem stmtPrintable_switchDomain : StmtPrintable (.switchDomain 0) := trivial
theorem stmtPrintable_clock : StmtPrintable (.clock (.num 0)) := trivial
theorem stmtPrintable_crypto : StmtPrintable (.crypto (.num 0) (some (.num 0)) 0 (some (.num 0))) := ⟨trivial, optPrintable_num 0, optPrintable_num 0⟩
theorem stmtPrintable_wrap : StmtPrintable (.wrap (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_lock : StmtPrintable (.lock 0 0) := trivial
theorem stmtPrintable_unlock : StmtPrintable (.unlock 0) := trivial
theorem stmtPrintable_ctEq : StmtPrintable (.ctEq (.num 0) (.num 0) (.num 0)) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_mark : StmtPrintable (.mark 0) := trivial
theorem stmtPrintable_require : StmtPrintable (.require 0) := trivial
theorem stmtPrintable_assert : StmtPrintable (.assert (.num 0)) := trivial
theorem stmtPrintable_msgPayload : StmtPrintable (.msgPayload (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_msgPresent : StmtPrintable (.msgPresent (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_share : StmtPrintable (.share (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_hash : StmtPrintable (.hash (.num 0) (.num 0) (.num 0)) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_mac : StmtPrintable (.mac (.num 0) (.num 0) (.num 0) 0) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_flushTiming : StmtPrintable (.flushTiming) := trivial
theorem stmtPrintable_preempt : StmtPrintable (.preempt (.num 0)) := trivial

end Gabbro.Core.Ref
