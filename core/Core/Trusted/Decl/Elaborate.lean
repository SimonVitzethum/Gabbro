module

public import Core.Trusted.Decl.TextWords
public import Core.Trusted.Instr

/-
  The trusted elaboration of a program text: the skeleton reading the goal states. This is a definition
  of the language model, not a compiler: nothing here executes, it fixes what the words of a text mean
  as instructions, in the model's own
  general terms (the machines A, B and S are free of any particular language). Each program line after
  the header decodes to the one instruction its head word names, at the address of the line
  (`EntryBound` already reads entry addresses as line numbers). Operands are the line's words: a
  decimal word is the number itself, any other word in a register position is the register the text
  names there, allocated its index by first appearance in the program text (`regNames`), `none` is an
  absent optional register, and a trailing `x` marks an executable allocation. What a word means in
  the full surface syntax — named registers bound and scoped, expressions, the forms of `SYNTAX.md` —
  elaborates to this skeleton by the text step that comes with the language (M1 in `PERFECT-MODEL`
  §8: tokens, the parse framework and the inventory); the trusted base states here only that the
  model's elaboration is this decoding of the whole text, so no model decodes witnesses apart from
  it. A line whose head word names no instruction, or whose operands do not parse, decodes to no
  instruction at its address; a text carrying an effect line or an entry line that does not decode is
  refused by the checker, since `SiteReached` and `EntryBound` could not be met for it. An allocation's size operand is a decimal register index and also the
  layout extent (`rawLayout`); a skeleton program loads that extent into the register first, and the
  checker refuses those that do not, as with the rowsHold combinations. Declared entries count lines
  of the whole text from `0` (`entriesOfText`), and `elaborateText` addresses instructions by that
  same raw line, header lines included (they decode to no instruction).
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

/-- A register word: a decimal index, or the index of the name in first-appearance order. -/
def regWord (names : List (List Char)) (w : List Char) : Option Reg :=
  match natWord w with
  | some n => some n
  | none => some (names.findIdx (· == w))

/-- An optional register word: `none` for none, a register word for some. -/
def optRegWord (names : List (List Char)) (w : List Char) : Option (Option Reg) :=
  if w == "none".toList then some none else (regWord names w).map some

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

/-- The executable mark of an allocation line: a trailing `x` word, the operands before it. -/
def execFlag (words : List (List Char)) : Bool × List (List Char) :=
  match words.getLast? with
  | some w => if w == "x".toList then (true, words.dropLast) else (false, words)
  | none => (false, words)

/-- Decode one program line (after stripping) to the instruction its head word names. Scoped words
    (`region`, `table`, `arena`, `lock`, `order`) decode to their first effect's instruction; the
    closing instruction of a scope is its own line (`free`/`remove`, `unlock`, `require`). -/
def decodeLine (names : List (List Char)) (line : List Char) : Option Instr :=
  let words := splitChars (fun ch => !(ch.isAlphanum || ch == '_' || (127 < ch.toNat && ch.toNat ≠ 160))) line
  match words with
  | [] => none
  | w :: rest =>
    if w == "const".toList then
      match rest with
      | [r, n] => do return .const (← regWord names r) (← natWord n)
      | _ => none
    else if w == "arith".toList then
      match rest with
      | [op, r, a, b] => do return .arith (← arithOfWord op) (← regWord names r) (← regWord names a) (← regWord names b)
      | _ => none
    else if w == "jump".toList then
      match rest with
      | [t] => do return .jump (← natWord t)
      | _ => none
    else if w == "branch".toList then
      match rest with
      | [r, t] => do return .branch (← regWord names r) (← natWord t)
      | _ => none
    else if w == "alloc".toList || w == "new".toList || w == "insert".toList ||
        w == "region".toList || w == "table".toList || w == "arena".toList then
      let (exec, ops) := execFlag rest
      match ops with
      | [k, size, label, kind, purpose] => do
        let size ← natWord size
        return .alloc (← regWord names k) size (← natWord label) (← natWord kind) (← natWord purpose)
          (rawLayout size) exec
      | _ => none
    else if w == "allocS".toList then
      let (exec, ops) := execFlag rest
      match ops with
      | [k, st, size, label, kind, purpose] => do
        let size ← natWord size
        return .allocS (← regWord names k) (← regWord names st) size (← natWord label) (← natWord kind)
          (← natWord purpose) (rawLayout size) exec
      | _ => none
    else if w == "free".toList || w == "remove".toList || w == "drop".toList ||
        w == "delete".toList || w == "reset".toList then
      match rest with
      | [k] => do return .free (← regWord names k)
      | _ => none
    else if w == "load".toList then
      match rest with
      | [r, k, off, ord, ty, width] => do
        return .load (← regWord names r) (← regWord names k) (← regWord names off) (← orderOfWord ord)
          (← natWord ty) (← natWord width)
      | _ => none
    else if w == "store".toList then
      match rest with
      | [k, off, v, ord, ty, width] => do
        return .store (← regWord names k) (← regWord names off) (← regWord names v) (← orderOfWord ord)
          (← natWord ty) (← natWord width) none
      | [k, off, v, ord, ty, width, auth] => do
        return .store (← regWord names k) (← regWord names off) (← regWord names v) (← orderOfWord ord)
          (← natWord ty) (← natWord width) (← optRegWord names auth)
      | _ => none
    else if w == "swap".toList then
      match rest with
      | [r, k, off, v, ord, ty, width] => do
        return .swap (← regWord names r) (← regWord names k) (← regWord names off) (← regWord names v) (← orderOfWord ord)
          (← natWord ty) (← natWord width)
      | _ => none
    else if w == "fence".toList then
      match rest with
      | [ord] => do return .fence (← orderOfWord ord)
      | _ => none
    else if w == "send".toList then
      match rest with
      | [qid, payload, label, channel, released] => do
        return .send (← regWord names qid) (← regWord names payload) (← natWord label) (← natWord channel)
          ((← natWord released) != 0) none
      | [qid, payload, label, channel, released, auth] => do
        return .send (← regWord names qid) (← regWord names payload) (← natWord label) (← natWord channel)
          ((← natWord released) != 0) (← optRegWord names auth)
      | _ => none
    else if w == "ask".toList then
      match rest with
      | [qid] => do return .ask (← regWord names qid)
      | _ => none
    else if w == "take".toList then
      match rest with
      | [m, qid] => do return .take (← regWord names m) (← regWord names qid)
      | _ => none
    else if w == "grant".toList then
      match rest with
      | [k, to] => do return .grant (← regWord names k) (← regWord names to) none
      | [k, to, auth] => do return .grant (← regWord names k) (← regWord names to) (← optRegWord names auth)
      | _ => none
    else if w == "pick".toList then
      match rest with
      | [k, i] => do return .pick (← regWord names k) (← regWord names i)
      | _ => none
    else if w == "quarantine".toList then
      match rest with
      | [k] => do return .quarantine (← regWord names k)
      | _ => none
    else if w == "revoke".toList then
      match rest with
      | [k] => do return .revoke (← regWord names k)
      | _ => none
    else if w == "erase".toList then
      match rest with
      | [k] => do return .erase (← regWord names k)
      | _ => none
    else if w == "persist".toList then
      match rest with
      | [k] => do return .persist (← regWord names k)
      | _ => none
    else if w == "protect".toList then
      match rest with
      | [k] => do return .protect (← regWord names k)
      | _ => none
    else if w == "spawn".toList then
      match rest with
      | [c, d] => do return .spawn (← regWord names c) (← natWord d)
      | _ => none
    else if w == "join".toList then
      match rest with
      | [c] => do return .join (← regWord names c)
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
      | [r] => do return .clock (← regWord names r)
      | _ => none
    else if w == "crypto".toList || w == "encrypt".toList || w == "decrypt".toList ||
        w == "sign".toList || w == "verify".toList then
      match rest with
      | [key, nonce, purpose, algo] => do
        return .crypto (← regWord names key) (← optRegWord names nonce) (← natWord purpose) (← optRegWord names algo)
      | _ => none
    else if w == "wrap".toList then
      match rest with
      | [key, dest] => do return .wrap (← regWord names key) (← regWord names dest)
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
      | [r, a, b] => do return .ctEq (← regWord names r) (← regWord names a) (← regWord names b)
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
      | [r] => do return .assert (← regWord names r)
      | _ => none
    else if w == "msgPayload".toList then
      match rest with
      | [r, m] => do return .msgPayload (← regWord names r) (← regWord names m)
      | _ => none
    else if w == "msgPresent".toList then
      match rest with
      | [r, m] => do return .msgPresent (← regWord names r) (← regWord names m)
      | _ => none
    else if w == "share".toList then
      match rest with
      | [k, to] => do return .share (← regWord names k) (← regWord names to)
      | _ => none
    else if w == "hash".toList then
      match rest with
      | [r, a, b] => do return .hash (← regWord names r) (← regWord names a) (← regWord names b)
      | _ => none
    else if w == "mac".toList then
      match rest with
      | [r, key, data, purpose] => do
        return .mac (← regWord names r) (← regWord names key) (← regWord names data) (← natWord purpose)
      | _ => none
    else if w == "flushTiming".toList then
      match rest with
      | [] => some .flushTiming
      | _ => none
    else if w == "preempt".toList then
      match rest with
      | [r] => do return .preempt (← regWord names r)
      | _ => none
    else none

/-- The trusted elaboration of a program text: each program line after the header decodes at the
    address of its line, and a context starts at its declared entry line, or at `0` where none is
    declared. -/
def elaborateText (text : String) : Code where
  instr := fun pc =>
    (splitCharsAll (· == '\n') (stripText 0 text.toList))[pc]?.bind (decodeLine (regNames text))
  entry := fun c => ((entriesOfText text).find? (fun e => e.1 == c)).map Prod.snd |>.getD 0

end Gabbro.Core.Ref
