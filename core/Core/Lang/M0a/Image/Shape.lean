module

public import Core.Lang.M0a.Instr
public import Core.Lang.M0a.Lower
public import Core.Trusted.Platform.S.Rules

/-
  The instructions of machine S for each form of the core text, with their marks.

  Registers. `rbx`, `r12` to `r15` hold the registers 0 to 4 of the text, every other register of the text has a word
  of private memory, whose base `rbp` holds. `r8`, `r9`, `r10` are zero from the first instructions on: they are the
  arguments no call uses, and the zero a test compares with. `rax`, `rcx`, `rdx`, `rsi`, `rdi` are free between two
  forms, but for the flag `take` leaves in `rdx` for the `msgPresent` after it. `rcx` and `r11` are never read after a
  call before they are written.

  Private memory is one region at `2 ^ 32`: the words of the registers of the text, then one word for each level at
  which an expression has to wait for its right side. The loader maps it at every start, zeroed; the code marks where it
  begins and ends, and its words count in the memory limit, to which the header adds them.

  Calls. A cell is its own mapping (call 2) and goes back whole (call 10). The host may refuse a mapping with any
  answer, so the code takes an answer exactly where the contract says that it maps. A message goes out with call 1; a
  look for an answer is call 9 and never waits. No call, fence or test stands here that the contract or the text does
  not ask for.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core

/-- Instructions of machine S with their marks. -/
abbrev SCode := List (S.SInstr × Option S.SOp)

/-- Instructions without marks. -/
def plain (is : List S.SInstr) : SCode := is.map (·, none)

/-- Where a register of the text is kept. -/
inductive Seat where
  | reg (g : S.GReg)
  | slot (i : Nat)
  deriving DecidableEq

/-- The registers of the text that have a register of the machine. -/
def cellRegs : Nat := 5

/-- The place of register `r` of the text. -/
def cellOf : Nat → Seat
  | 0 => .reg .rbx
  | 1 => .reg .r12
  | 2 => .reg .r13
  | 3 => .reg .r14
  | 4 => .reg .r15
  | n + 5 => .slot n

/-- The base of private memory. -/
def ownBase : Nat := 2 ^ 32

/-- Word `i` of private memory. -/
def slotMem (i : Nat) : S.Mem := ⟨.rbp, 8 * i⟩

/-- Register `r` of the text into `d`. -/
def getI (d : S.GReg) (r : Nat) : S.SInstr :=
  match cellOf r with
  | .reg g => .movRR d g
  | .slot i => .load d (slotMem i)

/-- `s` into register `r` of the text. -/
def putI (r : Nat) (s : S.GReg) : S.SInstr :=
  match cellOf r with
  | .reg g => .movRR g s
  | .slot i => .store (slotMem i) s

/-- `rax o rcx` into `rax`; `z` says that `rcx` may be zero. The text divides by zero without a trap, with the quotient
    zero and the remainder the left side, where the processor would trap: there the divisor is made one, and the bit in
    `rsi` that says so puts the result right, without a jump. -/
def opI : ArithOp → Bool → List S.SInstr
  | .add, _ => [.alu .add .rax .rcx]
  | .sub, _ => [.alu .sub .rax .rcx]
  | .mul, _ => [.alu .imul .rax .rcx]
  | .div, false => [.movRI .rdx 0, .div .rcx]
  | .mod, false => [.movRI .rdx 0, .div .rcx, .movRR .rax .rdx]
  | .div, true => [.movRI .rsi 0, .cmp .rcx .r8, .setcc .rsi .e, .alu .or .rcx .rsi, .movRI .rdx 0, .div .rcx,
      .movRI .rcx 1, .alu .sub .rsi .rcx, .alu .and .rax .rsi]
  | .mod, true => [.movRI .rsi 0, .cmp .rcx .r8, .setcc .rsi .e, .alu .or .rcx .rsi, .movRI .rdx 0, .div .rcx,
      .alu .imul .rax .rsi, .alu .add .rax .rdx]
  | .eq, _ => [.cmp .rax .rcx, .movRI .rax 0, .setcc .rax .e]
  | .lt, _ => [.cmp .rax .rcx, .movRI .rax 0, .setcc .rax .b]
  | .land, _ => [.alu .and .rax .rcx]
  | .lor, _ => [.alu .or .rax .rcx]

/-- Whether an expression may be zero, as far as its text shows. -/
def KExpr.mayZero : KExpr → Bool
  | .lit n => S.word n == 0
  | _ => true

/-- An expression that needs one instruction, into `d`. -/
def KExpr.leafI (d : S.GReg) : KExpr → Option S.SInstr
  | .lit n => some (.movRI d (S.word n))
  | .reg r => some (getI d r)
  | .bin .. => none

/-- An expression into `rax`; from slot `t` on it may keep left sides. -/
def KExpr.evalI : KExpr → Nat → List S.SInstr
  | .lit n, _ => [.movRI .rax (S.word n)]
  | .reg r, _ => [getI .rax r]
  | .bin o a b, t => a.evalI t ++ (match b.leafI .rcx with
      | some i => [i]
      | none => .store (slotMem t) .rax :: b.evalI (t + 1) ++
        [.movRR .rcx .rax, .load .rax (slotMem t)]) ++ opI o b.mayZero

/-- The address of the word at the index in register `i` of the cell in register `a`, into `rax`. -/
def wordAt (a i : Nat) : List S.SInstr :=
  [getI .rax a, getI .rcx i, .movRI .rdx 8, .alu .imul .rcx .rdx, .alu .add .rax .rcx]

/-- The most words one mapping can have: `2 ^ 47` bytes. -/
def mapWords : Nat := 2 ^ 44

/-- The bits an address the contract maps does not have: those below a page and those from `2 ^ 47` on. -/
def offPage : Nat := 2 ^ 64 - 2 ^ 47 + 4095

/-- `allocS a s w` at address `l`: a size too large for the host is refused at once; the answer to call 2 is taken where
    it is the start of a page, not below `2 ^ 32`, and its last byte is below `2 ^ 47`. -/
def allocI (a s w l : Nat) : SCode :=
  plain [getI .rdi w, .movRI .rax mapWords, .cmp .rax .rdi, .jcc .b (l + 27), .movRI .rcx 8, .alu .imul .rdi .rcx,
    .movRI .rsi 0, .movRI .rdx 0, .movRI .rax 2, .syscall,
    .movRI .rcx offPage, .movRR .rdx .rax, .alu .and .rdx .rcx, .cmp .rdx .r8, .jcc .ne (l + 27),
    .movRI .rcx ownBase, .cmp .rax .rcx, .jcc .b (l + 27),
    .movRR .rcx .rax, .alu .add .rcx .rdi, .movRI .rdx (2 ^ 47), .cmp .rdx .rcx, .jcc .b (l + 27)] ++
  (.movRI .rcx 1, some (.alloc .rax .rdi 0 0 0)) ::
  plain [putI a .rax, putI s .rcx, .jmp (l + 28), putI s .r8]

/-- `stop` at address `l`, with the mark `m` of the end of private memory: call 4. The jump is never reached. -/
def stopI (m : Option S.SOp) (l : Nat) : SCode :=
  plain [.movRI .rdi 0, .movRI .rsi 0, .movRI .rdx 0] ++ (.movRI .rax 4, m) :: plain [.syscall, .jmp (l + 5)]

/-- *load x a i*. -/
def loadI (x a i : Nat) : SCode := plain (wordAt a i ++ [.load .rax ⟨.rax, 0⟩, putI x .rax])

/-- *store a i v*. -/
def storeI (a i v : Nat) : SCode := plain (wordAt a i ++ [getI .rcx v, .store ⟨.rax, 0⟩ .rcx])

/-- *free a*, whose size register `n` holds: call 10. The mark stands before the call, so that the thread still holds
    the region when it ends. -/
def freeI (a n : Nat) : SCode :=
  plain [getI .rdi a, getI .rsi n, .movRI .rcx 8, .alu .imul .rsi .rcx] ++
    (.movRI .rdx 0, some (.finishRegion .rdi true)) :: plain [.movRI .rax 10, .syscall]

/-- *send z v c*: call 1. -/
def sendI (z v c : Nat) : SCode :=
  plain [.movRI .rdi (S.word c), getI .rsi z, getI .rdx v, .movRI .rax 1, .syscall]

/-- *take m p*: call 9, which leaves in `rdx` whether there was an answer. Where the answer goes into the register of
    its own question the program waits for it: call 0 blocks until there is one, or until a signal ends it with
    `2 ^ 64 - 4`. -/
def takeI (m p : Nat) : SCode :=
  plain [getI .rdi p, .movRI .rsi 0, .movRI .rdx 1, .movRI .rax (if m = p then 0 else 9), .syscall, putI m .rax]

/-- *msgPresent h m*, the line after the `take`. -/
def presentI (h : Nat) : SCode := plain [putI h .rdx]

/-- *msgPayload x m*. -/
def payloadI (x m : Nat) : SCode := plain [getI .rax m, putI x .rax]

/-- *assert r*. -/
def assertI (r : Nat) : SCode := [(getI .rax r, none), (.movRI .rax 0, some (.clause .rax))]

/-- An instruction line at address `l`, by the rule of its form. `size a` is the register of the size of the cell in
    register `a`. -/
def Atom.image (size : Nat → Nat) (m : Option S.SOp) : Atom → Nat → SCode
  | .load x a i, _ => loadI x a i
  | .store a i v, _ => storeI a i v
  | .allocS a s w, l => allocI a s w l
  | .free a, _ => freeI a (size a)
  | .send z v c, _ => sendI z v c
  | .ask _, _ => []
  | .take m' p, _ => takeI m' p
  | .present h _, _ => presentI h
  | .payload x m', _ => payloadI x m'
  | .assert r, _ => assertI r
  | .stop, l => stopI m l
  | .more x h, _ => absurd h x.off

/-- Go to `t` where register `r` of the text is zero. -/
def testI (r t : Nat) : SCode := plain [getI .rax r, .cmp .rax .r8, .jcc .e t]

/-- The instructions of a tree whose first one is at address `l`. -/
def KCode.image (size : Nat → Nat) (m : Option S.SOp) (tmp : Nat) : KCode → Nat → SCode
  | .done, _ => []
  | .set r e k, l =>
    let c := plain (e.evalI tmp ++ [putI r .rax])
    c ++ k.image size m tmp (l + c.length)
  | .atom a k, l =>
    let c := a.image size m l
    c ++ k.image size m tmp (l + c.length)
  | .cond r t k, l =>
    let c := t.image size m tmp (l + 3)
    testI r (l + 3 + c.length) ++ c ++ k.image size m tmp (l + 3 + c.length)
  | .alt r t e k, l =>
    let c := t.image size m tmp (l + 3)
    let j := l + 3 + c.length + 1
    let d := e.image size m tmp j
    testI r j ++ c ++ plain [.jmp (j + d.length)] ++ d ++ k.image size m tmp (j + d.length)
  | .loop r b k, l =>
    let c := b.image size m tmp (l + 3)
    let j := l + 3 + c.length + 1
    testI r j ++ c ++ plain [.jmp l] ++ k.image size m tmp j

/-- The register of the size of the cell in register `a`: that of the allocation that made it. -/
def KCode.sizeReg (k : KCode) (a : Nat) : Nat :=
  (k.lines.findSome? fun | .atom (.allocS a' _ w) => if a' = a then some w else none | _ => none).getD 0

/-- The number of registers of the text. -/
def KCode.regCount (k : KCode) : Nat := k.regs.foldl (fun m r => max m (r + 1)) 0

/-- The first word of private memory for the left sides of expressions. -/
def KCode.tmp (k : KCode) : Nat := k.regCount - cellRegs

/-- The number of words of private memory. -/
def KCode.slots (k : KCode) : Nat := k.tmp + k.depth

/-- The first instructions of every start: they write every register and the flags before anything reads them, then
    mark private memory of `n` words. -/
def prologue (n : Nat) : SCode :=
  plain [.movRI .rax 0, .movRI .rcx (S.word (8 * n)), .movRI .rdx 0, .movRI .rbx 0, .movRI .rsp 0, .movRI .rbp ownBase,
    .movRI .rsi 0, .movRI .rdi 0, .movRI .r8 0, .movRI .r9 0, .movRI .r10 0, .movRI .r11 0, .movRI .r12 0,
    .movRI .r13 0, .movRI .r14 0, .movRI .r15 0, .cmp .rax .rax] ++
  if n = 0 then [] else [(.movRI .rax 0, some (.alloc .rbp .rcx 0 S.privateKind 0))]

/-- The mark of the end of `n` words of private memory. -/
def ownEnd (n : Nat) : Option S.SOp := if n = 0 then none else some (.finishPrivate .rbp)

/-- The instructions of a whole code tree. -/
def KCode.fullImage (k : KCode) : SCode :=
  prologue k.slots ++ k.image k.sizeReg (ownEnd k.slots) k.tmp (prologue k.slots).length

end Gabbro.Core.Lang.M0a
