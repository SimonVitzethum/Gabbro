module

public import Core.Trusted.Event

/- The instruction set of the language, shared by the two base machines as syntax only. Every form of the language is
  elaborated into code of these instructions; machine A executes it operationally (`Code`), machine B executes it
  independently as a relation between code and event lists (`Axiomatic/Thread`). Nothing here gives an instruction a
  meaning except the arithmetic of `ArithOp`. Registers hold numbers, handle registers hold handles, message registers
  hold received answers. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A register index. -/
abbrev Reg := Nat

/-- The arithmetic of the instruction set. -/
inductive ArithOp where
  | add
  | sub
  | mul
  | div
  | mod
  | eq
  | lt
  | land
  | lor
  deriving DecidableEq

/-- The value of an arithmetic operation on two words, as the hardware computes it: a register holds a word (`Ctl.set`
keeps the low 64 bits), so addition and multiplication wrap and subtraction is in two's complement; the value of a
division or remainder by zero is a convention of the model (the hardware traps or gives another value), and an accepted
program never divides by zero. -/
def ArithOp.eval : ArithOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a + 2 ^ 64 - b % 2 ^ 64
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .eq, a, b => if a = b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0
  | .land, a, b => Nat.land a b
  | .lor, a, b => Nat.lor a b

/-- How much an access covers: `words` is the width of the slot it names (the type tag of the layout), `part` the bytes
    of the slot's word, if not all: the register that holds the first byte and the number of bytes. -/
structure Width where
  words : Nat
  part : Option (Reg × Nat) := none
  deriving DecidableEq

instance (n : Nat) : OfNat Width n := ⟨{ words := n }⟩

/-- The bytes an access of width `w` covers with the registers `reg`. -/
def Width.bytes (w : Width) (reg : Reg → Nat) : Bytes :=
  match w.part with
  | none => {}
  | some (r, n) => ⟨reg r, n⟩

/-- The registers the position of an access rests on: the offset and the first byte. -/
def Width.regs (w : Width) (off : Reg) : List Reg := off :: (w.part.map Prod.fst).toList

/-- The label of the position of an access, from the labels of its registers. -/
def Width.label (w : Width) (lab : Reg → Nat) (off : Reg) : Nat :=
  match w.part with
  | none => lab off
  | some (r, _) => joinLabel (lab off) (lab r)

/-- What the label of the word a read-modify-write leaves holds besides that of the operand: `old` the label found. -/
def RmwOp.label (op : RmwOp Reg) (lab : Reg → Nat) (old : Nat) : Nat := match op with
  | .swap => 0
  | .cas e _ => joinLabel old (lab e)
  | _ => old

/-- The width fits the machine word, and a part has a length hardware accesses at once. -/
def Width.Bounded (w : Width) : Prop :=
  w.words < 2 ^ 64 ∧ ∀ r n, w.part = some (r, n) → r < 2 ^ 64 ∧ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)

/-- What a page allocation is for: its purpose, and whether its cell is device memory (`device`), the registers of a
    device, or normal memory. -/
structure PageUse where
  purpose : Nat
  device : Bool := false
  deriving DecidableEq

instance (n : Nat) : OfNat PageUse n := ⟨{ purpose := n }⟩

/-- The number of the kind of the cell. -/
def PageUse.kind (u : PageUse) : Nat := if u.device then 3 else 0

/-- One instruction. `kind` of an allocation is `0` data, `1` key, `2` nonce, `3` device memory. An access addresses the
word at the handle's base plus the offset register, and there the bytes its width names. `auth` and `algo` name
registers that hold a question: the instruction itself takes the newest answer to it as its authority, so an authority
is used where it is read and never kept for a later decision. An answer taken into a message register (`take`) and its
payload read into a number register (`msgPayload`) are a checked copy, carrying the answer's label; every effect that
depends on it, through data or control, must depend on the answer its receiving context took last for that question, by
that origin (context, epoch and receipt index on A, the receive event on B) (`AnswersCurrent`), so no decision rests on
a stale copy; a nonce and a wrap destination are handle-named. -/
inductive Instr where
  | const (r : Reg) (n : Nat)
  | arith (o : ArithOp) (r a b : Reg)
  | jump (t : Nat)
  /-- Go to `t` when register `r` is not zero, else to the next instruction. -/
  | branch (r : Reg) (t : Nat)
  /-- Allocate a cell of `size` words; the handle goes to handle register `k`. The provider may refuse; then `k`
      holds the empty handle, which no instruction can test, so this form has no failure channel and no text
      may use it (`lineReads`); programs allocate with `allocS` or `allocP`. -/
  | alloc (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
  | free (k : Reg)
  | load (r k off : Reg) (order : Order) (ty : Nat) (width : Width)
  | store (k off v : Reg) (order : Order) (ty : Nat) (width : Width) (auth : Option Reg)
  /-- Read the word into `r` and write what `op` gives of it and `v`, in one access. -/
  | rmw (op : RmwOp Reg) (r k off v : Reg) (order : Order) (ty : Nat) (width : Width)
  | fence (order : Order)
  | send (qid payload : Reg) (label channel : Nat) (released : Bool) (auth : Option Reg)
  | ask (qid : Reg)
  /-- The newest answer to question `qid` this context received, into message register `m`. -/
  | take (m qid : Reg)
  /-- Pass the handle of register `k` to the context named by register `to`. -/
  | grant (k to : Reg) (auth : Option Reg)
  /-- The `i`-th handle this context holds, into handle register `k`. -/
  | pick (k i : Reg)
  | quarantine (k : Reg)
  | revoke (k : Reg)
  | erase (k : Reg)
  | persist (k : Reg)
  | protect (k : Reg)
  /-- Start the context named by register `c` in domain `d`; it runs from its entry point. -/
  | spawn (st c : Reg) (d : Nat)
  /-- Wait for the end of the context named by register `c`. -/
  | join (c : Reg)
  /-- End this context. -/
  | stop
  | switchDomain (d : Nat)
  | clock (r : Reg)
  | crypto (key : Reg) (nonce : Option Reg) (purpose : Nat) (algo : Option Reg)
  | wrap (key dest : Reg)
  /-- Acquire lock `l` at rank `rank`; waiting for a held lock is no step. -/
  | lock (l rank : Nat)
  | unlock (l : Nat)
  /-- Compare the first words of the cells of handles `a` and `b` in fixed time; `1` into `r` if equal. -/
  | ctEq (r a b : Reg)
  | mark (p : Nat)
  | require (p : Nat)
    /-- A declared clause is due here; its value has been computed into register `r` (not zero: it holds). The legs
    check this value at the site; that it is the clause the text writes is the elaboration's (the trusted base reads
    only the declarations of the text, not its expressions). -/
  | assert (r : Reg)
  /-- The payload of the answer in message register `m` (zero when it holds none), into register `r`. -/
  | msgPayload (r m : Reg)
  /-- `1` into register `r` when message register `m` holds an answer, else `0`. -/
  | msgPresent (r m : Reg)
  /-- Give the context named by register `to` a copy of the handle of register `k`; this context keeps it. -/
  | share (k to : Reg)
  /-- The hardware's hash of registers `a` and `b`, into register `r`. -/
  | hash (r a b : Reg)
    /-- The hardware's keyed hash (`Hw.mac`) under the key the hardware's key store holds for the key cell of handle
    register `key` (of purpose `purpose`, `Hw.keyOf`)
      of register `data`, into register `r`: a release function whose key never enters memory. -/
  | mac (r key data : Reg) (purpose : Nat)
    /-- Reset the timing state of the core for the acting domain (time protection on a domain switch: flushing the
    caches, predictors and buffers the core keeps, as L1D flush, IBPB and `verw` do, padded to a fixed duration). It
    changes no register and no memory; what it does to the timing cell is the hardware's (`Hw.touch`), and row
    `timingFlush` states that the state it leaves and the time it takes depend on nothing before it. -/
  | flushTiming
    /-- Force the context named by register `r` out (guest exit forced by timer/interrupt): it ends between
      two instructions once it holds/wait for no lock (until then the exit waits), handles passing to this
      context before its own; `r` then holds the count of distinct handles passed. Only its spawner in this
      start may do so (`confinementAt`), never a declared-device context. The exit lands between two
      instructions: a multiword instruction (erasure, zeroing allocation, keyed hash) is never half done
      (the generated exit path completes or rolls it back). -/
  | preempt (r : Reg)
    /-- Allocate a cell of `size` words; on success register `st` holds `1` and the handle register `k` the handle, on
    failure (the provider refuses; always when no base admits the allocation) `st`
      holds `0` and `k` the empty handle. -/
  | allocS (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
    /-- Allocate a cell of `pages` whole pages: its size is `pages` times the page size of the hardware, which the
    program does not know, and its base is page aligned. A cell an outside party may reach (a device, a DMA buffer) is
    allocated this way. On success register `st` holds `1` and the handle register `k` the handle, on failure (the
    provider refuses; always when `pages` is zero or no base admits the allocation) `st` holds `0` and `k` the empty
    handle. The cell is plain data or, where `use` says so, device memory: raw layout, not executable. -/
  | allocP (k st pages : Reg) (label : Nat) (use : PageUse)

/-- The addresses elaboration may go on to after instruction `i` at address `pc`: a jump or branch
    target, the fall-through after a branch, and nothing after a `stop`. -/
def Instr.succs (pc : Nat) : Instr → List Nat
  | .jump t => [t]
  | .branch _ t => [t, pc + 1]
  | .stop => []
  | _ => [pc + 1]

/-- Code: an instruction at each address, and the entry address of every context. -/
structure Code where
  instr : Nat → Option Instr
  entry : Ctx → Nat

/-- Every immediate of the instruction and every register index it names fits the machine word it runs on: constants,
labels, kinds (only the four), purposes, channels, domains, locks, marks, type and width tags and register indices
below `2 ^ 64`, and allocation layouts outputting only such tags. Jump and branch targets are bounded separately (by the
device base, in the goal). -/
def Instr.Bounded : Instr → Prop := fun ins => match ins with
  | .const r n => r < 2 ^ 64 ∧ n < 2 ^ 64
  | .arith _ r a b => r < 2 ^ 64 ∧ a < 2 ^ 64 ∧ b < 2 ^ 64
  | .branch r _ => r < 2 ^ 64
  | .alloc k size label kind purpose layout _ =>
      k < 2 ^ 64 ∧ size < 2 ^ 64 ∧ label < 2 ^ 64 ∧ kind ≤ 3 ∧ purpose < 2 ^ 64 ∧
      ∀ off ty width, layout off = some (ty, width) → ty < 2 ^ 64 ∧ width < 2 ^ 64
  | .allocS k st size label kind purpose layout _ =>
      k < 2 ^ 64 ∧ st < 2 ^ 64 ∧ size < 2 ^ 64 ∧ label < 2 ^ 64 ∧ kind ≤ 3 ∧ purpose < 2 ^ 64 ∧
      ∀ off ty width, layout off = some (ty, width) → ty < 2 ^ 64 ∧ width < 2 ^ 64
  | .load r k off _ ty width => r < 2 ^ 64 ∧ k < 2 ^ 64 ∧ off < 2 ^ 64 ∧ ty < 2 ^ 64 ∧ width.Bounded
  | .store k off v _ ty width auth => k < 2 ^ 64 ∧ off < 2 ^ 64 ∧ v < 2 ^ 64 ∧ ty < 2 ^ 64 ∧ width.Bounded ∧
      ∀ q, auth = some q → q < 2 ^ 64
  | .rmw op r k off v _ ty width => r < 2 ^ 64 ∧ k < 2 ^ 64 ∧ off < 2 ^ 64 ∧ v < 2 ^ 64 ∧ ty < 2 ^ 64 ∧ width.Bounded ∧
      ∀ e ∈ op.regs, e < 2 ^ 64
  | .send q p label channel _ auth => q < 2 ^ 64 ∧ p < 2 ^ 64 ∧ label < 2 ^ 64 ∧ channel < 2 ^ 64 ∧
      ∀ a, auth = some a → a < 2 ^ 64
  | .ask q => q < 2 ^ 64
  | .take m q => m < 2 ^ 64 ∧ q < 2 ^ 64
  | .grant k to auth => k < 2 ^ 64 ∧ to < 2 ^ 64 ∧ ∀ a, auth = some a → a < 2 ^ 64
  | .pick k i => k < 2 ^ 64 ∧ i < 2 ^ 64
  | .free k | .quarantine k | .revoke k | .erase k | .persist k | .protect k | .join k |
      .clock k | .assert k | .preempt k => k < 2 ^ 64
  | .spawn st c d => st < 2 ^ 64 ∧ c < 2 ^ 64 ∧ d < 2 ^ 64
  | .switchDomain d => d < 2 ^ 64
  | .crypto key nonce purpose algo => key < 2 ^ 64 ∧ purpose < 2 ^ 64 ∧
      (∀ q, nonce = some q → q < 2 ^ 64) ∧ ∀ a, algo = some a → a < 2 ^ 64
  | .wrap key dest => key < 2 ^ 64 ∧ dest < 2 ^ 64
  | .lock l rank => l < 2 ^ 64 ∧ rank < 2 ^ 64
  | .unlock l => l < 2 ^ 64
  | .ctEq r a b | .hash r a b => r < 2 ^ 64 ∧ a < 2 ^ 64 ∧ b < 2 ^ 64
  | .mark p => p < 2 ^ 64
  | .require p => p < 2 ^ 64
  | .msgPayload r m | .msgPresent r m => r < 2 ^ 64 ∧ m < 2 ^ 64
  | .share k to => k < 2 ^ 64 ∧ to < 2 ^ 64
  | .mac r key data purpose => r < 2 ^ 64 ∧ key < 2 ^ 64 ∧ data < 2 ^ 64 ∧ purpose < 2 ^ 64
  | .allocP k st pages label use => k < 2 ^ 64 ∧ st < 2 ^ 64 ∧ pages < 2 ^ 64 ∧ label < 2 ^ 64 ∧ use.purpose < 2 ^ 64
  | _ => True

/-- Every instruction of the code is bounded. -/
def Code.Bounded (code : Code) : Prop := ∀ pc i, code.instr pc = some i → i.Bounded

/-- An instruction the hardware may execute transiently as a generic step: not an allocation (own rules
`Transient.alloc*`, any script-chosen base), not a keyed hash where the target table puts a speculation barrier before
it and speculation follows the code (`barrier`, `followsCode`; elsewhere a run is sent to the `mac` past any barrier,
and a program computing one selects both rows, `Goal.CodeModel.rowsOf`), not a forced exit (serialise), and not a fence
or a timing flush under a speculation barrier with every fence; without one, speculation runs past a fence and past a
flush, whose younger µops a flush without a serialising fence does not stop. -/
def Instr.transient (barrier followsCode : Bool) : Instr → Bool
  | .fence .. => !barrier
  | .alloc .. => false
  | .allocS .. => false
  | .allocP .. => false
  | .mac .. => !(barrier && followsCode)
  | .flushTiming => !barrier
  | .preempt _ => false
  | _ => true

/-- The register with the question whose newest answer the instruction reads as it runs: a `take`, or an effect that
    cites the answer as its authority (`authMsg`). No other instruction tells whether an answer has arrived. -/
def Instr.answerRead : Instr → Option Reg
  | .take _ q => some q
  | .store _ _ _ _ _ _ auth | .send _ _ _ _ _ auth | .grant _ _ auth | .crypto _ _ _ auth => auth
  | _ => none

/-- What decides whether an exchange is made has the label zero, as what decides a branch taken in the open: hardware
    may show the outcome in its time. `course` is the context's (a weak one may fail by a choice of the hardware, as a
    start is refused), `cell` the label of the cell it exchanges in, into which its registers flow. -/
def Instr.ExchangeOpen (course cell : Nat) : Instr → Prop
  | .rmw (.cas _ weak) .. => cell = 0 ∧ (weak = true → course = 0)
  | _ => True

/-- A silent instruction that reads an arrival: its tick is visible unconditionally. -/
def Instr.readsArrival : Instr → Bool | .take .. => true | .pick .. => true | _ => false

/-- A transient run may pass the instruction, with the registers it has, as if it had succeeded, whatever its
    preconditions: a lock another context holds, a join of a context that has not ended, and a stop, past which the
    processor runs on (a system call is no speculation barrier). -/
def Instr.passable : Instr → Bool
  | .lock .. | .join .. | .stop => true
  | _ => false

/-- Every way on from address `pc` comes to address `j` before it ends. -/
inductive Code.AllReach (code : Code) (j : Nat) : Nat → Prop where
  | here : code.AllReach j j
  | step {pc : Nat} {i : Instr} : pc ≠ j → code.instr pc = some i → i.succs pc ≠ [] →
      (∀ q ∈ i.succs pc, code.AllReach j q) → code.AllReach j pc

/-- Address `j` joins the branch at `b`: every way on from it comes to `j`. -/
def Code.Joins (code : Code) (b j : Nat) : Prop :=
  j ≠ b ∧ ∃ i, code.instr b = some i ∧ ∀ q ∈ i.succs b, code.AllReach j q

/-- Address `j` is the nearest join of the branch at `b`: every other join is at or after it. -/
def Code.IsJoin (code : Code) (b j : Nat) : Prop :=
  code.Joins b j ∧ ∀ j', code.Joins b j' → j ≤ j'

open Classical in
/-- The nearest join of the branch at `b`, if it has one. -/
noncomputable def Code.joinAt (code : Code) (b : Nat) : Option Nat :=
  if h : ∃ j, code.IsJoin b j then some (Classical.choose h) else none

/-- The registers an instruction writes and reads: number registers written, number registers read, handle
    registers written, handle registers read. -/
def Instr.flow : Instr → List Reg × List Reg × List Reg × List Reg
  | .const r _ => ([r], [], [], [])
  | .arith _ r a b => ([r], [a, b], [], [])
  | .branch r _ => ([], [r], [], [])
  | .alloc k size .. => ([], [size], [k], [])
  | .allocS k st size .. => ([st], [size], [k], [])
  | .allocP k st pages .. => ([st], [pages], [k], [])
  | .free k => ([], [], [], [k])
  | .load r k off _ _ w => ([r], w.regs off, [], [k])
  | .store k off v _ _ w auth => ([], w.regs off ++ [v] ++ auth.toList, [], [k])
  | .rmw op r k off v _ _ w => (r :: op.regs, w.regs off ++ [v] ++ op.regs, [], [k])
  | .send qid payload _ _ _ auth => ([], [qid, payload] ++ auth.toList, [], [])
  | .ask qid => ([], [qid], [], [])
  | .take _ q => ([], [q], [], [])
  | .grant k dst auth => ([], [dst] ++ auth.toList, [], [k])
  | .pick k i => ([], [i], [k], [])
  | .quarantine k => ([], [], [], [k])
  | .revoke k => ([], [], [], [k])
  | .erase k => ([], [], [], [k])
  | .persist k => ([], [], [], [k])
  | .protect k => ([], [], [], [k])
  | .spawn st c _ => ([st], [c], [], [])
  | .join c => ([], [c], [], [])
  | .clock r => ([r], [], [], [])
  | .crypto key nonce _ algo => ([], algo.toList, [], [key] ++ nonce.toList)
  | .wrap key dest => ([], [], [], [key, dest])
  | .ctEq r a b => ([r], [], [], [a, b])
  | .assert r => ([], [r], [], [])
  | .msgPayload r _ => ([r], [], [], [])
  | .msgPresent r _ => ([r], [], [], [])
  | .share k dst => ([], [dst], [], [k])
  | .hash r a b => ([r], [a, b], [], [])
  | .mac r key data _ => ([r], [data], [], [key])
  | .preempt r => ([r], [r], [], [])
  | .jump _ | .fence _ | .stop | .switchDomain _ | .lock .. | .unlock _ | .mark _ | .require _ | .flushTiming =>
    ([], [], [], [])

end Gabbro.Core.Ref
