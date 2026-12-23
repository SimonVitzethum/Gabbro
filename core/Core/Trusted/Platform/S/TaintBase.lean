module

public import Core.Trusted.Platform.S.Trace

/-
  The labels of data along a run of S (`Taint`): of every register, flag, buffered store and byte, as the
  program's flow legs read them, step by step.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The labels of data along a run: of each thread's registers, flags and control (what its branches so far
    depended on), of each store waiting in a thread's buffer (in order), and of each byte of memory and of
    durable memory. -/
structure Taint where
  reg : Nat → GReg → Nat
  flag : Nat → Nat
  /-- The open conditional jumps of each thread: label, answers, join address, address of the jump. -/
  pcs : Nat → List (Nat × List (Nat × Nat) × Option Nat × Nat)
  buf : Nat → List Nat
  mem : Nat → Nat
  dur : Nat → Nat
  /-- Whether each register holds the result of a release function. -/
  rel : Nat → GReg → Bool
  /-- Whether each thread is inside a comparison in constant time (`ctBegin` up to `ctEnd`). -/
  inCt : Nat → Bool
  /-- Whether the flags of each thread were set by a `cmp` of two registers inside such a comparison. -/
  ctCmp : Nat → Bool
  /-- The answers (question, step of the input) each register and the flags of each thread depend on. -/
  ans : Nat → GReg → List (Nat × Nat)
  flagAns : Nat → List (Nat × Nat)
  /-- The answers each buffered store of a thread was written with, in buffer order. -/
  bufAns : Nat → List (List (Nat × Nat))
  /-- The answers each byte of memory was last written with (by a store drained to memory, a locked
      instruction, a host call's stores or an outside write clearing them). -/
  memAns : Nat → List (Nat × Nat)
  /-- The answers the durable copy of each byte was last flushed or evicted with, so a crash restores the answers of the
      durable contents. -/
  durAns : Nat → List (Nat × Nat)
  /-- The step of the last input of each thread to each question. -/
  taken : Nat → Nat → Option Nat
  /-- The number of steps so far. -/
  now : Nat
  /-- The label of the quotient and remainder the core keeps of the last division (`SState.quot`), which a
      faulting division of any thread may read transiently; a crash keeps it, as the core does. -/
  quot : Nat
  /-- The label of the memory shape, as A's `State.shapeLab` and B's `Execution.shapeAt`: the labels of
      every successful mapping and every unmap (its call's arguments and control) and of every region end (its base
      register's label and the thread's control) so far, in every thread; a crash keeps it. Whether a
      later mapping succeeds depends on which ranges are already mapped, so the result register of a
      mapping or unmapping call carries it. -/
  shape : Nat
  /-- The answers the shape label depends on, as `shape` collects them: a mapping call's result carries the
      shape answers from before it, and a successful mapping or region end adds its own (its arguments and
      control, in `argsAns`) for the mappings after it. -/
  shapeAns : List (Nat × Nat)

/-- No label anywhere. -/
def Taint.zero : Taint :=
  ⟨fun _ _ => 0, fun _ => 0, fun _ => [], fun _ => [], fun _ => 0, fun _ => 0, fun _ _ => false, fun _ => false,
    fun _ => false, fun _ _ => [], fun _ => [], fun _ => [], fun _ => [], fun _ => [], fun _ _ => none, 0, 0, 0,
    []⟩

/-- The labels of a start, the first and every one after a crash: the registers and the flags hold what the loader or
    the machine left in them, whatever that was, as over A and B, until the text writes them; only the stack pointer is
    set for it by the operating system. A keyed hash leaves the same bit in what it leaves undefined: what the hardware
    holds of the key may stand there. -/
def Taint.start : Taint :=
  { Taint.zero with reg := fun _ q => if q = .rsp then 0 else 1 <<< 64, flag := fun _ => 1 <<< 64 }

/-- The label of the control of thread `k`: of every conditional jump it has not joined since. -/
def Taint.pc (τ : Taint) (k : Nat) : Nat := (τ.pcs k).foldl (fun l e => l ||| e.1) 0

/-- The answers the control of thread `k` depends on. -/
def Taint.pcAns (τ : Taint) (k : Nat) : List (Nat × Nat) := (τ.pcs k).flatMap fun e => e.2.1

/-- The answers the arguments of a system call of thread `k` depend on, with its control. -/
def Taint.argsAns (τ : Taint) (k : Nat) : List (Nat × Nat) :=
  [GReg.rax, .rdi, .rsi, .rdx, .r10, .r8, .r9].flatMap (τ.ans k) ++ τ.pcAns k

/-- The label of the byte at `x` as thread `t` (number `k`) reads it: of memory, and of every store in its
    buffer that covers it. -/
def Taint.byte (τ : Taint) (t : Thread) (k x : Nat) : Nat :=
  ((t.buf.zip (τ.buf k)).filter fun q => decide (q.1.addr ≤ x ∧ x < q.1.addr + q.1.bytes.length)).foldl
    (fun l q => l ||| q.2) (τ.mem x)

/-- The label of the eight bytes at `a` as thread `t` (number `k`) reads them. -/
def Taint.word (τ : Taint) (t : Thread) (k a : Nat) : Nat :=
  (List.range 8).foldl (fun l i => l ||| τ.byte t k (a + i)) 0

/-- The answers of the byte at `x` as thread `t` (number `k`) reads it: of the last store in its buffer
    covering it, as `Thread.view` reads it, or of memory when no buffered store covers it. -/
def Taint.byteAns (τ : Taint) (t : Thread) (k x : Nat) : List (Nat × Nat) :=
  ((t.buf.zip (τ.bufAns k)).filter fun q =>
    decide (q.1.addr ≤ x ∧ x < q.1.addr + q.1.bytes.length)).foldl
      (fun _ q => q.2) (τ.memAns x)

/-- The answers of the eight bytes at `a` as thread `t` (number `k`) reads them: of the last store in its
    buffer covering each byte, or of memory. -/
def Taint.wordAns (τ : Taint) (t : Thread) (k a : Nat) : List (Nat × Nat) :=
  (List.range 8).flatMap fun i => τ.byteAns t k (a + i)

/-- The answers of the bytes of the range `[a, a + len)` as thread `t` (number `k`) reads them: the
    counterpart of `Taint.range` in the answer column, for what a system call reads from memory. -/
def Taint.rangeAns (τ : Taint) (t : Thread) (k a len : Nat) : List (Nat × Nat) :=
  (List.range len).flatMap fun i => τ.byteAns t k (a + i)

/-- The label of the range `[a, a + n)` as thread `t` (number `k`) reads it. -/
def Taint.range (τ : Taint) (t : Thread) (k a n : Nat) : Nat :=
  (List.range n).foldl (fun l i => l ||| τ.byte t k (a + i)) 0

/-- The label of the arguments of a system call of thread `k`: its number (`rax`, which decides what the call
    does), every argument register and its control. -/
def Taint.args (τ : Taint) (k : Nat) : Nat :=
  [GReg.rdi, .rsi, .rdx, .r10, .r8, .r9].foldl (fun l r => l ||| τ.reg k r) (τ.pc k ||| τ.reg k .rax)

/-- The labels and the answers of the whole register file, the flags and the control of thread `k`: what a
    thread a system call starts may begin with (the operating system copies or chooses from all of them). -/
def Taint.whole (τ : Taint) (k : Nat) : Nat :=
  [GReg.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].foldl
    (fun l r => l ||| τ.reg k r) (τ.pc k ||| τ.flag k)

def Taint.wholeAns (τ : Taint) (k : Nat) : List (Nat × Nat) :=
  [GReg.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].flatMap
    (τ.ans k) ++ τ.flagAns k ++ τ.pcAns k

/-- Whether the byte at `x` lies in the durable range the declaration names. -/
def Taint.inDurable (img : SImage) (x : Nat) : Bool :=
  match img.decl.durable with
  | some (b, n) => decide (8 * b ≤ x ∧ x < 8 * b + 8 * n)
  | none => false

/-- The answers of memory after a crash: those of the durable bytes survive, all others are forgotten. -/
def Taint.memAnsCrash (img : SImage) (memAns : Nat → List (Nat × Nat)) : Nat → List (Nat × Nat) :=
  fun x => match img.decl.durable with
    | some (b, n) => if 8 * b ≤ x ∧ x < 8 * (b + n) then memAns x else []
    | none => []

/-- From address `rip`, with the labels `reg` and `flag`, the text first writes what it did not put into a register or
    the flags itself (bit 64: what a start left, or a keyed hash of its key), from constants: only constants are moved
    and clean registers compared until every register and the flags are clean. -/
inductive SImage.ClearsFirst (img : SImage) : (GReg → Nat) → Nat → Nat → Prop where
  | clean {reg : GReg → Nat} {flag rip : Nat} : (∀ q, reg q &&& (1 <<< 64) = 0) → flag &&& (1 <<< 64) = 0 →
      img.ClearsFirst reg flag rip
  | const {reg : GReg → Nat} {flag rip v : Nat} {d : GReg} : img.code rip = some (.movRI d v) →
      img.ClearsFirst (fun q => if q = d then 0 else reg q) flag (rip + 1) → img.ClearsFirst reg flag rip
  | cmp {reg : GReg → Nat} {flag rip : Nat} {a b : GReg} : img.code rip = some (.cmp a b) →
      reg a &&& (1 <<< 64) = 0 → reg b &&& (1 <<< 64) = 0 → img.ClearsFirst reg 0 (rip + 1) →
      img.ClearsFirst reg flag rip

/-- The label of a word a transient run sampled from `src`: of the register, flags, buffer store or
    memory word it names in the label state, and the top bit (as on A, a fault's register) for a stale
    entry, a key, or a value the environment planted, whose label no present state records. -/
def Taint.srcLabel (τ : Taint) (src : Src) : Nat :=
  match src with
  | .stale _ => 1 <<< 64
  | .buf j p _ => ((τ.buf j).reverse[p]?).getD (1 <<< 64)
  | .reg j r => τ.reg j r
  | .key _ _ => 1 <<< 64
  | .zero => 0
  | .env _ => 1 <<< 64
  | .quot => τ.quot
  | .rem => τ.quot
  | .mem a => (List.range 8).foldl (fun l i => l ||| τ.mem (a + i)) 0
  | .flags j => τ.flag j

/-- The labels the sampled sources of one transient choice contribute to the quotient the core keeps:
    those of a sampled load's source and of a faulting division's quotient and remainder sources. -/
def Taint.stepLabel (τ : Taint) (ch : SpecStep) : Nat :=
  match ch with
  | .sample src => τ.srcLabel src
  | .divFault qs vs => τ.srcLabel qs ||| τ.srcLabel vs
  | _ => 0

end Gabbro.Core.S
