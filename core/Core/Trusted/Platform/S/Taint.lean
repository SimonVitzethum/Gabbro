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
  /-- The answers the durable copy of each byte was last flushed or evicted with (a fault writing a
      durable byte replaces them), so a crash restores the answers of the durable contents. -/
  durAns : Nat → List (Nat × Nat)
  /-- The step of the last input of each thread to each question. -/
  taken : Nat → Nat → Option Nat
  /-- The number of steps so far. -/
  now : Nat
  /-- The label of the quotient and remainder the core keeps of the last division (`SState.quot`), which a
      faulting division of any thread may read transiently; a crash keeps it, as the core does. -/
  quot : Nat
  /-- The label of the memory shape, as A's `State.shapeLab` and B's `Execution.shapeAt`: the labels of
      every successful mapping (its call's arguments and control) and of every region end (its base
      register's label and the thread's control) so far, in every thread; a crash keeps it. Whether a
      later mapping succeeds depends on which ranges are already mapped, so the result register of a
      mapping call carries it. -/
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

open Classical in
/-- The labels after one step. A value carries the labels of everything it was computed from and the control of its
thread, and a value loaded or stored at an address also the label of the address register
    (where a secret index points tells the secret); a register holds the result of a release function when
    the hardware's keyed hash wrote it in an instruction marked as a cryptographic operation with that key
    register (so `CryptoHygiene` checks the key region), when the end of a comparison in constant time (`ctEnd`) sets it
    from the flags without a branch (`setcc` on equality of a `cmp` of two registers inside the comparison:
    one bit of equality, as A's `ctEq` — the register then holds exactly that bit only when its value before
    the `setcc` was below 256, the higher bytes being preserved), or when it copies such a register, and
    never by a mark alone (an unkeyed hash is no release); a hash carries the labels of its operands, a keyed
    hash that of its data (its key stays in its region); a comparison or arithmetic gives the flags
    their label, `setcc` gives it to its register, and a conditional jump puts it on the control of the thread
    until the thread comes to the jump's nearest join (`sJoinAt`, as A's `Code.joinAt`), or for the rest of
    the start when it has none (a jump that runs again keeps its labels and its newest answers); the answers
     each value depends on follow the same ways, an input adding its own (question, step); a store gives its label to
     the buffer and the bytes take it only when it reaches memory (a mapping call drains the caller's
     buffer and the stores of the call and zeroes the fresh range outside the durable range first, and
     a trap drains only the trapping thread's buffer — the other buffers stay — and clears every register
     but `rsp`, the flags and the quotient; see `SStep.call`/`SStep.trap`);
     the result of a system call, and what
     the operating system stores with it, carries the arguments
    and control of the call, the range of memory the call reads and, for an input, the label the text
     declares for its question, and for a call of a mapping kind (`img.io.mapsKind n args`, whether it maps
     or fails) also the memory shape before it
     (`τ.shape`, to which the call's arguments and control then contribute when it maps, as do the arguments of a
     call that unmaps a window and the base register and control of an instruction ending a region);
     a thread the call starts begins with the labels of the whole register file,
    the flags and the control of the starting thread (`Taint.whole`: the host may copy any register); a flush or a
    write-back gives durable memory the labels and answers of memory     (a fault
    byte carries the phantom label `1 <<< 64` and the phantom answer `(0, now)`, which no take of any thread produces
    (`now` counts
    every step of the trace and a crash keeps it, so takes of later rounds take larger steps), in memory
    and, when the byte lies in the durable range, in durable memory too; a glitched register
    likewise); a crash restores
    the memory labels of the durable bytes and clears all other memory labels (the `dur` snapshot itself is
    kept; its out-of-range entries are never read again). -/
noncomputable def Taint.step0 (img : SImage) (τ : Taint) : SState × SEv → Taint
  | (s, .exec k rip) =>
    match s.threads k, img.code rip with
    | some t, some i =>
      let τ := { τ with pcs := fun k' => if k' = k then (τ.pcs k).filter (fun e => e.2.2.1 != some rip) else τ.pcs k' }
      let c := τ.pc k
      let ca := τ.pcAns k
      let setA := fun (r : GReg) (as : List (Nat × Nat)) => fun k' q => if k' = k ∧ q = r then as else τ.ans k' q
      let setFA := fun (as : List (Nat × Nat)) => fun k' => if k' = k then as else τ.flagAns k'
      let setR := fun (r : GReg) (l : Nat) => fun k' q => if k' = k ∧ q = r then l else τ.reg k' q
      let setF := fun (l : Nat) => fun k' => if k' = k then l else τ.flag k'
      let wr := fun (a l : Nat) => fun x => if a ≤ x ∧ x < a + 8 then l else τ.mem x
      let ct : Bool := match img.ann rip with
        | some .ctBegin => true
        | some .ctEnd => false
        | _ => τ.inCt k
      let rr : Bool := match img.ann rip, i with
        | some .ctEnd, .setcc _ .e => τ.ctCmp k
        | _, _ => false
      let cc : Bool := match i with
        | .cmp _ _ => ct
        | .alu .. => false
        | .div _ | .hash .. | .mac .. => false
        | .cmpxchg .. => false
        | _ => τ.ctCmp k
      let inCt' : Nat → Bool := fun k' => if k' = k then ct else τ.inCt k'
      let ctCmp' : Nat → Bool := fun k' => if k' = k then cc else τ.ctCmp k'
      let τ := { τ with inCt := inCt', ctCmp := ctCmp' }
      let frShape : Nat := match img.ann rip with
        | some (.finishRegion b _) => τ.reg k b ||| c
        | _ => 0
      let frAns : List (Nat × Nat) := match img.ann rip with
        | some (.finishRegion b _) => τ.ans k b ++ ca
        | _ => []
      let setV := fun (r : GReg) (b : Bool) => fun k' q => if k' = k ∧ q = r then b else τ.rel k' q
      match i with
      | .movRI d _ => { τ with shape := τ.shape ||| frShape,
                               shapeAns := τ.shapeAns ++ frAns,
                               reg := setR d c, rel := setV d rr, ans := setA d ca }
      | .movRR d r =>
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := setR d (τ.reg k r ||| c), rel := setV d (τ.rel k r || rr), ans := setA d (τ.ans k r ++ ca) }
      | .load d o =>
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := setR d (τ.word t k (t.addr o) ||| τ.reg k o.base ||| c), rel := setV d rr,
                 ans := setA d (τ.ans k o.base ++ τ.wordAns t k (t.addr o) ++ ca) }
      | .store o r =>
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 buf := fun k' => if k' = k then τ.buf k ++ [τ.reg k r ||| τ.reg k o.base ||| c] else τ.buf k',
                 bufAns := fun k' => if k' = k then τ.bufAns k ++ [τ.ans k r ++ τ.ans k o.base ++ ca] else τ.bufAns k' }
      | .alu _ d r =>
        let l := τ.reg k d ||| τ.reg k r ||| c
        let as := τ.ans k d ++ τ.ans k r ++ ca
        let lf := match i with | .alu .imul .. | .alu .and .. | .alu .or .. | .alu .xor .. => l ||| τ.flag k | _ => l
        let fa := match i with
          | .alu .imul .. | .alu .and .. | .alu .or .. | .alu .xor .. => as ++ τ.flagAns k
          | _ => as
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := setR d l, flag := setF lf, rel := setV d rr, ans := setA d as, flagAns := setFA fa }
      | .div r =>
        let l := τ.reg k r ||| τ.reg k .rax ||| τ.reg k .rdx ||| c ||| τ.flag k
        let as := τ.ans k r ++ τ.ans k .rax ++ τ.ans k .rdx ++ ca ++ τ.flagAns k
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then l else τ.reg k' q, flag := setF l,
                 rel := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then rr else τ.rel k' q,
                 ans := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then as else τ.ans k' q, flagAns := setFA as,
                 quot := l }
      | .cmp a b => { τ with shape := τ.shape ||| frShape,
                             shapeAns := τ.shapeAns ++ frAns,
                             flag := setF (τ.reg k a ||| τ.reg k b ||| c),
                             flagAns := setFA (τ.ans k a ++ τ.ans k b ++ ca) }
      | .jcc _ _ =>
        let old := (((τ.pcs k).find? fun e => e.2.2.2 == rip).map Prod.fst).getD 0
        { τ with shape := τ.shape ||| frShape, shapeAns := τ.shapeAns ++ frAns, pcs := fun k' => if k' = k then
            (τ.flag k ||| old, τ.flagAns k, sJoinAt img.code rip, rip) :: (τ.pcs k).filter (fun e => e.2.2.2 != rip)
            else τ.pcs k' }
      | .xchg o r =>
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := setR r (τ.word t k (t.addr o) ||| τ.reg k o.base ||| c),
                 mem := wr (t.addr o) (τ.reg k r ||| τ.reg k o.base ||| c), rel := setV r rr,
                 ans := setA r (τ.ans k o.base ++ τ.wordAns t k (t.addr o) ++ ca),
                 memAns := fun x => if t.addr o ≤ x ∧ x < t.addr o + 8 then
                   τ.ans k r ++ τ.ans k o.base ++ ca else τ.memAns x }
      | .cmpxchg o r =>
        let l := τ.word t k (t.addr o) ||| τ.reg k r ||| τ.reg k .rax ||| τ.reg k o.base ||| c
        let as := τ.ans k r ++ τ.ans k .rax ++ τ.ans k o.base ++ τ.wordAns t k (t.addr o) ++ ca
        if read64 s.mem (t.addr o) % wordMod = t.reg .rax % wordMod then
          { τ with shape := τ.shape ||| frShape,
                   shapeAns := τ.shapeAns ++ frAns,
                   reg := setR .rax l, flag := setF l, mem := wr (t.addr o) l, rel := setV .rax rr, ans := setA .rax as,
                   flagAns := setFA as,
                   memAns := fun x => if t.addr o ≤ x ∧ x < t.addr o + 8 then
                     τ.ans k r ++ τ.ans k o.base ++ ca else τ.memAns x }
        else
          { τ with shape := τ.shape ||| frShape,
                   shapeAns := τ.shapeAns ++ frAns,
                   reg := setR .rax l, flag := setF l, rel := setV .rax rr, ans := setA .rax as,
                   flagAns := setFA as }
      | .hash d a b =>
        let l := τ.reg k a ||| τ.reg k b ||| c ||| τ.flag k
        let as := τ.ans k a ++ τ.ans k b ++ ca ++ τ.flagAns k
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then l else τ.reg k' q,
                 flag := setF l,
                 flagAns := setFA as,
                 rel := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then false else τ.rel k' q,
                 ans := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then as else τ.ans k' q }
      | .mac d kr a =>
        let keyed : Bool := match img.ann rip with
          | some (.crypto key _ _) => key == kr
          | _ => false
        let l := τ.reg k a ||| τ.reg k kr ||| c ||| τ.flag k
        let as := τ.ans k a ++ τ.ans k kr ++ ca ++ τ.flagAns k
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then l else τ.reg k' q,
                 flag := setF l,
                 flagAns := setFA as,
                 rel := fun k' q => if k' = k ∧ q = d then keyed else if k' = k ∧ (q = .rcx ∨ q = .r11) then false
                   else τ.rel k' q,
                 ans := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then as else τ.ans k' q }
      | .setcc d _ =>
        let keep : Bool := decide (t.reg d < 256)
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := setR d (τ.flag k ||| τ.reg k d ||| c), rel := setV d (rr && keep),
                 ans := setA d (τ.flagAns k ++ τ.ans k d ++ ca) }
      | _ => { τ with shape := τ.shape ||| frShape, shapeAns := τ.shapeAns ++ frAns }
    | _, _ => τ
  | (_, .drain k p) =>
    { τ with mem := fun x => if p.addr ≤ x ∧ x < p.addr + p.bytes.length then (τ.buf k).headD 0 else τ.mem x,
             memAns := fun x => if p.addr ≤ x ∧ x < p.addr + p.bytes.length then (τ.bufAns k).headD [] else τ.memAns x,
             buf := fun k' => if k' = k then (τ.buf k).tail else τ.buf k',
             bufAns := fun k' => if k' = k then (τ.bufAns k).tail else τ.bufAns k' }
  | (s, .intr k) =>
    let l : Nat := (s.threads k).elim (τ.whole k) fun t =>
      ((img.io.input (t.reg .rax) t.args).map img.decl.qlabel).getD 0 ||| τ.args k
    let as : List (Nat × Nat) := (s.threads k).elim (τ.wholeAns k) fun t =>
      ((img.io.input (t.reg .rax) t.args).map fun q => (q, τ.now)).toList ++ τ.argsAns k
    let inp : Nat → Bool := fun q => (s.threads k).elim false fun t =>
      img.io.input (t.reg .rax) t.args == some q
    let rg : Nat → GReg → Nat := fun k' q =>
      if k' = k ∧ q = .rax then l
      else if k' = k ∧ q = .rcx then τ.pc k
      else if k' = k ∧ q = .r11 then τ.flag k ||| τ.pc k
      else τ.reg k' q
    let an : Nat → GReg → List (Nat × Nat) := fun k' q =>
      if k' = k ∧ q = .rax then as
      else if k' = k ∧ q = .rcx then τ.pcAns k
      else if k' = k ∧ q = .r11 then τ.flagAns k ++ τ.pcAns k
      else τ.ans k' q
    { τ with reg := rg, ans := an,
             rel := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rcx ∨ q = .r11) then false else τ.rel k' q,
             taken := fun k' q => if k' = k ∧ inp q = true then some τ.now else τ.taken k' q }
  | (s, .call k n args r ps) =>
    let lr := match s.threads k, img.io.reads n args with
      | some t, some (a, len) => τ.range t k a len
      | _, _ => 0
    let isMap : Bool := (img.io.maps n args r).isSome
    let l := (((img.io.input n args).map img.decl.qlabel).getD 0 ||| τ.args k ||| lr) |||
      (if img.io.mapsKind n args then τ.shape else 0)
    let ra := match s.threads k, img.io.reads n args with
      | some t, some (a, len) => τ.rangeAns t k a len
      | _, _ => []
    let as := ((img.io.input n args).map fun q => (q, τ.now)).toList ++ τ.argsAns k ++ ra ++
      (if img.io.mapsKind n args then τ.shapeAns else [])
    let caller : List (Pending × Nat) := match s.threads k with | some t => t.buf.zip (τ.buf k) | none => []
    let callerA : List (Pending × List (Nat × Nat)) := match s.threads k with
      | some t => t.buf.zip (τ.bufAns k) | none => []
    let applyL : (Nat → Nat) → List (Pending × Nat) → Nat → Nat := fun m bs => bs.foldl (fun m q => fun x => if q.1.addr
      ≤ x ∧ x < q.1.addr + q.1.bytes.length then q.2 else m x) m
    let applyA : (Nat → List (Nat × Nat)) → List (Pending × List (Nat × Nat)) → Nat → List (Nat × Nat) := fun m bs =>
      bs.foldl (fun m q => fun x => if q.1.addr ≤ x ∧ x < q.1.addr + q.1.bytes.length then q.2 else m x) m
    let mem1 : Nat → Nat := τ.mem
    let memAns1 : Nat → List (Nat × Nat) := τ.memAns
    let mem2 : Nat → Nat := match img.io.maps n args r with
      | some (a, len) => fun x => if a ≤ x ∧ x < a + len ∧ Taint.inDurable img x = false then 0
          else applyL (applyL mem1 caller) (ps.map fun p => (p, l)) x
      | none => mem1
    let memAns2 : Nat → List (Nat × Nat) := match img.io.maps n args r with
      | some (a, len) => fun x => if a ≤ x ∧ x < a + len ∧ Taint.inDurable img x = false then []
          else applyA (applyA memAns1 callerA) (ps.map fun p => (p, as)) x
      | none => memAns1
    { τ with shape := τ.shape ||| (if isMap then τ.args k ||| τ.pc k else 0) |||
                 (if (img.io.revokes n args).isSome then τ.args k else 0),
             shapeAns := τ.shapeAns ++ (if isMap then τ.argsAns k else []) ++
                 (if (img.io.revokes n args).isSome then τ.argsAns k else []),
             reg := fun k' q => if k' = k ∧ q = .rax then l else if k' = k ∧ q = .rcx then τ.pc k
               else if k' = k ∧ q = .r11 then τ.flag k ||| τ.pc k
               else if (k' = k ∧ img.io.keeps q = false) ∨ (s.threads k').isNone then τ.whole k
               else τ.reg k' q,
             flag := fun k' => if (k' = k ∧ img.io.keepsFlags = false) ∨ (s.threads k').isNone then τ.whole k
               else τ.flag k',
             flagAns := fun k' => if (k' = k ∧ img.io.keepsFlags = false) ∨ (s.threads k').isNone then τ.wholeAns k
               else τ.flagAns k',
             rel := fun k' q => if (k' = k ∧ (q = .rax ∨ q = .rcx ∨ q = .r11 ∨ img.io.keeps q = false)) ∨
                 (s.threads k').isNone then false
               else τ.rel k' q,
             ans := fun k' q => if k' = k ∧ q = .rax then as else if k' = k ∧ q = .rcx then τ.pcAns k
               else if k' = k ∧ q = .r11 then τ.flagAns k ++ τ.pcAns k
               else if (k' = k ∧ img.io.keeps q = false) ∨ (s.threads k').isNone then τ.wholeAns k
               else τ.ans k' q,
             taken := fun k' q => if k' = k ∧ img.io.input n args = some q then some τ.now
               else if (s.threads k').isNone then τ.taken k q else τ.taken k' q,
             pcs := fun k' => if (s.threads k').isNone then [(τ.whole k, τ.wholeAns k, none, 0)] else τ.pcs k',
             ctCmp := fun k' => if k' = k then false else τ.ctCmp k',
             mem := mem2,
             memAns := memAns2,
             buf := fun k' => if k' = k then if isMap then [] else τ.buf k ++ (wordPendings ps).map (fun _ => l)
               else τ.buf k',
             bufAns := fun k' => if k' = k then if isMap then [] else τ.bufAns k ++ (wordPendings ps).map (fun _ => as)
               else τ.bufAns k' }
  | (_, .flushDone k a) =>
    { τ with dur := fun x => if a ≤ x ∧ x < a + 8 ∧ Taint.inDurable img x then τ.mem x else τ.dur x,
             durAns := fun x => if a ≤ x ∧ x < a + 8 ∧ Taint.inDurable img x then τ.memAns x else τ.durAns x }
  | (_, .evict w) =>
    { τ with dur := fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ Taint.inDurable img x then τ.mem x else τ.dur x,
             durAns := fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ Taint.inDurable img x then τ.memAns x else τ.durAns x }
  | (_, .evictTorn w mask) =>
    { τ with dur := fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ Taint.inDurable img x ∧
          (mask / 2 ^ (x - w * 8)) % 2 = 1 then τ.mem x else τ.dur x,
             durAns := fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ Taint.inDurable img x ∧
          (mask / 2 ^ (x - w * 8)) % 2 = 1 then τ.memAns x else τ.durAns x }
  | (_, .flushTorn k a mask) =>
    { τ with dur := fun x => if a ≤ x ∧ x < a + 8 ∧ Taint.inDurable img x ∧
          (mask / 2 ^ (x - a)) % 2 = 1 then τ.mem x else τ.dur x,
             durAns := fun x => if a ≤ x ∧ x < a + 8 ∧ Taint.inDurable img x ∧
          (mask / 2 ^ (x - a)) % 2 = 1 then τ.memAns x else τ.durAns x }
  | (_, .crash) => { Taint.zero with
      mem := fun x => if Taint.inDurable img x then τ.dur x else 0, dur := τ.dur,
      quot := τ.quot, shape := τ.shape, shapeAns := τ.shapeAns, now := τ.now,
      memAns := Taint.memAnsCrash img τ.durAns,
      durAns := Taint.memAnsCrash img τ.durAns }
  | (_, .crashWarm) => { Taint.zero with
      mem := fun x => if Taint.inDurable img x then τ.dur x else 0, dur := τ.dur,
      quot := τ.quot, shape := τ.shape, shapeAns := τ.shapeAns, now := τ.now,
      memAns := Taint.memAnsCrash img τ.durAns,
      durAns := Taint.memAnsCrash img τ.durAns }
  | (_, .fault a _) =>
    { τ with mem := fun x => if x = a then τ.mem x ||| (1 <<< 64) else τ.mem x,
             dur := fun x => if x = a ∧ Taint.inDurable img x then τ.dur x ||| (1 <<< 64) else τ.dur x,
             memAns := fun x => if x = a then [(0, τ.now)] else τ.memAns x,
             durAns := fun x => if x = a ∧ Taint.inDurable img x then [(0, τ.now)] else τ.durAns x }
  | (_, .glitch k r _) =>
    { τ with reg := fun k' q => if k' = k ∧ q = r then τ.reg k' q ||| (1 <<< 64) else τ.reg k' q,
             ans := fun k' q => if k' = k ∧ q = r then (0, τ.now) :: τ.ans k' q else τ.ans k' q,
             rel := fun k' q => if k' = k ∧ q = r then false else τ.rel k' q }
  | (_, .glitchPc k r _ npc _) =>
    { τ with reg := fun k' q => if k' = k ∧ q = r then τ.reg k' q ||| (1 <<< 64) else τ.reg k' q,
             ans := fun k' q => if k' = k ∧ q = r then (0, τ.now) :: τ.ans k' q else τ.ans k' q,
             rel := fun k' q => if k' = k ∧ q = r then false else τ.rel k' q,
             flag := fun k' => if k' = k then τ.flag k' ||| (1 <<< 64) else τ.flag k',
             flagAns := fun k' => if k' = k then (0, τ.now) :: τ.flagAns k' else τ.flagAns k',
             pcs := fun k' => if k' = k then ((1 <<< 64), [(0, τ.now)], none, npc) :: τ.pcs k' else τ.pcs k' }
  | (_, .outside party a _) => { τ with
      mem := fun x => if x = a then img.decl.partyLabel party else τ.mem x,
      memAns := fun x => if x = a then [] else τ.memAns x }
  | (s, .spec k sc obs) => if obs.any (fun o => o.1 == 1) then
      { τ with quot := τ.quot ||| obs.foldl (fun l o => if o.1 == 0 then
          l ||| (s.threads k).elim 0 (fun t => τ.word t k o.2.1) else l) (τ.whole k)
          ||| sc.foldl (fun l ch => l ||| τ.stepLabel ch) 0 } else τ
  | (s, .trap k) =>
    let dm : List (Pending × Nat) := match s.threads k with | some t => t.buf.zip (τ.buf k) | none => []
    let dmA : List (Pending × List (Nat × Nat)) := match s.threads k with
      | some t => t.buf.zip (τ.bufAns k) | none => []
    { τ with reg := fun _ _ => 0,
             flag := fun _ => 0, flagAns := fun _ => [],
             rel := fun _ _ => false,
             ans := fun _ _ => [],
             buf := fun k' => if k' = k then [] else τ.buf k',
             bufAns := fun k' => if k' = k then [] else τ.bufAns k',
             mem := dm.foldl (fun m q => fun x => if q.1.addr ≤ x ∧ x < q.1.addr + q.1.bytes.length then q.2 else m x)
               τ.mem,
             memAns := dmA.foldl (fun m q => fun x => if q.1.addr ≤ x ∧ x < q.1.addr + q.1.bytes.length then q.2 else m
               x) τ.memAns,
             quot := 0 }
  | (_, .stopNow j _) =>
    { τ with reg := fun k' q => if k' = j then 0 else τ.reg k' q,
             flag := fun k' => if k' = j then 0 else τ.flag k',
             flagAns := fun k' => if k' = j then [] else τ.flagAns k',
             rel := fun k' q => if k' = j then false else τ.rel k' q,
             ans := fun k' q => if k' = j then [] else τ.ans k' q }
  | (_, _) => τ

/-- The labels after one step, which is counted. -/
noncomputable def Taint.step (img : SImage) (τ : Taint) (p : SState × SEv) : Taint :=
  { Taint.step0 img τ p with now := τ.now + 1 }

/-- The labels before the step at `n`. -/
noncomputable def STrace.taint (tr : STrace) (img : SImage) (n : Nat) : Taint := (tr.take n).foldl (Taint.step img)
  Taint.zero

/-- The label of the value the step at `i` writes to memory: of the register a store or locked instruction
    writes and of its address register, with the control of its thread. -/
noncomputable def STrace.writeLabel (tr : STrace) (img : SImage) (i : Nat) : Nat :=
  match tr[i]? with
  | some (s, .exec k rip) => match s.threads k, img.code rip with
    | some _, some (.store o r) => (tr.taint img i).reg k r ||| (tr.taint img i).reg k o.base ||| (tr.taint img i).pc k
    | some _, some (.xchg o r) => (tr.taint img i).reg k r ||| (tr.taint img i).reg k o.base ||| (tr.taint img i).pc k
    | some t, some (.cmpxchg o r) =>
      (tr.taint img i).word t k (t.addr o) ||| (tr.taint img i).reg k r ||| (tr.taint img i).reg k .rax |||
        (tr.taint img i).reg k o.base ||| (tr.taint img i).pc k
    | _, _ => 0
  | _ => 0

end Gabbro.Core.S
