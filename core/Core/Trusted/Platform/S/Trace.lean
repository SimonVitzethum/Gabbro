module

public import Core.Trusted.Platform.S.Ops

/-
  What a compiled program means on S, in S's own terms. A compiled program is an image: its code, at each
  instruction address the mark of what that instruction realises of the language (`SOp`), what the program
  declares (`SDecl`), and which system calls are its inputs, outputs and mappings of memory (`SysIO`). A run
  of the image is read as a trace of S events. Wherever S itself shows an effect, the statements read it
  from the trace and not from a mark: the bytes accessed and their values, the inputs and outputs (system
  calls the image's `SysIO` classifies), the end of a thread, the labels of data (computed from the declared
  labels of inputs through the instructions), and the context a thread runs (named by the address it started
  at). Marks name only what S cannot see: the logical regions, locks, domains and clauses of the language.
  Happens-before on S is the order x86-TSO gives: program order of the instructions and system calls of a
  thread; a store before its arrival in memory; an atomic store that arrived in memory before an atomic read
  of the same word that reads it from memory; locked instructions on one word in the order they ran; a
  spawning or exiting system call made with an empty store buffer before the steps of the new thread, or a
  join of the ended one; and every step around a crash. Nothing here refers to machine A or machine B.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- What the program declares, in S's terms, by context (a context is named by the address its threads start
    at): the context of each start address; the outside parties; the starting domain of each context and the
    level of each domain; the clearance of each outside party; memory limits, budgets and shares per domain;
    hold limits per lock; the reach and releases of each context; the protocol of each channel and the
    session of each linked channel; the duration of a constant-time comparison; the recovery invariant over
    durable memory; whether the program is deterministic; the faults it masks; the weights of the random
    questions; the bounds on ending, almost-sure ending, expected steps, privacy and guessing; the label of the answers to each question (`declare label Q N`); and the durable region
    (`declare durable B N`: the words from word address `B`, so the bytes from `8 * B`). -/
structure SDecl where
  ctxOf : Nat → Option Nat
  outside : Nat → Bool
  domain0 : Nat → Nat
  level : Nat → Nat
  clearance : Nat → Nat
  memLimit : Nat → Option Nat
  budget : Nat → Option Nat
  share : Nat → Option Nat
  holdLimit : Nat → Option Nat
  reach : Nat → Option (List Nat × List Nat)
  release : Nat → Nat → Bool
  protocol : Nat → Option (List (Nat × Nat × Nat))
  session : Nat → Option (Nat × Bool × List (Nat × Bool × Nat × Nat))
  ctDuration : Option Nat
  recover : Bytes → Bool
  deterministic : Bool
  faults : Option (Nat × Option Nat)
  random : Nat → List Nat
  ends : List (Nat × Nat × Nat × Nat)
  terminates : Nat → Bool
  expected : Nat → Option Nat
  privacy : Nat → Option (Nat × Nat)
  guess : Nat → Option (Nat × Nat × Nat)
  qlabel : Nat → Nat
  durable : Option (Nat × Nat)
  switches : Nat → Nat → Bool := fun _ _ => true
  /-- The contexts the text declares as devices: on S part of the host, never run by a thread of the image. -/
  device : Nat → Bool := fun _ => false

/-- The label of what a party outside the image writes and may read: the clearance of an outside party, the level
    of the domain a device runs in. -/
def SDecl.partyLabel (d : SDecl) (p : Nat) : Nat := if d.device p then d.level (d.domain0 p) else d.clearance p

/-- How system calls carry the language's input and output, as the host contract lays it down: which calls
    send `(channel, question, payload)` to the outside and which range of memory they send with it, which ask
    the outside a question, which map memory into the program (the range, from the arguments and the result),
    and which of them at an address the program passes, and which range of memory the operating system may
    store into; and, of an output call, the argument that carries its payload. The label of an answer is the one the program text declares for its question
    (`SDecl.qlabel`), never a value the code passes. -/
structure SysIO where
  output : Nat → List Nat → Option (Nat × Nat × Nat)
  payloadArg : Nat → Option Nat
  input : Nat → List Nat → Option Nat
  maps : Nat → List Nat → Nat → Option (Nat × Nat)
  reads : Nat → List Nat → Option (Nat × Nat)
  fills : Nat → List Nat → Option (Nat × Nat)
  /-- The mappings at an address the program passes (its first argument), as the durable region is mapped in
      every start; the operating system chooses the address of every other mapping. -/
  fixed : Nat → Bool
  /-- The calls that open a window of memory to a party outside the image (an outside party or a device): the
      party, the base, the size and whether it may write; the host and its memory protection see these calls. -/
  grants : Nat → List Nat → Option (Nat × Nat × Nat × Bool) := fun _ _ => none
  /-- The calls that close such a window again: the party and the base. -/
  revokes : Nat → List Nat → Option (Nat × Nat) := fun _ _ => none
  /-- The calls that start a thread (whether or not the start succeeds). -/
  spawns : Nat → Bool := fun _ => false

/-- Labels are sets of compartments, one per bit: data of label `a` may flow to a party of label `b` when every
    compartment of `a` is one of `b`; data computed from two values carries both their compartments (`|||`). -/
def LFlows (a b : Nat) : Prop := a &&& b = a

/-- A compiled program on S. -/
structure SImage where
  code : Nat → Option SInstr
  ann : Nat → Option SOp
  decl : SDecl
  io : SysIO

/-- A run of an image: the steps taken from a state, each with the state before it. -/
inductive SRun (img : SImage) (os : Os) (hw : SHw) : SState → List (SState × SEv) → SState → Prop where
  | nil (s : SState) : SRun img os hw s [] s
  | cons {s s' s'' : SState} {e : SEv} {rest : List (SState × SEv)} :
      SStep img.code os hw s e s' → SRun img os hw s' rest s'' → SRun img os hw s ((s, e) :: rest) s''

/-- A trace: the steps of a run, each with the state before it. -/
abbrev STrace := List (SState × SEv)

/-- The thread whose instruction, system call or flush the step at `i` is; drains, evictions, crashes and
    faults are no instruction of a thread. -/
def STrace.thread (tr : STrace) (i : Nat) : Option Nat :=
  (tr[i]?).bind fun p => match p.2 with
    | .exec k _ => some k
    | .call k .. => some k
    | .flush k _ => some k
    | _ => none

/-- The thread `k` as it was before the step at `i`. -/
def STrace.threadAt (tr : STrace) (i k : Nat) : Option Thread := (tr[i]?).bind fun p => p.1.threads k

/-- The context of thread `k` at step `i`: the context of the address it started at. -/
def STrace.ctx (tr : STrace) (img : SImage) (i k : Nat) : Option Nat :=
  (tr.threadAt i k).bind fun t => img.decl.ctxOf t.entry

/-- The marked operation of the step at `i`, with its operands. -/
def STrace.op (tr : STrace) (img : SImage) (i : Nat) : Option SOpV :=
  match tr[i]? with
  | some (s, .exec k rip) => (img.ann rip).bind fun o => (s.threads k).map fun t => o.read t
  | some (s, .call k ..) => (s.threads k).bind fun t => (img.ann t.rip).map fun o => o.read t
  | _ => none

/-- A crash lies strictly between the steps `a` and `b`. -/
def CrashBetween (tr : STrace) (a b : Nat) : Prop :=
  ∃ k s, a < k ∧ k < b ∧ tr[k]? = some (s, SEv.crash)

/-- The step at `i` ends thread `k`: a system call after which the thread has exited. -/
def STrace.ends (tr : STrace) (i k : Nat) : Prop :=
  ∃ s n args r ps, tr[i]? = some (s, SEv.call k n args r ps) ∧
    ((tr[i + 1]?).bind fun p => p.1.threads k).map Thread.done = some true

/-- The step at `i` starts thread `t`: a system call after which the slot `t` holds a thread. -/
def STrace.starts (tr : STrace) (i t : Nat) : Prop :=
  ∃ s k n args r ps, tr[i]? = some (s, SEv.call k n args r ps) ∧ (s.threads t).isNone ∧
    ((tr[i + 1]?).bind fun p => p.1.threads t).isSome

/-- The step at `i` is an output of thread `k`: `(channel, question, payload)`. -/
def STrace.output (tr : STrace) (img : SImage) (i k ch q v : Nat) : Prop :=
  ∃ s n args r ps, tr[i]? = some (s, SEv.call k n args r ps) ∧ img.io.output n args = some (ch, q, v)

/-- The step at `i` is an input of thread `k`: the answer `r` to question `q`, of the label `l` the text
    declares for `q`. -/
def STrace.input (tr : STrace) (img : SImage) (i k q l r : Nat) : Prop :=
  ∃ s n args ps, tr[i]? = some (s, SEv.call k n args r ps) ∧ img.io.input n args = some q ∧
    l = img.decl.qlabel q

/-- A memory access of an instruction: its thread, the address of its eight bytes, whether it writes, the
    value it writes, whether it is a locked instruction, and whether it is atomic (locked, or marked atomic
    and on an aligned word). -/
structure SAccess where
  thread : Nat
  addr : Nat
  writes : Bool
  value : Nat
  locked : Bool
  atomic : Bool

/-- Whether a mark makes an access atomic. -/
def isAtomicMark : Option SOp → Bool
  | some .atomic => true
  | _ => false

/-- The memory access the step at `i` issues, if any (a compare-exchange writes only when the compare holds). -/
def STrace.access (tr : STrace) (img : SImage) (i : Nat) : Option SAccess :=
  match tr[i]? with
  | some (s, .exec k rip) => (s.threads k).bind fun t => match img.code rip with
    | some (.load _ o) =>
      some ⟨k, t.addr o, false, 0, false, isAtomicMark (img.ann rip) && t.addr o % 8 == 0⟩
    | some (.store o r) =>
      some ⟨k, t.addr o, true, t.reg r, false, isAtomicMark (img.ann rip) && t.addr o % 8 == 0⟩
    | some (.xchg o r) => some ⟨k, t.addr o, true, t.reg r, true, true⟩
    | some (.cmpxchg o r) =>
      some ⟨k, t.addr o, decide (word (read64 s.mem (t.addr o)) = word (t.reg .rax)), t.reg r, true, true⟩
    | _ => none
  | _ => none

/-- The bytes `[a, a + 8)` and `[b, b + 8)` overlap. -/
def overlap8 (a b : Nat) : Prop := a < b + 8 ∧ b < a + 8

/-- The stores thread `k` put into its buffer in the steps `[a, n)`: one per store instruction, and those of
    the operating system with each of its system calls. -/
def STrace.storesIn (tr : STrace) (img : SImage) (k a n : Nat) : Nat :=
  ((List.range (n - a)).map fun i => match tr[a + i]? with
    | some (_, .exec k' rip) => if k' = k then (match img.code rip with
      | some (.store ..) => 1
      | _ => 0) else 0
    | some (_, .call k' _ _ _ ps) => if k' = k then ps.length else 0
    | _ => 0).sum

/-- The stores of thread `k` that reached memory in the steps `[a, n)`. -/
def STrace.drainsIn (tr : STrace) (k a n : Nat) : Nat :=
  ((List.range (n - a)).filter fun i => match tr[a + i]? with
    | some (_, .drain k' _) => k' == k
    | _ => false).length

/-- The store at `s` is the one that reaches memory at `d`: both in the same start, and as many stores of
    the thread were issued before `s` in that start as reached memory before `d` (buffers drain in order). -/
def STrace.DrainOf (tr : STrace) (img : SImage) (s d : Nat) : Prop :=
  ∃ k rip o r st sd p a, tr[s]? = some (st, SEv.exec k rip) ∧ img.code rip = some (.store o r) ∧
    tr[d]? = some (sd, SEv.drain k p) ∧ a ≤ s ∧ s < d ∧
    (a = 0 ∨ ∃ sc, tr[a - 1]? = some (sc, SEv.crash)) ∧ ¬ CrashBetween tr (a - 1) (d + 1) ∧
    tr.storesIn img k a s = tr.drainsIn k a d

/-- The step at `m` puts bytes covering the address `a` into memory: a drained store or a locked write. -/
def STrace.WritesMem (tr : STrace) (img : SImage) (m a : Nat) : Prop :=
  (∃ s k p, tr[m]? = some (s, SEv.drain k p) ∧ p.addr ≤ a ∧ a < p.addr + p.bytes.length) ∨
  ∃ acc, tr.access img m = some acc ∧ acc.locked = true ∧ acc.addr ≤ a ∧ a < acc.addr + 8

/-- Thread `k` reads the word at `a` from memory at step `j`, not from its own store buffer. -/
def STrace.ReadsMemory (tr : STrace) (j k a : Nat) : Prop :=
  ∃ t, tr.threadAt j k = some t ∧ ∀ p ∈ t.buf, ¬ (p.addr < a + 8 ∧ a < p.addr + p.bytes.length)

/-- Synchronisation on S: a store before its arrival in memory; an atomic store that arrived in memory before
    an atomic read of the same word that reads it from memory with no write of the word between; locked
    instructions on one word, and a locked write before an atomic read of the word from memory; a spawn made
    with an empty buffer before the new thread; an exit made with an empty buffer before a join of its
    context; and every step around a crash. -/
def STrace.Sync (tr : STrace) (img : SImage) (i j : Nat) : Prop :=
  i < j ∧
  (tr.DrainOf img i j ∨
    (∃ s a b, tr.DrainOf img s i ∧ tr.access img s = some a ∧ a.atomic = true ∧ tr.access img j = some b ∧
      b.atomic = true ∧ b.addr = a.addr ∧ tr.ReadsMemory j b.thread b.addr ∧
      ∀ m, i < m → m < j → ¬ tr.WritesMem img m b.addr) ∨
    (∃ a b, tr.access img i = some a ∧ a.locked = true ∧ tr.access img j = some b ∧ b.atomic = true ∧
      b.addr = a.addr ∧ (b.locked = true ∨ (tr.ReadsMemory j b.thread b.addr ∧
        ∀ m, i < m → m < j → ¬ tr.WritesMem img m b.addr))) ∨
    (∃ k t th, tr.thread i = some k ∧ tr.threadAt i k = some th ∧ th.buf = [] ∧ tr.starts i t ∧
      tr.thread j = some t ∧ ¬ CrashBetween tr i j) ∨
    (∃ t th c, tr.ends i t ∧ tr.threadAt i t = some th ∧ th.buf = [] ∧ img.decl.ctxOf th.entry = some c ∧
      tr.op img j = some (.join c) ∧ ¬ CrashBetween tr i j) ∨
    (∃ s, tr[j]? = some (s, SEv.crash)) ∨ (∃ s, tr[i]? = some (s, SEv.crash)))

/-- Happens-before on S: program order of each thread's instructions and system calls within a start, and
    synchronisation, closed under transitivity. -/
inductive SHb (tr : STrace) (img : SImage) : Nat → Nat → Prop where
  | po {i j k : Nat} : i < j → tr.thread i = some k → tr.thread j = some k → ¬ CrashBetween tr i j →
      SHb tr img i j
  | sync {i j : Nat} : tr.Sync img i j → SHb tr img i j
  | trans {i j k : Nat} : SHb tr img i j → SHb tr img j k → SHb tr img i k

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
  /-- The step of the last input of each thread to each question. -/
  taken : Nat → Nat → Option Nat
  /-- The number of steps so far. -/
  now : Nat

/-- No label anywhere. -/
def Taint.zero : Taint :=
  ⟨fun _ _ => 0, fun _ => 0, fun _ => [], fun _ => [], fun _ => 0, fun _ => 0, fun _ _ => false, fun _ => false,
    fun _ => false, fun _ _ => [], fun _ => [], fun _ _ => none, 0⟩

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

/-- The label of the range `[a, a + n)` as thread `t` (number `k`) reads it. -/
def Taint.range (τ : Taint) (t : Thread) (k a n : Nat) : Nat :=
  (List.range n).foldl (fun l i => l ||| τ.byte t k (a + i)) 0

/-- The label of the arguments of a system call of thread `k`: its number (`rax`, which decides what the call
    does), every argument register and its control. -/
def Taint.args (τ : Taint) (k : Nat) : Nat :=
  [GReg.rdi, .rsi, .rdx, .r10, .r8, .r9].foldl (fun l r => l ||| τ.reg k r) (τ.pc k ||| τ.reg k .rax)

/-- The labels after one step. A value carries the labels of everything it was computed from and the
    control of its thread, and a value loaded or stored at an address also the label of the address register
    (where a secret index points tells the secret); a register holds the result of a release function when
    the hardware's keyed hash wrote it in an instruction marked as a cryptographic operation with that key
    register (so `CryptoHygiene` checks the key region), when the end of a comparison in constant time (`ctEnd`) sets it
    from the flags without a branch (`setcc` on equality of a `cmp` of two registers inside the comparison:
    one bit of equality, as A's `ctEq`), or when it copies such a register, and
    never by a mark alone (an unkeyed hash is no release); a hash carries the labels of its operands, a keyed
    hash that of its data (its key stays in its region); a comparison or arithmetic gives the flags
    their label, `setcc` gives it to its register, and a conditional jump puts it on the control of the thread
    until the thread comes to the jump's nearest join (`sJoinAt`, as A's `Code.joinAt`), or for the rest of
    the start when it has none (a jump that runs again keeps its labels and its newest answers); the answers
    each value depends on follow the same ways, an input adding its own (question, step); a store gives its label to the buffer and the bytes take it only when it reaches
    memory; the result of a system call, and what the operating system stores with it, carries the arguments
    and control of the call, the range of memory the call reads and, for an input, the label the text
    declares for its question; a thread the call starts begins with the label of the call's arguments in its
    registers and control; a flush or a write-back gives durable memory the labels of memory; a crash keeps
    the labels of durable memory and clears all others. -/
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
      let setV := fun (r : GReg) (b : Bool) => fun k' q => if k' = k ∧ q = r then b else τ.rel k' q
      match i with
      | .movRI d _ => { τ with reg := setR d c, rel := setV d rr, ans := setA d ca }
      | .movRR d r =>
        { τ with reg := setR d (τ.reg k r ||| c), rel := setV d (τ.rel k r || rr), ans := setA d (τ.ans k r ++ ca) }
      | .load d o =>
        { τ with reg := setR d (τ.word t k (t.addr o) ||| τ.reg k o.base ||| c), rel := setV d rr,
                 ans := setA d (τ.ans k o.base ++ ca) }
      | .store o r =>
        { τ with buf := fun k' => if k' = k then τ.buf k ++ [τ.reg k r ||| τ.reg k o.base ||| c] else τ.buf k' }
      | .alu _ d r =>
        let l := τ.reg k d ||| τ.reg k r ||| c
        let as := τ.ans k d ++ τ.ans k r ++ ca
        let lf := match i with | .alu .imul .. => l ||| τ.flag k | _ => l
        let fa := match i with | .alu .imul .. => as ++ τ.flagAns k | _ => as
        { τ with reg := setR d l, flag := setF lf, rel := setV d rr, ans := setA d as, flagAns := setFA fa }
      | .div r =>
        let l := τ.reg k r ||| τ.reg k .rax ||| τ.reg k .rdx ||| c ||| τ.flag k
        let as := τ.ans k r ++ τ.ans k .rax ++ τ.ans k .rdx ++ ca ++ τ.flagAns k
        { τ with reg := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then l else τ.reg k' q, flag := setF l,
                 rel := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then rr else τ.rel k' q,
                 ans := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then as else τ.ans k' q, flagAns := setFA as }
      | .cmp a b => { τ with flag := setF (τ.reg k a ||| τ.reg k b ||| c), flagAns := setFA (τ.ans k a ++ τ.ans k b ++ ca) }
      | .jcc _ _ =>
        let old := (((τ.pcs k).find? fun e => e.2.2.2 == rip).map Prod.fst).getD 0
        { τ with pcs := fun k' => if k' = k then
            (τ.flag k ||| old, τ.flagAns k, sJoinAt img.code rip, rip) :: (τ.pcs k).filter (fun e => e.2.2.2 != rip)
            else τ.pcs k' }
      | .xchg o r =>
        { τ with reg := setR r (τ.word t k (t.addr o) ||| τ.reg k o.base ||| c),
                 mem := wr (t.addr o) (τ.reg k r ||| τ.reg k o.base ||| c), rel := setV r rr,
                 ans := setA r (τ.ans k o.base ++ ca) }
      | .cmpxchg o r =>
        let l := τ.word t k (t.addr o) ||| τ.reg k r ||| τ.reg k .rax ||| τ.reg k o.base ||| c
        let as := τ.ans k r ++ τ.ans k .rax ++ τ.ans k o.base ++ ca
        { τ with reg := setR .rax l, flag := setF l, mem := wr (t.addr o) l, rel := setV .rax rr, ans := setA .rax as,
                 flagAns := setFA as }
      | .hash d a b =>
        let l := τ.reg k a ||| τ.reg k b ||| c ||| τ.flag k
        let as := τ.ans k a ++ τ.ans k b ++ ca ++ τ.flagAns k
        { τ with reg := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then l else τ.reg k' q, flag := setF l, flagAns := setFA as,
                 rel := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then false else τ.rel k' q,
                 ans := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then as else τ.ans k' q }
      | .mac d kr a =>
        let keyed : Bool := match img.ann rip with
          | some (.crypto key _ _) => key == kr
          | _ => false
        let l := τ.reg k a ||| τ.reg k kr ||| c ||| τ.flag k
        let as := τ.ans k a ++ τ.ans k kr ++ ca ++ τ.flagAns k
        { τ with reg := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then l else τ.reg k' q, flag := setF l, flagAns := setFA as,
                 rel := fun k' q => if k' = k ∧ q = d then keyed else if k' = k ∧ (q = .rcx ∨ q = .r11) then false
                   else τ.rel k' q,
                 ans := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then as else τ.ans k' q }
      | .setcc d _ =>
        let keep : Bool := decide (τ.reg k d = 0)
        { τ with reg := setR d (τ.flag k ||| τ.reg k d ||| c), rel := setV d (rr && keep),
                 ans := setA d (τ.flagAns k ++ τ.ans k d ++ ca) }
      | _ => τ
    | _, _ => τ
  | (_, .drain k p) =>
    { τ with mem := fun x => if p.addr ≤ x ∧ x < p.addr + p.bytes.length then (τ.buf k).headD 0 else τ.mem x,
             buf := fun k' => if k' = k then (τ.buf k).tail else τ.buf k' }
  | (s, .call k n args _ ps) =>
    let lr := match s.threads k, img.io.reads n args with
      | some t, some (a, len) => τ.range t k a len
      | _, _ => 0
    let l := ((img.io.input n args).map img.decl.qlabel).getD 0 ||| τ.args k ||| lr
    let as := ((img.io.input n args).map fun q => (q, τ.now)).toList ++ τ.argsAns k
    { τ with reg := fun k' q => if k' = k ∧ q = .rax then l else if k' = k ∧ q = .rcx then τ.pc k
               else if k' = k ∧ q = .r11 then τ.flag k ||| τ.pc k else if (s.threads k').isNone then τ.args k
               else τ.reg k' q,
             rel := fun k' q => if (k' = k ∧ (q = .rax ∨ q = .rcx ∨ q = .r11)) ∨ (s.threads k').isNone then false
               else τ.rel k' q,
             ans := fun k' q => if k' = k ∧ q = .rax then as else if k' = k ∧ q = .rcx then τ.pcAns k
               else if k' = k ∧ q = .r11 then τ.flagAns k ++ τ.pcAns k else if (s.threads k').isNone then τ.argsAns k
               else τ.ans k' q,
             taken := fun k' q => if k' = k ∧ img.io.input n args = some q then some τ.now
               else if (s.threads k').isNone then τ.taken k q else τ.taken k' q,
             pcs := fun k' => if (s.threads k').isNone then [(τ.args k, τ.argsAns k, none, 0)] else τ.pcs k',
             buf := fun k' => if k' = k then τ.buf k ++ ps.map (fun _ => l) else τ.buf k' }
  | (s, .flush k a) =>
    { τ with dur := fun x => if a / 64 * 64 ≤ x ∧ x < a / 64 * 64 + 64 then τ.mem x else τ.dur x }
  | (_, .evict w) => { τ with dur := fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 then τ.mem x else τ.dur x }
  | (_, .crash) => { Taint.zero with mem := τ.dur, dur := τ.dur }
  | (_, .outside party a _) => { τ with mem := fun x => if x = a then img.decl.partyLabel party else τ.mem x }
  | (_, _) => τ

/-- The labels after one step, which is counted. -/
noncomputable def Taint.step (img : SImage) (τ : Taint) (p : SState × SEv) : Taint := { Taint.step0 img τ p with now := τ.now + 1 }

/-- The labels before the step at `n`. -/
noncomputable def STrace.taint (tr : STrace) (img : SImage) (n : Nat) : Taint := (tr.take n).foldl (Taint.step img) Taint.zero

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

/-- The bytes a system call `n` with `args` of thread `k` in the state `s` sends with it: the range of memory it
    reads, as the thread reads it (its own pending stores first). -/
def sentBytes (img : SImage) (s : SState) (k n : Nat) (args : List Nat) : List Nat :=
  match s.threads k, img.io.reads n args with
  | some t, some (a, len) => (List.range len).map fun x => t.view s.mem (a + x)
  | _, _ => []

/-- The label of the arguments of a system call of thread `k` but the argument `skip` (by its position), with
    its control. -/
def Taint.argsBut (τ : Taint) (k : Nat) (skip : Option Nat) : Nat :=
  (([GReg.rdi, .rsi, .rdx, .r10, .r8, .r9].zip (List.range 6)).filter fun p => decide (some p.2 ≠ skip)).foldl
    (fun l p => l ||| τ.reg k p.1) (τ.pc k ||| τ.reg k .rax)

/-- The label of what an output system call at `i` of thread `k` sends besides its payload: its other
    arguments, its control and the range of memory it sends. A declared release passes only its payload (the
    result of a release function) down; everything else it sends keeps its label. -/
noncomputable def STrace.releaseLabel (tr : STrace) (img : SImage) (i k : Nat) : Nat :=
  match tr[i]? with
  | some (s, .call _ n args _ _) => match s.threads k with
    | some t => (tr.taint img i).argsBut k (img.io.payloadArg n) ||| (match img.io.reads n args with
      | some (a, len) => (tr.taint img i).range t k a len
      | none => 0)
    | none => 0
  | _ => 0

/-- The label of the data an output system call at `i` of thread `k` sends: its arguments, its control, and
    the range of memory the call sends, as the thread reads it. -/
noncomputable def STrace.outLabel (tr : STrace) (img : SImage) (i k : Nat) : Nat :=
  match tr[i]? with
  | some (s, .call _ n args _ _) => match s.threads k with
    | some t => (tr.taint img i).args k ||| (match img.io.reads n args with
      | some (a, len) => (tr.taint img i).range t k a len
      | none => 0)
    | none => 0
  | _ => 0

end Gabbro.Core.S
