module

public import Core.Trusted.Platform.S.Machine

/-
  What a compiled program means on S, in S's own terms. A compiled program is an image: its code, and for
  each instruction address what that instruction realises of the language (`SOp`), with its operands in
  registers; the translation of each language form puts these marks on the instructions of its template.
  A run of the image is read as a trace of S events: which thread did what, which bytes it accessed, and
  the marked operations with their operands read from the registers when they ran. Happens-before on S is
  program order of a thread, the order x86-TSO itself gives (a load or locked instruction that reads bytes
  a drained store wrote happens after it; locked instructions on one word are ordered), and the
  operations of the operating system: a spawn before the new thread, an exit before a join of it.
  Nothing here refers to machine A or machine B.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- What an instruction realises of the language; operands in registers are read when it runs. -/
inductive SOp where
  /-- The region `[base, base + size)` is handed to the thread, with a label, a kind and a purpose. -/
  | alloc (base size : GReg) (label kind purpose : Nat)
  /-- The region at `base` ends: freed (`reuse`) or quarantined. -/
  | finishRegion (base : GReg) (reuse : Bool)
  /-- The thread gives the region at `base` to thread `to`, keeping it (`keep`, a share) or not (a grant). -/
  | give (to : GReg) (base : GReg) (keep : Bool)
  /-- The thread takes, waits for or releases a lock of the given rank. -/
  | acquire (lock rank : Nat)
  | release (lock : Nat)
  /-- The thread sends the word in `val` on a channel, a message of kind `q` with the label of its data, as a
      declared release or not. -/
  | send (ch label q : Nat) (released : Bool) (val : GReg)
  /-- The thread asks the question `q`, or receives an answer to it in `val`. -/
  | ask (q : Nat)
  | recv (q label : Nat) (val : GReg)
  /-- The thread enters the domain `d`. -/
  | switchDomain (d : Nat)
  /-- The thread zeroes, or makes durable, the region at `base`. -/
  | erase (base : GReg)
  | persist (base : GReg)
  /-- A declared clause is checked: it holds when `holds` is not zero. -/
  | clause (holds : GReg)
  /-- The thread marks or requires a point. -/
  | mark (p : Nat)
  | require (p : Nat)
  /-- The thread waits for the end of the thread in `t`. -/
  | join (t : GReg)
  /-- The memory access of this instruction carries data of this label, and is atomic or not. -/
  | access (label : Nat) (atomic : Bool)
  /-- The thread ends. -/
  | finish
  /-- The thread acts on the answer to `q` it holds in `val`. -/
  | use (q : Nat) (val : GReg)
  /-- A cryptographic operation with the key region at `key` and a nonce from the word at `nonce`, for a
      purpose; a wrap of the key region into the word at `dest`. -/
  | crypto (key nonce : GReg) (purpose : Nat)
  | wrap (key dest : GReg)
  /-- A comparison of constant duration begins or ends. -/
  | ctBegin
  | ctEnd
  /-- The instruction waits for the lock. -/
  | spin (lock : Nat)
  /-- The system call realises the effect of the device site. -/
  | effect (site : Nat)

/-- The operation with its operands read: register operands become words. -/
inductive SOpV where
  | alloc (base size label kind purpose : Nat)
  | finishRegion (base : Nat) (reuse : Bool)
  | give (to base : Nat) (keep : Bool)
  | acquire (lock rank : Nat)
  | release (lock : Nat)
  | send (ch label q : Nat) (released : Bool) (val : Nat)
  | ask (q : Nat)
  | recv (q label val : Nat)
  | switchDomain (d : Nat)
  | erase (base : Nat)
  | persist (base : Nat)
  | clause (holds : Bool)
  | mark (p : Nat)
  | require (p : Nat)
  | access (label : Nat) (atomic : Bool)
  | join (t : Nat)
  | finish
  | use (q val : Nat)
  | crypto (key nonce purpose : Nat)
  | wrap (key dest : Nat)
  | ctBegin
  | ctEnd
  | spin (lock : Nat)
  | effect (site : Nat)

/-- Read the operands of an operation in a thread. -/
def SOp.read (t : Thread) : SOp → SOpV
  | .alloc b s l k p => .alloc (t.reg b) (t.reg s) l k p
  | .finishRegion b r => .finishRegion (t.reg b) r
  | .give to b keep => .give (t.reg to) (t.reg b) keep
  | .acquire l r => .acquire l r
  | .release l => .release l
  | .send ch l q r v => .send ch l q r (t.reg v)
  | .ask q => .ask q
  | .recv q l v => .recv q l (t.reg v)
  | .switchDomain d => .switchDomain d
  | .erase b => .erase (t.reg b)
  | .persist b => .persist (t.reg b)
  | .clause h => .clause (t.reg h != 0)
  | .mark p => .mark p
  | .require p => .require p
  | .access l a => .access l a
  | .join r => .join (t.reg r)
  | .finish => .finish
  | .use q v => .use q (t.reg v)
  | .crypto k n p => .crypto (t.reg k) (t.reg n) p
  | .wrap k d => .wrap (t.reg k) (t.reg d)
  | .ctBegin => .ctBegin
  | .ctEnd => .ctEnd
  | .spin l => .spin l
  | .effect s => .effect s

/-- What the program declares, in S's terms: which threads are outside parties (devices emulated behind
    system calls), the domain each thread starts in, the label each channel may carry, the clearance of each
    outside party, memory limits per domain, the reach of each thread (channels and questions), the releases
    each thread may make on a channel, the protocol of each channel, the duration of a constant-time
    comparison, the budget of each domain in instructions, the hold limit of each lock in instructions, the
    recovery invariant over durable memory, the share of execution each domain is promised, whether the
    program is deterministic, the faults it masks (how many, and the point at which it detects one), and the
    system calls whose answers are uniformly random, the threads that end almost surely, the expected number
    of steps of a thread, the private system calls with their privacy factor, and the number of device sites. -/
structure SDecl where
  outside : Nat → Bool
  domain0 : Nat → Nat
  channel : Nat → Nat
  clearance : Nat → Nat
  memLimit : Nat → Option Nat
  reach : Nat → Option (List Nat × List Nat)
  release : Nat → Nat → Bool
  protocol : Nat → Option (List (Nat × Nat × Nat))
  ctDuration : Option Nat
  budget : Nat → Option Nat
  holdLimit : Nat → Option Nat
  recover : Bytes → Bool
  share : Nat → Option Nat
  deterministic : Bool
  faults : Option (Nat × Option Nat)
  random : Nat → Bool
  terminates : Nat → Bool
  expected : Nat → Option Nat
  privacy : Nat → Option (Nat × Nat)
  sites : Nat

/-- A compiled program on S. -/
structure SImage where
  code : Nat → Option SInstr
  ann : Nat → Option SOp
  decl : SDecl

/-- A run of an image: the steps taken from a state, each with the state before it. -/
inductive SRun (img : SImage) (os : Os) (hw : SHw) : SState → List (SState × SEv) → SState → Prop where
  | nil (s : SState) : SRun img os hw s [] s
  | cons {s s' s'' : SState} {e : SEv} {rest : List (SState × SEv)} :
      SStep img.code os hw s e s' → SRun img os hw s' rest s'' → SRun img os hw s ((s, e) :: rest) s''

/-- A trace: the steps of a run, each with the state before it. -/
abbrev STrace := List (SState × SEv)

/-- The thread of the step at `i`. -/
def STrace.thread (tr : STrace) (i : Nat) : Option Nat :=
  (tr[i]?).bind fun p => match p.2 with
    | .exec k _ => some k
    | .drain k _ => some k
    | .call k .. => some k
    | .flush k _ => some k
    | .crash => none
    | .fault .. => none

/-- The thread `k` as it was before the step at `i`. -/
def STrace.threadAt (tr : STrace) (i k : Nat) : Option Thread := (tr[i]?).bind fun p => p.1.threads k

/-- The marked operation of the step at `i`, with its operands. -/
def STrace.op (tr : STrace) (img : SImage) (i : Nat) : Option SOpV :=
  match tr[i]? with
  | some (s, .exec k rip) => (img.ann rip).bind fun o => (s.threads k).map fun t => o.read t
  | some (s, .call k ..) => (s.threads k).bind fun t => (img.ann t.rip).map fun o => o.read t
  | _ => none

/-- A memory access of the step at `i`: its thread, the address of its eight bytes, whether it writes, and
    whether it is a locked instruction. -/
structure SAccess where
  thread : Nat
  addr : Nat
  writes : Bool
  locked : Bool
  /-- The access is atomic: a locked instruction, or one the translation marks atomic. -/
  atomic : Bool

/-- Whether a mark makes an access atomic. -/
def isAtomic : Option SOp → Bool
  | some (.access _ a) => a
  | _ => false

/-- The memory access the step at `i` issues, if any. -/
def STrace.access (tr : STrace) (img : SImage) (i : Nat) : Option SAccess :=
  match tr[i]? with
  | some (s, .exec k rip) => (s.threads k).bind fun t => match img.code rip with
    | some (.load _ o) => some ⟨k, t.addr o, false, false, isAtomic (img.ann rip)⟩
    | some (.store o _) => some ⟨k, t.addr o, true, false, isAtomic (img.ann rip)⟩
    | some (.xchg o _) => some ⟨k, t.addr o, true, true, true⟩
    | some (.cmpxchg o _) => some ⟨k, t.addr o, true, true, true⟩
    | _ => none
  | _ => none

/-- The bytes `[a, a + 8)` and `[b, b + 8)` overlap. -/
def overlap8 (a b : Nat) : Prop := a < b + 8 ∧ b < a + 8

/-- The store at `d` that drained into memory covers the address `a`. -/
def STrace.drainsAt (tr : STrace) (d a : Nat) : Prop :=
  ∃ s k p, tr[d]? = some (s, .drain k p) ∧ p.addr ≤ a ∧ a < p.addr + p.bytes.length

/-- Synchronisation on S: a load or locked instruction reads bytes the last drained store before it wrote;
    two locked instructions on overlapping words are ordered as they ran; a spawning call comes before the
    steps of the thread it started; the exit of a thread comes before a join of it; every step comes before
    a later crash, and a crash before every later step. -/
def STrace.Sync (tr : STrace) (img : SImage) (i j : Nat) : Prop :=
  i < j ∧
  ((∃ acc, tr.access img j = some acc ∧ tr.drainsAt i acc.addr ∧
      ∀ m, i < m → m < j → ¬ tr.drainsAt m acc.addr) ∨
    (∃ a b, tr.access img i = some a ∧ tr.access img j = some b ∧ a.locked = true ∧ b.locked = true ∧
      overlap8 a.addr b.addr) ∨
    (∃ s k n args r ps t, tr[i]? = some (s, .call k n args r ps) ∧ (s.threads t).isNone ∧
      ((tr[i + 1]?).bind fun p => p.1.threads t).isSome ∧ tr.thread j = some t) ∨
    (∃ s k n args r ps t, tr[i]? = some (s, .call k n args r ps) ∧ tr.thread i = some t ∧
      ((tr[i + 1]?).bind fun p => p.1.threads t).map Thread.done = some true ∧ tr.op img j = some (.join t)) ∨
    (∃ s, tr[j]? = some (s, .crash)) ∨ (∃ s, tr[i]? = some (s, .crash)))

/-- Happens-before on S: program order of each thread and synchronisation, closed under transitivity. -/
inductive SHb (tr : STrace) (img : SImage) : Nat → Nat → Prop where
  | po {i j k : Nat} : i < j → tr.thread i = some k → tr.thread j = some k → SHb tr img i j
  | sync {i j : Nat} : tr.Sync img i j → SHb tr img i j
  | trans {i j k : Nat} : SHb tr img i j → SHb tr img j k → SHb tr img i k

end Gabbro.Core.S
