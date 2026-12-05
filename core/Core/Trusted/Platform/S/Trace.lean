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
  /-- The thread sends the word in `val` on a channel with the label of its data, as a declared release or not. -/
  | send (ch label : Nat) (released : Bool) (val : GReg)
  /-- The thread asks the question `q`, or receives an answer to it in `val`. -/
  | ask (q : Nat)
  | recv (q : Nat) (val : GReg)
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

/-- The operation with its operands read: register operands become words. -/
inductive SOpV where
  | alloc (base size label kind purpose : Nat)
  | finishRegion (base : Nat) (reuse : Bool)
  | give (to base : Nat) (keep : Bool)
  | acquire (lock rank : Nat)
  | release (lock : Nat)
  | send (ch label : Nat) (released : Bool) (val : Nat)
  | ask (q : Nat)
  | recv (q val : Nat)
  | switchDomain (d : Nat)
  | erase (base : Nat)
  | persist (base : Nat)
  | clause (holds : Bool)
  | mark (p : Nat)
  | require (p : Nat)
  | access (label : Nat) (atomic : Bool)
  | join (t : Nat)
  | finish

/-- Read the operands of an operation in a thread. -/
def SOp.read (t : Thread) : SOp → SOpV
  | .alloc b s l k p => .alloc (t.reg b) (t.reg s) l k p
  | .finishRegion b r => .finishRegion (t.reg b) r
  | .give to b keep => .give (t.reg to) (t.reg b) keep
  | .acquire l r => .acquire l r
  | .release l => .release l
  | .send ch l r v => .send ch l r (t.reg v)
  | .ask q => .ask q
  | .recv q v => .recv q (t.reg v)
  | .switchDomain d => .switchDomain d
  | .erase b => .erase (t.reg b)
  | .persist b => .persist (t.reg b)
  | .clause h => .clause (t.reg h != 0)
  | .mark p => .mark p
  | .require p => .require p
  | .access l a => .access l a
  | .join r => .join (t.reg r)
  | .finish => .finish

/-- What the program declares, in S's terms: which threads are outside parties (devices emulated behind
    system calls), the domain each thread starts in, the label each channel may carry, the clearance of each
    outside party, memory limits per domain and the rank order of locks. -/
structure SDecl where
  outside : Nat → Bool
  domain0 : Nat → Nat
  channel : Nat → Nat
  clearance : Nat → Nat
  memLimit : Nat → Option Nat

/-- A compiled program on S. -/
structure SImage where
  code : Nat → Option SInstr
  ann : Nat → Option SOp
  decl : SDecl

/-- A run of an image: the steps taken from a state, each with the state before it. -/
inductive SRun (img : SImage) (os : Os) : SState → List (SState × SEv) → SState → Prop where
  | nil (s : SState) : SRun img os s [] s
  | cons {s s' s'' : SState} {e : SEv} {rest : List (SState × SEv)} :
      SStep img.code os s e s' → SRun img os s' rest s'' → SRun img os s ((s, e) :: rest) s''

/-- A trace: the steps of a run, each with the state before it. -/
abbrev STrace := List (SState × SEv)

/-- The thread of the step at `i`. -/
def STrace.thread (tr : STrace) (i : Nat) : Option Nat :=
  (tr[i]?).map fun p => match p.2 with
    | .exec k _ => k
    | .drain k _ => k
    | .call k .. => k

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
    steps of the thread it started; the exit of a thread comes before a join of it. -/
def STrace.Sync (tr : STrace) (img : SImage) (i j : Nat) : Prop :=
  i < j ∧
  ((∃ acc, tr.access img j = some acc ∧ tr.drainsAt i acc.addr ∧
      ∀ m, i < m → m < j → ¬ tr.drainsAt m acc.addr) ∨
    (∃ a b, tr.access img i = some a ∧ tr.access img j = some b ∧ a.locked = true ∧ b.locked = true ∧
      overlap8 a.addr b.addr) ∨
    (∃ s k n args r ps t, tr[i]? = some (s, .call k n args r ps) ∧ (s.threads t).isNone ∧
      ((tr[i + 1]?).bind fun p => p.1.threads t).isSome ∧ tr.thread j = some t) ∨
    (∃ s k n args r ps t, tr[i]? = some (s, .call k n args r ps) ∧ tr.thread i = some t ∧
      ((tr[i + 1]?).bind fun p => p.1.threads t).map Thread.done = some true ∧ tr.op img j = some (.join t)))

/-- Happens-before on S: program order of each thread and synchronisation, closed under transitivity. -/
inductive SHb (tr : STrace) (img : SImage) : Nat → Nat → Prop where
  | po {i j k : Nat} : i < j → tr.thread i = some k → tr.thread j = some k → SHb tr img i j
  | sync {i j : Nat} : tr.Sync img i j → SHb tr img i j
  | trans {i j k : Nat} : SHb tr img i j → SHb tr img j k → SHb tr img i k

end Gabbro.Core.S
