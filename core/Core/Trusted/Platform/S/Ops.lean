module

public import Core.Trusted.Platform.S.Machine

/-
  The marks of an image of S: what an instruction realises of the language beyond what S shows itself, and
  the operation a mark names with its register operands read.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- What an instruction realises of the language, beyond what S shows itself; operands in registers are
    read when it runs. -/
inductive SOp where
  /-- The region `[base, base + size)` is handed to the thread, with a label, a kind and a purpose; its layout is read
  from the runtime size as eight-byte slots at every word offset. -/
  | alloc (base size : GReg) (label kind purpose : Nat)
  /-- The region at `base` ends: freed (`reuse`) or quarantined. -/
  | finishRegion (base : GReg) (reuse : Bool)
  /-- The thread gives the region at `base` to the context `to` names, keeping it (`keep`, a share) or not (a grant),
      with the right to write it or only to read it (`write`). -/
  | give (to base : GReg) (keep write : Bool)
  /-- The thread takes or releases a lock of the given rank. -/
  | acquire (lock rank : Nat)
  | release (lock : Nat)
  /-- The thread enters the domain `d`. -/
  | switchDomain (d : Nat)
  /-- A declared clause is checked: it holds when `holds` is not zero. -/
  | clause (holds : GReg)
  /-- The thread marks or requires a point. -/
  | mark (p : Nat)
  | require (p : Nat)
  /-- The thread waits for the end of the threads of the context `c` names. -/
  | join (c : GReg)
  /-- The memory access of this instruction is atomic. -/
  | atomic
  /-- The thread acts on the answer to `q` it holds in `val`. -/
  | use (q : Nat) (val : GReg)
  /-- A cryptographic operation with the key region at `key` and a nonce from the word at `nonce` (if any), for a
      purpose; a wrap of the key region into the word at `dest`. -/
  | crypto (key : GReg) (nonce : Option GReg) (purpose : Nat)
  | wrap (key dest : GReg)
  /-- A comparison of constant duration begins or ends. -/
  | ctBegin
  | ctEnd
  /-- The output system call is a declared release. -/
  | released
  /-- The thread keeps the region at `base` only to read it from now on (as A's `protect`):
      a thread on S holds regions by the trace-derived `HoldsWith`, so after this operation
      every thread of the acting context holds the region only to read it (`GivesWith` gives
      it read-only from here on), as the held list in A and `Holds` in B also read only. -/
  | protect (base : GReg)
  /-- The region at `base` ends for every thread that holds it (as A's `revoke`, which quarantines it). -/
  | revoke (base : GReg)
  /-- A plain access that other threads or parties outside the image also access: S's ideal run shows it. -/
  | shared
  /-- The private region at `base` ends (`privateKind`): memory of the image alone, no operation of the language. -/
  | finishPrivate (base : GReg)

/-- The kind an allocation mark gives to private memory of the image, where the compiler keeps values it has no
    register for: no cell of the language has it (`Goal.kindNum`), and the marks of A do not show it. -/
def privateKind : Nat := 3

/-- The operation with its operands read: register operands become words. -/
inductive SOpV where
  | alloc (base size label kind purpose : Nat) (layout : List (Nat × Nat))
  | finishRegion (base : Nat) (reuse : Bool)
  | give (to base : Nat) (keep write : Bool)
  | acquire (lock rank : Nat)
  | release (lock : Nat)
  | switchDomain (d : Nat)
  | clause (holds : Bool)
  | mark (p : Nat)
  | require (p : Nat)
  | join (c : Nat)
  | atomic
  | use (q val : Nat)
  | crypto (key : Nat) (nonce : Option Nat) (purpose : Nat)
  | wrap (key dest : Nat)
  | ctBegin
  | ctEnd
  | released
  | protect (base : Nat)
  | revoke (base : Nat)
  | shared
  | finishPrivate (base : Nat)
  deriving DecidableEq

/-- The layout of a region of `size` bytes on S is one eight-byte slot at every word offset inside it. -/
def layoutBytes (size : Nat) : List (Nat × Nat) := (List.range (size / 8)).map fun i => (8 * i, 8)

/-- Read the operands of an operation in a thread. -/
def SOp.read (t : Thread) : SOp → SOpV
  | .alloc b s l k p => .alloc (t.reg b) (t.reg s) l k p (layoutBytes (t.reg s))
  | .finishRegion b r => .finishRegion (t.reg b) r
  | .give to b keep w => .give (t.reg to) (t.reg b) keep w
  | .acquire l r => .acquire l r
  | .release l => .release l
  | .switchDomain d => .switchDomain d
  | .clause h => .clause (t.reg h != 0)
  | .mark p => .mark p
  | .require p => .require p
  | .join c => .join (t.reg c)
  | .atomic => .atomic
  | .use q v => .use q (t.reg v)
  | .crypto k n p => .crypto (t.reg k) (n.map t.reg) p
  | .wrap k d => .wrap (t.reg k) (t.reg d)
  | .ctBegin => .ctBegin
  | .ctEnd => .ctEnd
  | .released => .released
  | .protect b => .protect (t.reg b)
  | .revoke b => .revoke (t.reg b)
  | .shared => .shared
  | .finishPrivate b => .finishPrivate (t.reg b)

/-- The addresses the code goes on to after instruction `i` at address `rip` on every way that does not end
    there: a system call may end the thread (an exit, or a stop of the thread by itself, whose number the code
    may compute), so S counts every way through it as one that ends, as A's `.stop` (a branch with a system
    call in an arm has no join, and its label stays on the control for the rest of the start: stricter than A
    for calls that do not end, as S is meant to be). -/
def SInstr.succs (rip : Nat) : SInstr → List Nat
  | .jmp t => [t]
  | .jcc _ t => [t, rip + 1]
  | .syscall => []
  | _ => [rip + 1]

/-- The successors closure on S counts (unlike `SInstr.succs` for joins, where a system call may end
    the path): jump and conditional targets, fall-through, and the return after a system call. -/
def SInstr.succsClosed (rip : Nat) : SInstr → List Nat
  | .jmp t => [t]
  | .jcc _ t => [t, rip + 1]
  | _ => [rip + 1]

/-- A code table is closed on S, as `Code.Closed` on A: every present instruction is encodable, and
    every successor it may continue at (jump or conditional target, fall-through, the return after a
    system call) holds an encodable code word. Running past the code end traps on S (`SStep.udTrap`)
    where a real CPU decodes the following bytes; the goal requires closure of every accepted
    program's S image (not a premise). Spawn entries are chosen at run time (`OsOk.spawns`): a spawn
    to an address without code reaches `udTrap`, which `MemSafe` forbids, so no accepted program's
    real run executes bytes outside the image, even where closure does not name the entry. -/
def codeClosed (code : Nat → Option SInstr) : Prop :=
  ∀ pc i, code pc = some i → i.encodable = true ∧
    ∀ t ∈ i.succsClosed pc, ∃ j, code t = some j ∧ j.encodable = true


/-- Every way on from address `rip` in the code comes to address `j` before it ends (as A's `AllReach`). -/
inductive SAllReach (code : Nat → Option SInstr) (j : Nat) : Nat → Prop where
  | here : SAllReach code j j
  | step {rip : Nat} {i : SInstr} : rip ≠ j → code rip = some i → i.succs rip ≠ [] →
      (∀ q ∈ i.succs rip, SAllReach code j q) → SAllReach code j rip

/-- Address `j` joins the conditional jump at `b`: every way on from it comes to `j`. -/
def SJoins (code : Nat → Option SInstr) (b j : Nat) : Prop :=
  j ≠ b ∧ ∃ i, code b = some i ∧ ∀ q ∈ i.succs b, SAllReach code j q

open Classical in
/-- The nearest join of the conditional jump at `b`, as A's `Code.joinAt`, if it has one. -/
noncomputable def sJoinAt (code : Nat → Option SInstr) (b : Nat) : Option Nat :=
  if h : ∃ j, SJoins code b j ∧ ∀ j', SJoins code b j' → SAllReach code j' j then some (Classical.choose h)
  else none

end Gabbro.Core.S
