module

public import Core.Lang.M0a.Image.Parts

/-
  The instructions of machine S for the lines of several contexts: start, wait, lock and unlock, and the end of a thread
  that another one may wait for.

  A thread that starts another or ends has an empty buffer: a fence stands before the call. What it wrote before is
  then seen by the thread it starts, and by the one that waits for its end.

  Locks. A lock is a queue. Its tail is one word; each thread has one node for each lock, a word of its own, whose
  address it keeps in private memory. To enter it writes one into its node, exchanges the tail with it, and waits until
  the node before holds zero; to leave it writes zero into its own node with a locked exchange, and goes on with the
  node before. No register of the text changes: `rax`, `rcx`, `rdx`, `rsi`, `rdi` are free between two forms, and `r8`
  is zero.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

/-- What the templates know of the program around a line of one context. A context is named by the register of the text
    that holds its number. -/
structure Yard where
  /-- The first word of the private memory of this context, which `rbp` holds. -/
  base : Nat
  /-- The number of the context register `c` names, and the address its code begins at. -/
  ctx : Nat → Nat
  entry : Nat → Nat
  /-- The first byte of its private memory. -/
  stack : Nat → Nat
  /-- The word of private memory for the number of the thread it runs in. -/
  kid : Nat → Nat
  /-- The word of the tail of lock `l`. -/
  tail : Nat → Nat
  /-- The words of private memory for the addresses of the thread's own node of lock `l`, and of the node before it. -/
  node : Nat → Nat
  before : Nat → Nat
  /-- The word register `a` of the text names where it is the handle of a lock: the place of what the lock guards. Its
      address is known here, so no register of the text holds it. -/
  cell : Nat → Option Nat
  /-- The word behind the first one of private memory that is the node of lock `l` the thread begins with. -/
  first : Nat → Nat

/-- The number of word `i` of private memory. -/
def Yard.word (y : Yard) (i : Nat) : Nat := y.base + i

/-- *spawn s c d* at address `a`: call 3 with the entry and, as the stack, the first byte of the private memory of the
    new context, which its first instructions take from `rsp`. The answer is the number of the thread, or `2 ^ 64 - 1`
    where the host starts none; `s` says which. -/
def spawnI (y : Yard) (s c a : Nat) : SCode :=
  plain [.movRI .rdi (y.entry c), .movRI .rsi (y.stack c), .movRI .rdx 0, .mfence, .movRI .rax 3, .syscall,
    .store (slotMem (y.kid c)) .rax, .movRI .rcx (2 ^ 64 - 1), .cmp .rax .rcx, .movRI .rax 0, .jcc .e (a + 12),
    .movRI .rax 1, putI s .rax]

/-- *join c*: call 11 with the number of the thread. The mark finds the number of the context in `rcx`. -/
def joinI (y : Yard) (c : Nat) : SCode :=
  plain [.load .rdi (slotMem (y.kid c)), .movRI .rsi 0, .movRI .rdx 0, .movRI .rcx (y.ctx c),
    .movRI .rax 11] ++ [(.syscall, some (.join .rcx))]

/-- *lock l r* at address `a`. The mark stands behind the look that found the node before at zero. -/
def lockI (y : Yard) (l r a : Nat) : SCode :=
  plain [.load .rsi (slotMem (y.node l)), .movRI .rax 1, .store ⟨.rsi, 0⟩ .rax, .movRI .rdi (8 * y.tail l),
    .locked .xchg ⟨.rdi, 0⟩ .rsi, .store (slotMem (y.before l)) .rsi, .movRI .rax 0, .locked .cmpxchg ⟨.rsi, 0⟩ .r8,
    .jcc .ne (a + 6)] ++ [(.movRI .rax 0, some (.acquire l r))]

/-- *unlock l*. -/
def unlockI (y : Yard) (l : Nat) : SCode :=
  plain [.load .rcx (slotMem (y.node l)), .load .rdx (slotMem (y.before l)), .store (slotMem (y.node l)) .rdx,
    .movRI .rax 0] ++ [(.locked .xchg ⟨.rcx, 0⟩ .rax, some (.release l))]

/-- *stop* of a thread another one may wait for: a fence, then the call. -/
def endI (m : Option S.SOp) (a : Nat) : SCode := (.mfence, none) :: stopI m (a + 1)

/-- What the templates need of the first instructions of a context: the base of its private memory, and the zero. -/
def setI (y : Yard) : SCode := plain [.movRI .rbp (8 * y.base), .movRI .r8 0]

/-- The first context makes lock `l` ready with the free node `f`. -/
def openI (y : Yard) (l f : Nat) : SCode :=
  plain [.movRI .rdi (8 * y.tail l), .movRI .rax (8 * f), .store ⟨.rdi, 0⟩ .rax, .movRI .rdi (8 * f), .movRI .rax 0,
    .store ⟨.rdi, 0⟩ .rax]

/-- A thread keeps the address of the node of lock `l` it begins with, which it finds from its private memory. -/
def homeI (y : Yard) (l : Nat) : SCode :=
  plain [.movRI .rax (8 * y.first l), .alu .add .rax .rbp, .store (slotMem (y.node l)) .rax]

/-- The first context makes the locks `ls` ready, each with its free node `f l`, and shares them: one fence for all. -/
def opensI (y : Yard) (f : Nat → Nat) : List Nat → SCode
  | [] => []
  | l :: ls => ((l :: ls).flatMap fun l => openI y l (f l)) ++ [(.mfence, none)]

/-- A thread, whose private memory `i` puts into `rbp`, keeps the addresses of the nodes of the locks `ls` it begins
    with; one that takes none needs nothing before its first instructions. -/
def homesI (i : S.SInstr) (y : Yard) : List Nat → SCode
  | [] => []
  | l :: ls => (i, none) :: (l :: ls).flatMap (homeI y)

/-- *load x a i* where `a` is the handle of a lock with the place `c`. -/
def loadAt (x c : Nat) : SCode := plain [.movRI .rax (8 * c), .load .rax ⟨.rax, 0⟩, putI x .rax]

/-- *store a i v* where `a` is the handle of a lock with the place `c`. -/
def storeAt (c v : Nat) : SCode := plain [.movRI .rax (8 * c), getI .rcx v, .store ⟨.rax, 0⟩ .rcx]

/-- *allocL a s* where the lock of `a` has the place `c`, which is always there: it becomes zero, and `s` says yes. -/
def placeI (c s : Nat) : SCode :=
  plain [.movRI .rax (8 * c), .movRI .rcx 0, .store ⟨.rax, 0⟩ .rcx, .movRI .rax 1, putI s .rax]

/-- *load x a i*, by whether `a` is the handle of a lock. -/
def loadBy (x a i : Nat) : Option Nat → SCode
  | none => loadI x a i
  | some c => loadAt x c

/-- *store a i v*, likewise. -/
def storeBy (a i v : Nat) : Option Nat → SCode
  | none => storeI a i v
  | some c => storeAt c v

/-- *free a*, whose size register `n` holds; the place of a lock stays where it is, so there it has no instruction. -/
def freeBy (a n : Nat) : Option Nat → SCode
  | none => freeI a n
  | some _ => []

/-- The instructions of a line of the thin forms at address `a`; none where the line has no template yet. -/
def Extra.image (y : Yard) : Extra → Nat → Option SCode
  | .spawn s c _, a => some (spawnI y s c a)
  | .join c, _ => some (joinI y c)
  | .lock l r, a => some (lockI y l r a)
  | .unlock l, _ => some (unlockI y l)
  | .allocL a s _ _ _ _, _ => (y.cell a).map (placeI · s)
  | _, _ => none

end Gabbro.Core.Lang.M0a
