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

/-- The number of word `i` of private memory. -/
def Yard.word (y : Yard) (i : Nat) : Nat := y.base + i

/-- *spawn s c d* at address `a`: call 3 with the entry and, as the stack, the first byte of the private memory of the
    new context, which its first instructions take from `rsp`. The answer is the number of the thread, or `2 ^ 64 - 1`
    where the host starts none; `s` says which. -/
def spawnI (y : Yard) (s c a : Nat) : SCode :=
  plain [.movRI .rdi (y.entry c), .movRI .rsi (y.stack c), .movRI .rdx 0, .mfence, .movRI .rax 3, .syscall,
    .store (slotMem (y.kid c)) .rax, .movRI .rcx (2 ^ 64 - 1), .cmp .rax .rcx, .movRI .rax 0, .jcc .e (a + 12),
    .movRI .rax 1, putI s .rax]

/-- *join c*: call 11 with the number of the thread. -/
def joinI (y : Yard) (c : Nat) : SCode :=
  plain [.load .rdi (slotMem (y.kid c)), .movRI .rsi 0, .movRI .rdx 0, .movRI .rax 11] ++
    [(.syscall, some (.join (y.ctx c)))]

/-- *lock l r* at address `a`. The mark stands behind the look that found the node before at zero. -/
def lockI (y : Yard) (l r a : Nat) : SCode :=
  plain [.load .rsi (slotMem (y.node l)), .movRI .rax 1, .store ⟨.rsi, 0⟩ .rax, .movRI .rdi (8 * y.tail l),
    .xchg ⟨.rdi, 0⟩ .rsi, .store (slotMem (y.before l)) .rsi, .movRI .rax 0, .cmpxchg ⟨.rsi, 0⟩ .r8,
    .jcc .ne (a + 6)] ++ [(.movRI .rax 0, some (.acquire l r))]

/-- *unlock l*. -/
def unlockI (y : Yard) (l : Nat) : SCode :=
  plain [.load .rcx (slotMem (y.node l)), .load .rdx (slotMem (y.before l)), .store (slotMem (y.node l)) .rdx,
    .movRI .rax 0] ++ [(.xchg ⟨.rcx, 0⟩ .rax, some (.release l))]

/-- *stop* of a thread another one may wait for: a fence, then the call. -/
def endI (m : Option S.SOp) (a : Nat) : SCode := (.mfence, none) :: stopI m (a + 1)

/-- What the templates need of the first instructions of a context: the base of its private memory, and the zero. -/
def setI (y : Yard) : SCode := plain [.movRI .rbp (8 * y.base), .movRI .r8 0]

/-- The first context makes lock `l` ready with the free node `f`, and shares it. -/
def openI (y : Yard) (l f : Nat) : SCode :=
  plain [.movRI .rdi (8 * y.tail l), .movRI .rax (8 * f), .store ⟨.rdi, 0⟩ .rax, .movRI .rdi (8 * f), .movRI .rax 0,
    .store ⟨.rdi, 0⟩ .rax, .mfence]

/-- A thread keeps the address of its node `m` of lock `l`. -/
def homeI (y : Yard) (l m : Nat) : SCode := plain [.movRI .rax (8 * m), .store (slotMem (y.node l)) .rax]

/-- The first context makes the locks `ls` ready, each with its free node `f l`. -/
def opensI (y : Yard) (f : Nat → Nat) (ls : List Nat) : SCode := ls.flatMap fun l => openI y l (f l)

/-- A thread keeps the addresses of its nodes `m l` of the locks `ls`; one that takes none needs nothing
    before its first instructions. -/
def homesI (y : Yard) (m : Nat → Nat) : List Nat → SCode
  | [] => []
  | l :: ls => (.movRI .rbp (8 * y.base), none) :: (l :: ls).flatMap fun l => homeI y l (m l)

/-- The instructions of a line of the thin forms at address `a`; none where the line has no template yet. -/
def Extra.image (y : Yard) : Extra → Nat → Option SCode
  | .spawn s c _, a => some (spawnI y s c a)
  | .join c, _ => some (joinI y c)
  | .lock l r, a => some (lockI y l r a)
  | .unlock l, _ => some (unlockI y l)
  | _, _ => none

end Gabbro.Core.Lang.M0a
