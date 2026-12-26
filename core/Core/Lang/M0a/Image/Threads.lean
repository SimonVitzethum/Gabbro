module

public import Core.Lang.M0a.Image.Parts

/-
  The instructions of machine S for the lines of several contexts: start, wait, lock and unlock, and the end of a thread
  that another one may wait for.

  A thread that starts another or ends has an empty buffer: a fence stands before the call. What it wrote before is
  then seen by the thread it starts, and by the one that waits for its end.

  Locks. A lock is a queue of numbers, in two words: the number the next thread gets, and the number the lock serves. To
  enter, a thread adds one to the first word and gets its number; then it looks at the second until that one is served.
  To leave, it adds one to the second. A look is a comparison with the thread's own number that writes the same number
  back where they are equal, so it changes nothing. Both words are zero at the start, so a lock needs nothing before its
  first use. No register of the text changes: `rax`, `rcx`, `rdx`, `rsi`, `rdi` are free between two forms, and `r8` is
  zero.

  The place of a lock is a word other contexts use too, so each access to it has the mark of a shared one. Its room
  begins and ends with a mark, and a mark hands it to another context: these marks stand on an instruction that puts a
  zero into a free register and does nothing else.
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
  /-- The words of lock `l`: the number the next thread gets, and the number it serves. -/
  next : Nat → Nat
  turn : Nat → Nat
  /-- The word register `a` of the text names where it is the handle of a lock: the place of what the lock guards. Its
      address is known here, so no register of the text holds it. -/
  cell : Nat → Option Nat
  /-- The word of the place of lock `a`. It is the one `cell` tells, but every number has one here, so that the line
      that hands a place on needs no answer whether there is one. -/
  home : Nat → Nat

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

/-- *lock l r* at address `a`. The mark stands behind the look that found the thread's number served. -/
def lockI (y : Yard) (l r a : Nat) : SCode :=
  plain [.movRI .rdi (8 * y.next l), .movRI .rsi 1, .locked .xadd ⟨.rdi, 0⟩ .rsi, .movRI .rdi (8 * y.turn l),
    .movRR .rax .rsi, .locked .cmpxchg ⟨.rdi, 0⟩ .rsi, .jcc .ne (a + 4)] ++ [(.movRI .rax 0, some (.acquire l r))]

/-- *unlock l*. -/
def unlockI (y : Yard) (l : Nat) : SCode :=
  plain [.movRI .rcx (8 * y.turn l), .movRI .rax 1] ++ [(.locked .xadd ⟨.rcx, 0⟩ .rax, some (.release l))]

/-- *stop* of a thread another one may wait for: a fence, then the call. -/
def endI (m : Option S.SOp) (a : Nat) : SCode := (.mfence, none) :: stopI m (a + 1)

/-- What the templates need of the first instructions of a context: the base of its private memory, and the zero. -/
def setI (y : Yard) : SCode := plain [.movRI .rbp (8 * y.base), .movRI .r8 0]

/-- *load x a i* where `a` is the handle of a lock with the place `c`. -/
def loadAt (x c : Nat) : SCode :=
  [(.movRI .rax (8 * c), none), (.load .rax ⟨.rax, 0⟩, some .shared), (putI x .rax, none)]

/-- *store a i v* where `a` is the handle of a lock with the place `c`. -/
def storeAt (c v : Nat) : SCode :=
  [(.movRI .rax (8 * c), none), (getI .rcx v, none), (.store ⟨.rax, 0⟩ .rcx, some .shared)]

/-- *allocL a s* at address `l`, where the lock of `a` has the place `c`. The address is there from the start, the
    memory behind it need not be: the host is asked for the word before its first use. Where it says `committed` the
    memory of the range is there for as long as the program runs, so that no later access to it can fail for want of
    memory; then the room begins, the word becomes zero, and `s` says yes. With any other answer there is no room, and
    `s` says no. The number, the arguments and the zero the answer is compared with stand in the text. -/
def placeI (c s a l : Nat) : SCode :=
  plain (commitI c 1 ++
      [.cmp .rax .r8, .movRI .rax committed, .jcc .ne (l + 13), .movRI .rax (8 * c), .movRI .rcx 8]) ++
    (.movRI .rdx 0, some (.alloc .rax .rcx 0 0 a)) :: (.store ⟨.rax, 0⟩ .rdx, some .shared) ::
    plain [.movRI .rax 1, putI s .rax]

/-- *load x a i*, by whether `a` is the handle of a lock. -/
def loadBy (x a i : Nat) : Option Nat → SCode
  | none => loadI x a i
  | some c => loadAt x c

/-- *store a i v*, likewise. -/
def storeBy (a i v : Nat) : Option Nat → SCode
  | none => storeI a i v
  | some c => storeAt c v

/-- *free a*, whose size register `n` holds; the place of a lock stays where it is, so there only its room ends. -/
def freeBy (a n : Nat) : Option Nat → SCode
  | none => freeI a n
  | some c => [(.movRI .rax (8 * c), none), (.movRI .rdx 0, some (.finishRegion .rax true))]

/-- *share a c* and *grant a c*: the place of lock `a` goes to the context register `c` names, which this one shares it
    with (`keep`) or gives it to. -/
def handI (y : Yard) (a c : Nat) (keep : Bool) : SCode :=
  [(getI .rcx c, none), (.movRI .rax (8 * y.home a), none), (.movRI .rdx 0, some (.give .rcx .rax keep true))]

/-- The instructions of a line of the thin forms at address `a`; none where the line has no template yet. A context has
    the handles it was given from its start, so *pick* does nothing here. -/
def Extra.image (y : Yard) : Extra → Nat → Option SCode
  | .spawn s c _, a => some (spawnI y s c a)
  | .join c, _ => some (joinI y c)
  | .lock l r, a => some (lockI y l r a)
  | .unlock l, _ => some (unlockI y l)
  | .allocL a s _ _ _ _, l => (y.cell a).map (placeI · s a l)
  | .mark n, _ => some [(.movRI .rax 0, some (.mark n))]
  | .require n, _ => some [(.movRI .rax 0, some (.require n))]
  | .share a c, _ => some (handI y a c true)
  | .grant a c, _ => some (handI y a c false)
  | .pick _ _, _ => some []
  | _, _ => none

end Gabbro.Core.Lang.M0a
