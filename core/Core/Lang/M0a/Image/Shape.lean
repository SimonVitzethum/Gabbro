module

public import Core.Lang.M0a.Image.Threads

/-
  The instructions of machine S for the trees of the core text. A program of one context has its tree alone
  (`KCode.fullImage`). In a program of several, context `0` knows from its own lines where the others begin and where
  their private memories lie (`KCode.yard`), and each other one finds its private memory on its stack pointer
  (`KCode.workerImage`): its first instructions take it from there, and nothing else uses `rsp`. The host never writes
  below it either: no signal runs a handler on a stack (row 22).

  Private memory. The first region begins at `2 ^ 32`: the words of the locks, three for each, which have a fixed place
  because every context names them; then the words of context `0`, in whole pages. Behind it each other context has
  `workerWords` words, whatever it needs of them, because the code that starts it does not see its lines. A context has
  behind its registers two words for each lock and behind these a first node for each. Context `0` makes the place of
  every lock, so its lines name every number of one that the lines of another name.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core

/-- What the end of a context is: the mark of the end of its private memory, and what its lines know of the other
    contexts, if the program has any. -/
structure Around where
  mark : Option S.SOp
  yard : Option Yard

/-- The last instructions of a context: where another may wait for it, a fence stands before the call. -/
def Around.stop (m : Around) : Nat → SCode := match m.yard with
  | none => stopI m.mark
  | some _ => endI m.mark

/-- A line of the thin forms at address `l`: the lines for the order of start have no instruction. -/
def Around.more (m : Around) (x : Extra) (l : Nat) : SCode := match m.yard with
  | none => []
  | some y => (x.image y l).getD []

/-- The word register `a` names where it is the handle of a lock. -/
def Around.cell (m : Around) (a : Nat) : Option Nat := m.yard.bind (·.cell a)

/-- An instruction line at address `l`, by the rule of its form. `size a` is the register of the size of the cell in
    register `a`. -/
def Atom.image (size : Nat → Nat) (m : Around) : Atom → Nat → SCode
  | .load x a i, _ => loadBy x a i (m.cell a)
  | .store a i v, _ => storeBy a i v (m.cell a)
  | .allocS a s w, l => allocI a s w l
  | .free a, _ => freeBy a (size a) (m.cell a)
  | .send z v c, _ => sendI z v c
  | .ask _, _ => []
  | .take m' p, _ => takeI m' p
  | .present h _, _ => presentI h
  | .payload x m', _ => payloadI x m'
  | .assert r, _ => assertI r
  | .stop, l => m.stop l
  | .more x _, l => m.more x l

/-- Go to `t` where register `r` of the text is zero. -/
def testI (r t : Nat) : SCode := plain [getI .rax r, .cmp .rax .r8, .jcc .e t]

/-- The instructions of a tree whose first one is at address `l`. -/
def KCode.image (size : Nat → Nat) (m : Around) (tmp : Nat) : KCode → Nat → SCode
  | .done, _ => []
  | .set r e k, l =>
    let c := plain (e.evalI tmp ++ [putI r .rax])
    c ++ k.image size m tmp (l + c.length)
  | .atom a k, l =>
    let c := a.image size m l
    c ++ k.image size m tmp (l + c.length)
  | .cond r t k, l =>
    let c := t.image size m tmp (l + 3)
    testI r (l + 3 + c.length) ++ c ++ k.image size m tmp (l + 3 + c.length)
  | .alt r t e k, l =>
    let c := t.image size m tmp (l + 3)
    let j := l + 3 + c.length + 1
    let d := e.image size m tmp j
    testI r j ++ c ++ plain [.jmp (j + d.length)] ++ d ++ k.image size m tmp (j + d.length)
  | .loop r b k, l =>
    let c := b.image size m tmp (l + 3)
    let j := l + 3 + c.length + 1
    testI r j ++ c ++ plain [.jmp l] ++ k.image size m tmp j

/-- The register of the size of the cell in register `a`: that of the allocation that made it. -/
def KCode.sizeReg (k : KCode) (a : Nat) : Nat :=
  (k.lines.findSome? fun | .atom (.allocS a' _ w) => if a' = a then some w else none | _ => none).getD 0

/-- The number of registers of the text. -/
def KCode.regCount (k : KCode) : Nat := k.regs.foldl (fun m r => max m (r + 1)) 0

/-- The first word of private memory for the left sides of expressions. -/
def KCode.tmp (k : KCode) : Nat := k.regCount - cellRegs

/-- The number of words of private memory. -/
def KCode.slots (k : KCode) : Nat := k.tmp + k.depth

/-- The first instructions of every start: they write every register and the flags before anything reads them, then
    mark private memory of `n` words, whose base `i` puts into `rbp`. -/
def prologueAt (i : S.SInstr) (n : Nat) : SCode :=
  plain [.movRI .rax 0, .movRI .rcx (S.word (8 * n)), .movRI .rdx 0, .movRI .rbx 0, i, .movRI .rsp 0,
    .movRI .rsi 0, .movRI .rdi 0, .movRI .r8 0, .movRI .r9 0, .movRI .r10 0, .movRI .r11 0, .movRI .r12 0,
    .movRI .r13 0, .movRI .r14 0, .movRI .r15 0, .cmp .rax .rax] ++
  if n = 0 then [] else [(.movRI .rax 0, some (.alloc .rbp .rcx 0 S.privateKind 0))]

/-- Those of context `0`, whose private memory has a fixed place. -/
def prologue (n : Nat) : SCode := prologueAt (.movRI .rbp ownBase) n

/-- The end of `n` words of private memory in a program of one context. -/
def ownEnd (n : Nat) : Around := ⟨if n = 0 then none else some (.finishPrivate .rbp), none⟩

/-- The instructions of a whole code tree of a program of one context. -/
def KCode.fullImage (k : KCode) : SCode :=
  prologue k.slots ++ k.image k.sizeReg (ownEnd k.slots) k.tmp (prologue k.slots).length

/-- The number a line puts into register `c`: that of a context, where a start names it. -/
def KCode.litOf (k : KCode) (c : Nat) : Nat :=
  (k.lines.findSome? fun | .set r (.lit v) => if r = c then some v else none | _ => none).getD 0

/-- The registers that name a context where a line starts one or waits for one. -/
def KCode.names (k : KCode) : List Nat :=
  k.lines.flatMap fun
    | .atom (.more (.spawn _ c _) _) => [c]
    | .atom (.more (.join c) _) => [c]
    | _ => []

/-- The line leaves register `r`, or puts the number `v` into it. -/
def KLine.fixes (r v : Nat) : KLine → Bool
  | .set x e => x != r || e == .lit v
  | .atom a => !a.writes.contains r
  | _ => true

/-- No line puts anything but its number into a register that names a context: so the number a start or a wait finds is
    known where the code is made. -/
def KCode.fixed (k : KCode) : Bool := k.names.all fun r => k.lines.all (KLine.fixes r (k.litOf r))

/-- The contexts the lines start, in the order of the text. -/
def KCode.starts (k : KCode) : List Nat :=
  k.lines.filterMap fun | .atom (.more (.spawn _ c _) _) => some (k.litOf c) | _ => none

/-- Every context a line starts or waits for is one the lines start. -/
def KCode.known (k : KCode) : Bool := k.names.all fun r => k.starts.contains (k.litOf r)

/-- The words of private memory of a context: those of its registers, and one for the number of the thread of each
    context it starts. -/
def KCode.words (k : KCode) : Nat := k.slots + k.starts.length

/-- The number of the lock a line takes. -/
def KLine.latch : KLine → Option Nat
  | .atom (.more (.lock l _) _) => some l
  | _ => none

/-- The locks the lines take. -/
def KCode.latched (k : KCode) : List Nat := k.lines.filterMap KLine.latch

/-- The first number behind those of the locks the lines take. -/
def KCode.latchEnd (k : KCode) : Nat := k.latched.foldl (fun m l => max m (l + 1)) 0

/-- The locks the lines take, each once. -/
def KCode.takes (k : KCode) : List Nat := (List.range k.latchEnd).filter k.latched.contains

/-- The words of private memory of a context no other one reads: two for each lock come on top. -/
def KCode.marked (k : KCode) : Nat := k.words + 2 * k.latchEnd

/-- The words a context has when it begins: a node for each lock comes on top. -/
def KCode.filled (k : KCode) : Nat := k.marked + k.latchEnd

/-- The words of the locks and of context `0`. -/
def KCode.room (k : KCode) : Nat := 3 * k.latchEnd + k.filled

/-- The word of the tail of lock `l`; the node that is free when it is opened and the place of what it guards follow. -/
def lockWord (l : Nat) : Nat := ownBase / 8 + 3 * l

/-- The place of context `n` among those the lines start: their numbers follow each other. -/
def KCode.place (k : KCode) (n : Nat) : Nat := n - k.starts.headD 0

/-- `n` words in whole pages, as bytes. -/
def pageBytes (n : Nat) : Nat := (8 * n + 4095) / 4096 * 4096

/-- The words of private memory every context has that another one starts. -/
def workerWords : Nat := 2 ^ 12

/-- The instructions every context has room for that another one starts. -/
def workerRoom : Nat := 2 ^ 12

/-- What the lines of context `0` know of the others, where its own code has `own` instructions. -/
def KCode.yardAt (k : KCode) (own : Nat) : Yard where
  base := lockWord k.latchEnd
  ctx := k.litOf
  entry c := own + workerRoom * k.place (k.litOf c)
  stack c := ownBase + pageBytes k.room + 8 * workerWords * k.place (k.litOf c)
  kid c := k.slots + k.place (k.litOf c)
  tail l := lockWord l
  node l := k.words + 2 * l
  before l := k.words + 2 * l + 1
  cell a := if 0 < a ∧ a < k.latchEnd then some (lockWord a + 2) else none
  first l := k.marked + l

/-- The first instructions of a context, whose private memory `i` puts into `rbp`: it finds the nodes it begins with. -/
def KCode.enter (k : KCode) (i : S.SInstr) (y : Yard) : SCode := homesI i y k.takes ++ prologueAt i k.marked

/-- Those of context `0`, which makes the locks ready before. -/
def KCode.lead (k : KCode) (y : Yard) : SCode :=
  opensI y (lockWord · + 1) (List.range k.latchEnd) ++ k.enter (.movRI .rbp (8 * y.base)) y

/-- The instructions of context `0` of a program of several, if its lines know `y`. -/
def KCode.mainWith (k : KCode) (y : Yard) : SCode :=
  k.lead y ++ k.image k.sizeReg ⟨(ownEnd k.marked).mark, some y⟩ k.tmp (k.lead y).length

/-- What the lines of context `0` know of the others: the length of its own code does not hang on it. -/
def KCode.yard (k : KCode) : Yard := k.yardAt (k.mainWith (k.yardAt 0)).length

/-- The instructions of context `0` of a program of several. -/
def KCode.mainImage (k : KCode) : SCode := k.mainWith k.yard

/-- The instructions of a context another one starts, before they are filled up. -/
def KCode.workerCode (k : KCode) : SCode :=
  k.enter (.movRR .rbp .rsp) (k.yardAt 0) ++ k.image k.sizeReg ⟨(ownEnd k.marked).mark, some (k.yardAt 0)⟩ k.tmp
    (k.enter (.movRR .rbp .rsp) (k.yardAt 0)).length

/-- The code `c` filled up to `workerRoom` with instructions no run reaches. -/
def padded (c : SCode) : SCode := c ++ plain (List.replicate (workerRoom - c.length) (.movRI .rax 0))

/-- The instructions of a context another one starts. -/
def KCode.workerImage (k : KCode) : SCode := padded k.workerCode

/-- The code of a context another one starts keeps the room and the private memory it has. -/
def KCode.fitsWorker (k : KCode) : Bool :=
  decide (k.workerCode.length ≤ workerRoom) && decide (k.filled ≤ workerWords)

/-- The program has one context and no lock. -/
def KCode.alone (k : KCode) : Bool := k.starts.isEmpty && k.latchEnd == 0

end Gabbro.Core.Lang.M0a
