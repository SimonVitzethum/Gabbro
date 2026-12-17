module

public import Core.Trusted.Proofs.K3.M1.PBig.Big
public import Core.Trusted.Goal.LegsS

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The S template of `p_big` (assignment K3-W4): a segmentwise mirror of the body of `p_big`
  (`M1/Big.lean`). Register discipline: the number registers of `p_big` live in the registers a
  system call keeps and the staging below never writes (`r0` in `.rbx`, `r1` in `.rbp`, `r2` in
  `.r12`, `r3` in `.r13`, `r4` in `.r14`, `r5` in `.r15`, `r6` in `.r9`, `r7` in `.r10`; `r6` and
  `r7` are dead at every call except the output call of the `Released` segment, whose staging
  avoids `.r9`). `.rax`, `.rcx`, `.rdx`, `.rsi`, `.rdi`, `.r8` and `.r11` are scratch and call
  staging; `.rsp` is never written. A handle register holds the byte base a mapping call answered
  (or `0` on the failure path below), never an A base.

  Every allocation segment first maps 4096 bytes by call `2`. The host may refuse (any word that
  is no mapped range), so the instructions after the call are guarded (`bigGuard`): the memory
  operations of the segment run only when the answer is a 4 KiB-aligned address in `[2^32, 2^47)`
  with room for the range, exactly when the generic contract maps it. On the failure path the
  segment emits the same marks in the same order as A (no allocation mark, matching A's
  `allocFail`; the atomic mark of a store as a plain move, load destinations at the values A reads
  there) and no memory access, so `MemSafe` sees no access outside a mapped region and the marks
  match A. The handle register is set to `0` there, as A's handle becomes `noCap` on a failed
  allocation. The allocation mark sits on the move that copies the result into the handle register
  and reads the size from `.rdi` (4096 bytes, i.e. the 512 words of A): its value does not carry
  the base.

  Segment templates take their start address `off` because their guard jumps are absolute in the
  one form `p_big`; lengths do not depend on `off`.
-/

/-- The map-result guard: at the answer in `.rax`, jump to `fail` unless it is 4 KiB-aligned,
    at least `2^32` and at most `2^47 - 4096`. Ten instructions. -/
def bigGuard (fail : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRR .r11 .rax, none), (S.SInstr.movRI .rcx 4095, none),
   (S.SInstr.alu .and .r11 .rcx, none), (S.SInstr.jcc .ne fail, none),
   (S.SInstr.movRI .rcx 4294967296, none), (S.SInstr.cmp .rax .rcx, none),
   (S.SInstr.jcc .b fail, none), (S.SInstr.movRI .rcx 140737488351232, none),
   (S.SInstr.cmp .rcx .rax, none), (S.SInstr.jcc .b fail, none)]

theorem bigGuard_length (fail : Nat) : (bigGuard fail).length = 10 := by
  simp only [bigGuard, List.length_cons, List.length_nil]

/-- The `Branch` segment template: `r5 = 1` branches over the division gadget to the addition.
    The division at relative address `8` is never executed architecturally (the jump at `7`
    goes to `9`, the conditional jump at `3` to `9`); a transient run redirected there reads
    the operands `7` and `0`. -/
def bigBranchSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r15 1, none), (S.SInstr.movRI .r11 0, none),
   (S.SInstr.cmp .r15 .r11, none), (S.SInstr.jcc .ne (off + 9), none),
   (S.SInstr.movRI .rax 7, none), (S.SInstr.movRI .r11 0, none),
   (S.SInstr.movRI .rdx 0, none), (S.SInstr.jmp (off + 9), none),
   (S.SInstr.div .r11, none), (S.SInstr.movRR .rcx .r15, none),
   (S.SInstr.alu .add .rcx .r15, none), (S.SInstr.movRR .r9 .rcx, none)]

theorem bigBranchSegT_length (off : Nat) : (bigBranchSegT off).length = 12 := by
  simp only [bigBranchSegT, List.length_cons, List.length_nil]

/-- An allocation-pair segment template: map 512 words, guard, run `memOps` (or `failOps` with
    the same marks), run `tailOps` on both paths, then the free move. The allocation mark is on
    the move after the guard; on the failure path the guard jumps to a plain move that sets the
    handle register to `0` (A's `noCap`) with no allocation mark (A emits `allocFail`, which
    carries no mark), then `failOps`. -/
def pairSegT (off : Nat) (label kind purpose : Nat)
    (memOps failOps tailOps : List (S.SInstr × Option S.SOp)) :
    List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 512, none), (S.SInstr.movRI .rdi 4096, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none)] ++
  bigGuard (off + 16 + memOps.length) ++
  [(S.SInstr.movRR .rbp .rax, some (S.SOp.alloc .rbp .rdi label kind purpose))] ++
  memOps ++
  [(S.SInstr.jmp (off + 16 + memOps.length + 1 + failOps.length), none),
   (S.SInstr.movRI .rbp 0, none)] ++
  failOps ++ tailOps ++
  [(S.SInstr.movRI .r11 0, some (S.SOp.finishRegion .rbp true))]

theorem pairSegT_length (off label kind purpose : Nat)
    (memOps failOps tailOps : List (S.SInstr × Option S.SOp)) :
    (pairSegT off label kind purpose memOps failOps tailOps).length =
      18 + memOps.length + failOps.length + tailOps.length := by
  simp only [pairSegT, bigGuard_length, List.length_append, List.length_cons, List.length_nil]
  omega

/-- An allocation-pair segment template without the trailing free move: for the operations
    that end the cell's usability themselves (quarantine, protect, revoke), a following free
    would end the region twice. -/
def opSegT (off : Nat) (label kind purpose : Nat)
    (memOps failOps tailOps : List (S.SInstr × Option S.SOp)) :
    List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 512, none), (S.SInstr.movRI .rdi 4096, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none)] ++
  bigGuard (off + 16 + memOps.length) ++
  [(S.SInstr.movRR .rbp .rax, some (S.SOp.alloc .rbp .rdi label kind purpose))] ++
  memOps ++
  [(S.SInstr.jmp (off + 16 + memOps.length + 1 + failOps.length), none),
   (S.SInstr.movRI .rbp 0, none)] ++
  failOps ++ tailOps

theorem opSegT_length (off label kind purpose : Nat)
    (memOps failOps tailOps : List (S.SInstr × Option S.SOp)) :
    (opSegT off label kind purpose memOps failOps tailOps).length =
      17 + memOps.length + failOps.length + tailOps.length := by
  simp only [opSegT, bigGuard_length, List.length_append, List.length_cons, List.length_nil]
  omega

/-- A page-allocation segment template (`allocP` of one page): the page count `1` is staged in
    `.r13` (`r3`), then a mapping call of `4096` bytes, guarded exactly as in `pairSegT` (the
    guard's alignment and range clauses are the page alignment and room of the page cell), the
    allocation mark on the move after the guard, then `memOps`, then `tailOps` on both paths.
    The status register of the `allocP` (`r9` of `p_big`, which has no home among the `r0`–`r7`
    homes above and is never read by `p_big`) is carried in `.r8`, a scratch register the rest
    of the template only stages to `0` before a call: `1` on the success path, `0` on the
    failure path, as A writes `st`. On the failure path the guard jumps to plain moves that set
    the handle register `.rbp` to `0` (A's `noCap`) and the status to `0`, with no allocation
    mark (A emits `allocFail`, which carries no mark), then `failOps`. There is no trailing
    free: the `Grant` segment ends in constants and the `Share` segment in a revoke. -/
def pageSegT (off : Nat) (label purpose : Nat)
    (memOps failOps tailOps : List (S.SInstr × Option S.SOp)) :
    List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r13 1, none), (S.SInstr.movRI .rdi 4096, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none)] ++
  bigGuard (off + 17 + memOps.length) ++
  [(S.SInstr.movRR .rbp .rax, some (S.SOp.alloc .rbp .rdi label 0 purpose)),
   (S.SInstr.movRI .r8 1, none)] ++
  memOps ++
  [(S.SInstr.jmp (off + 17 + memOps.length + 2 + failOps.length), none),
   (S.SInstr.movRI .rbp 0, none), (S.SInstr.movRI .r8 0, none)] ++
  failOps ++ tailOps

theorem pageSegT_length (off label purpose : Nat)
    (memOps failOps tailOps : List (S.SInstr × Option S.SOp)) :
    (pageSegT off label purpose memOps failOps tailOps).length =
      19 + memOps.length + failOps.length + tailOps.length := by
  simp only [pageSegT, bigGuard_length, List.length_append, List.length_cons, List.length_nil]
  omega

/-- One guarded allocation of a multi-allocation segment: map 512 words, guard to the failure
    move, the allocation mark on the answer move, then on to the next block. On the failure path
    the zero move carries no allocation mark (A emits `allocFail`, which carries no mark) and
    sets the handle register to `0`, as A's handle becomes `noCap`. -/
def allocOneT (off : Nat) (h : S.GReg) (kind purpose : Nat) :
    List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 512, none), (S.SInstr.movRI .rdi 4096, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none)] ++
  bigGuard (off + 16) ++
  [(S.SInstr.movRR h .rax, some (S.SOp.alloc h .rdi 0 kind purpose)),
   (S.SInstr.jmp (off + 17), none),
   (S.SInstr.movRI h 0, none)]

theorem allocOneT_length (off : Nat) (h : S.GReg) (kind purpose : Nat) :
    (allocOneT off h kind purpose).length = 17 := by
  simp only [allocOneT, bigGuard_length, List.length_append, List.length_cons,
    List.length_nil]

/-- The `AllocFree` segment template. -/
def bigAllocFreeSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 0 0 [] [] []

theorem bigAllocFreeSegT_length (off : Nat) : (bigAllocFreeSegT off).length = 18 := by
  simp only [bigAllocFreeSegT, pairSegT_length, List.length_nil]

/-- The `AllocFail` segment template: a mapping call of zero bytes and no allocation mark (A
    performs no allocation there either), the result into the handle register. -/
def bigAllocFailSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 0, none), (S.SInstr.movRI .rdi 0, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none),
   (S.SInstr.movRR .rbp .rax, none)]

theorem bigAllocFailSegT_length (off : Nat) : (bigAllocFailSegT off).length = 5 := by
  simp only [bigAllocFailSegT, List.length_cons, List.length_nil]

/-- The memory operations of the `Access` segment: store `7`, load it back, both atomic. -/
def bigAccessMem : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r12 7, none),
   (S.SInstr.store ⟨.rbp, 0⟩ .r12, some S.SOp.atomic),
   (S.SInstr.load .r13 ⟨.rbp, 0⟩, some S.SOp.atomic)]

/-- The failure path of the `Access` segment: the two atomic marks, the load destination `7`. -/
def bigAccessFail : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r11 0, some S.SOp.atomic),
   (S.SInstr.movRI .r13 7, some S.SOp.atomic)]

/-- The `Access` segment template. -/
def bigAccessSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 0 0 bigAccessMem bigAccessFail []

theorem bigAccessSegT_length (off : Nat) : (bigAccessSegT off).length = 23 := by
  simp only [bigAccessSegT, pairSegT_length, bigAccessMem, bigAccessFail, List.length_cons,
    List.length_nil]

/-- The memory operations of the `Swap` segment: store `7`, fence (the locked exchange needs an
    empty buffer), exchange through `.rcx` into `r4`. -/
def bigSwapMem : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r12 7, none),
   (S.SInstr.store ⟨.rbp, 0⟩ .r12, some S.SOp.atomic), (S.SInstr.mfence, none),
   (S.SInstr.movRR .rcx .r12, none),
   (S.SInstr.xchg ⟨.rbp, 0⟩ .rcx, some S.SOp.atomic),
   (S.SInstr.movRR .r14 .rcx, none)]

/-- The failure path of the `Swap` segment: the two atomic marks, `r4` the stored word. -/
def bigSwapFail : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r11 0, some S.SOp.atomic),
   (S.SInstr.movRI .r14 7, some S.SOp.atomic)]

/-- The `Swap` segment template. -/
def bigSwapSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 0 0 bigSwapMem bigSwapFail []

theorem bigSwapSegT_length (off : Nat) : (bigSwapSegT off).length = 26 := by
  simp only [bigSwapSegT, pairSegT_length, bigSwapMem, bigSwapFail, List.length_cons,
    List.length_nil]

/-- The store an allocation pair performs before its operation. -/
def bigPairStore : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r12 7, none),
   (S.SInstr.store ⟨.rbp, 0⟩ .r12, some S.SOp.atomic)]

/-- The failure path of a pair whose only operation mark is the tail: the store's atomic mark. -/
def bigPairFail : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r11 0, some S.SOp.atomic)]

/-- The `Quarantine` segment template: the quarantine move (reuse `false`) in the tail. -/
def bigQuarantineSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  opSegT off 0 0 0 bigPairStore bigPairFail
    [(S.SInstr.movRI .r11 0, some (S.SOp.finishRegion .rbp false))]

theorem bigQuarantineSegT_length (off : Nat) : (bigQuarantineSegT off).length = 21 := by
  simp only [bigQuarantineSegT, opSegT_length, bigPairStore, bigPairFail, List.length_cons,
    List.length_nil]

/-- The `Erase` segment template: the erasure itself writes no word and marks nothing (its A
    step marks nothing either); the store of the pair is the segment's only access. -/
def bigEraseSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 0 0 bigPairStore bigPairFail []

theorem bigEraseSegT_length (off : Nat) : (bigEraseSegT off).length = 21 := by
  simp only [bigEraseSegT, pairSegT_length, bigPairStore, bigPairFail, List.length_cons,
    List.length_nil]

/-- The `Persist` segment template: a flush of the stored word's line after the store. -/
def bigPersistSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 0 0
    [(S.SInstr.movRI .r12 7, none),
     (S.SInstr.store ⟨.rbp, 0⟩ .r12, some S.SOp.atomic),
     (S.SInstr.clflush ⟨.rbp, 0⟩, none)]
    bigPairFail []

theorem bigPersistSegT_length (off : Nat) : (bigPersistSegT off).length = 22 := by
  simp only [bigPersistSegT, pairSegT_length, bigPairFail, List.length_cons, List.length_nil]

/-- The `Protect` segment template: the protect move in the tail. -/
def bigProtectSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  opSegT off 0 0 0 bigPairStore bigPairFail
    [(S.SInstr.movRI .r11 0, some (S.SOp.protect .rbp))]

theorem bigProtectSegT_length (off : Nat) : (bigProtectSegT off).length = 21 := by
  simp only [bigProtectSegT, opSegT_length, bigPairStore, bigPairFail, List.length_cons,
    List.length_nil]

/-- The `Revoke` segment template: call `7` at the tail, staging party `1` and the base, the
    revoke mark on the call. -/
def bigRevokeSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  opSegT off 0 0 0 bigPairStore bigPairFail
    [(S.SInstr.movRI .rdi 1, none), (S.SInstr.movRR .rsi .rbp, none),
     (S.SInstr.movRI .rax 7, none),
     (S.SInstr.syscall, some (S.SOp.revoke .rbp))]

theorem bigRevokeSegT_length (off : Nat) : (bigRevokeSegT off).length = 24 := by
  simp only [bigRevokeSegT, opSegT_length, bigPairStore, bigPairFail, List.length_cons,
    List.length_nil]

/-- The `Grant` segment template: one page by `allocP` (`r3 = 1` staged in `pageSegT`), then
    the two constants `r3 = 1` of `p_big`, each realised by a plain move into `.r13` (`r3`) with
    no mark, on both the success and the failure path. -/
def bigGrantSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pageSegT off 0 0 [] []
    [(S.SInstr.movRI .r13 1, none), (S.SInstr.movRI .r13 1, none)]

theorem bigGrantSegT_length (off : Nat) : (bigGrantSegT off).length = 21 := by
  simp only [bigGrantSegT, pageSegT_length, List.length_cons, List.length_nil]

/-- The `Share` segment template: one page by `allocP`, then the two constants `r3 = 1` of
    `p_big` as plain moves into `.r13`, then call `7` with the revoke mark on the call (party
    `1` and the base staged as in the `Revoke` segment), on both paths. No free follows. -/
def bigShareSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pageSegT off 0 0 [] []
    [(S.SInstr.movRI .r13 1, none), (S.SInstr.movRI .r13 1, none),
     (S.SInstr.movRI .rdi 1, none), (S.SInstr.movRR .rsi .rbp, none),
     (S.SInstr.movRI .rax 7, none),
     (S.SInstr.syscall, some (S.SOp.revoke .rbp))]

theorem bigShareSegT_length (off : Nat) : (bigShareSegT off).length = 25 := by
  simp only [bigShareSegT, pageSegT_length, List.length_cons, List.length_nil]

/-- The memory operations of the `Mac` segment: the data word `7` in `r2`, then the keyed hash
    under purpose `3`; the crypto mark is on the hash instruction itself. The key cell is never
    accessed as data, so there is no store and no flush. -/
def bigMacMem : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r12 7, none),
   (S.SInstr.mac .r9 .rbp .r12, some (S.SOp.crypto .rbp none 3))]

/-- The failure path of the `Mac` segment: the keyed hash (its result is never read again and
    its mark carries no key). -/
def bigMacFail : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.mac .r9 .rbp .r12, some (S.SOp.crypto .rbp none 3))]

/-- The `Mac` segment template: a key cell (kind `1`, purpose `3`), freed at the tail. -/
def bigMacSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 1 3 bigMacMem bigMacFail []

theorem bigMacSegT_length (off : Nat) : (bigMacSegT off).length = 21 := by
  simp only [bigMacSegT, pairSegT_length, bigMacMem, bigMacFail, List.length_cons,
    List.length_nil]

end Gabbro.Core.Goal.M1
