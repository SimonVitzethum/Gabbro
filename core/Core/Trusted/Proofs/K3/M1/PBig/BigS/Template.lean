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
  with room for the range, exactly when the generic contract maps it. The templates mirror the
  current text of `p_big` allocation by allocation, as on A: a failed `allocS` (status register
  `8`) or `allocP` (status register `9`) is branched over in A, and the guard jumps on S to the
  segment's failure block. That block sets the status register (`.r8`, the scratch home of the
  A status registers `8` and `9`, which have no home among the `r0`--`r7` homes above) to `0` and
  the handle register to `0` (A's `noCap`), carries no allocation mark (matching A's `allocSFail`
  / `allocPFail`, which carry no mark), and emits no operation or tail marks; a multi-allocation
  segment's failure block instead frees the cells the segment already holds, with their finish
  marks, in A's order. On the success path the allocation mark sits on the move that copies the
  result into the handle register, the status register is set to `1`, and only then do the memory
  and tail operations run, ending in the segment's own free or operation. The allocation mark
  reads the size from `.rdi` (4096 bytes, i.e. the 512 words of A): its value does not carry the
  base.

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

/-- An allocation-pair segment template: map 512 words, guard, on success run `memOps` and
    `tailOps` and the free move, then jump over the failure block. The allocation mark is on the
    move after the guard, followed by the status move to `.r8 = 1`; on the failure path the guard
    jumps to plain moves setting the handle register to `0` (A's `noCap`) and the status to `0`,
    with no marks at all, as A branches over the whole segment on a failed allocation. -/
def pairSegT (off : Nat) (label kind purpose : Nat)
    (memOps tailOps : List (S.SInstr × Option S.SOp)) :
    List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 512, none), (S.SInstr.movRI .rdi 4096, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none)] ++
  bigGuard (off + 18 + memOps.length + tailOps.length) ++
  [(S.SInstr.movRR .rbp .rax, some (S.SOp.alloc .rbp .rdi label kind purpose)),
   (S.SInstr.movRI .r8 1, none)] ++
  memOps ++ tailOps ++
  [(S.SInstr.movRI .r11 0, some (S.SOp.finishRegion .rbp true)),
   (S.SInstr.jmp (off + 20 + memOps.length + tailOps.length), none),
   (S.SInstr.movRI .rbp 0, none), (S.SInstr.movRI .r8 0, none)]

theorem pairSegT_length (off label kind purpose : Nat)
    (memOps tailOps : List (S.SInstr × Option S.SOp)) :
    (pairSegT off label kind purpose memOps tailOps).length =
      20 + memOps.length + tailOps.length := by
  simp only [pairSegT, bigGuard_length, List.length_append, List.length_cons, List.length_nil]
  omega

/-- An allocation-pair segment template without the trailing free move: for the operations
    that end the cell's usability themselves (quarantine, protect, revoke), a following free
    would end the region twice. The tail operations run on the success path only, as on A. -/
def opSegT (off : Nat) (label kind purpose : Nat)
    (memOps tailOps : List (S.SInstr × Option S.SOp)) :
    List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 512, none), (S.SInstr.movRI .rdi 4096, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none)] ++
  bigGuard (off + 17 + memOps.length + tailOps.length) ++
  [(S.SInstr.movRR .rbp .rax, some (S.SOp.alloc .rbp .rdi label kind purpose)),
   (S.SInstr.movRI .r8 1, none)] ++
  memOps ++ tailOps ++
  [(S.SInstr.jmp (off + 19 + memOps.length + tailOps.length), none),
   (S.SInstr.movRI .rbp 0, none), (S.SInstr.movRI .r8 0, none)]

theorem opSegT_length (off label kind purpose : Nat)
    (memOps tailOps : List (S.SInstr × Option S.SOp)) :
    (opSegT off label kind purpose memOps tailOps).length =
      19 + memOps.length + tailOps.length := by
  simp only [opSegT, bigGuard_length, List.length_append, List.length_cons, List.length_nil]
  omega

/-- A page-allocation segment template (`allocP` of one page): the page count `1` is staged in
    `.r13` (`r3`), then a mapping call of `4096` bytes, guarded exactly as in `pairSegT` (the
    guard's alignment and range clauses are the page alignment and room of the page cell), the
    allocation mark on the move after the guard, then `memOps` and `tailOps` on the success path
    only, as on A. The status register of the `allocP` (`r9` of `p_big`, which has no home among
    the `r0`–`r7` homes above and is never read by `p_big`) is carried in `.r8`, a scratch register
    the rest of the template only stages to `0` before a call: `1` on the success path, `0` on the
    failure path, as A writes `st`. On the failure path the guard jumps to plain moves that set
    the handle register `.rbp` to `0` (A's `noCap`) and the status to `0`, with no marks at all.
    There is no trailing free: the `Grant` segment ends in constants and the `Share` segment in
    a revoke. -/
def pageSegT (off : Nat) (label purpose : Nat)
    (memOps tailOps : List (S.SInstr × Option S.SOp)) :
    List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r13 1, none), (S.SInstr.movRI .rdi 4096, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none)] ++
  bigGuard (off + 17 + memOps.length + tailOps.length) ++
  [(S.SInstr.movRR .rbp .rax, some (S.SOp.alloc .rbp .rdi label 0 purpose)),
   (S.SInstr.movRI .r8 1, none)] ++
  memOps ++ tailOps ++
  [(S.SInstr.jmp (off + 19 + memOps.length + tailOps.length), none),
   (S.SInstr.movRI .rbp 0, none), (S.SInstr.movRI .r8 0, none)]

theorem pageSegT_length (off label purpose : Nat)
    (memOps tailOps : List (S.SInstr × Option S.SOp)) :
    (pageSegT off label purpose memOps tailOps).length =
      19 + memOps.length + tailOps.length := by
  simp only [pageSegT, bigGuard_length, List.length_append, List.length_cons, List.length_nil]
  omega

/-- One guarded allocation of a multi-allocation segment: map 512 words, guard to the segment's
    failure block at `err`, the allocation mark on the answer move and the status move to
    `.r8 = 1`, then on to the next block. There is no local failure block: on failure the guard
    has already jumped to `err`, where the failed handle register and the status are cleared and
    the cells held so far are freed, as on A. -/
def allocOneT (off err : Nat) (h : S.GReg) (kind purpose : Nat) :
    List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 512, none), (S.SInstr.movRI .rdi 4096, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none)] ++
  bigGuard err ++
  [(S.SInstr.movRR h .rax, some (S.SOp.alloc h .rdi 0 kind purpose)),
   (S.SInstr.movRI .r8 1, none)]

theorem allocOneT_length (off err : Nat) (h : S.GReg) (kind purpose : Nat) :
    (allocOneT off err h kind purpose).length = 16 := by
  simp only [allocOneT, bigGuard_length, List.length_append, List.length_cons,
    List.length_nil]

/-- The `AllocFree` segment template. -/
def bigAllocFreeSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 0 0 [] []

theorem bigAllocFreeSegT_length (off : Nat) : (bigAllocFreeSegT off).length = 20 := by
  simp only [bigAllocFreeSegT, pairSegT_length, List.length_nil]

/-- The `AllocFail` segment template: a mapping call of zero bytes and no allocation mark (A
    performs no allocation there either: the size-`0` allocation fails, the handle becomes
    `noCap` and the status `0`, here the plain moves setting `.rbp` and `.r8` to `0`). -/
def bigAllocFailSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 0, none), (S.SInstr.movRI .rdi 0, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none),
   (S.SInstr.movRI .rbp 0, none), (S.SInstr.movRI .r8 0, none)]

theorem bigAllocFailSegT_length (off : Nat) : (bigAllocFailSegT off).length = 6 := by
  simp only [bigAllocFailSegT, List.length_cons, List.length_nil]

/-- The memory operations of the `Access` segment: store `7`, load it back, both atomic. -/
def bigAccessMem : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r12 7, none),
   (S.SInstr.store ⟨.rbp, 0⟩ .r12, some S.SOp.atomic),
   (S.SInstr.load .r13 ⟨.rbp, 0⟩, some S.SOp.atomic)]

/-- The `Access` segment template. -/
def bigAccessSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 0 0 bigAccessMem []

theorem bigAccessSegT_length (off : Nat) : (bigAccessSegT off).length = 23 := by
  simp only [bigAccessSegT, pairSegT_length, bigAccessMem, List.length_cons,
    List.length_nil]

/-- The memory operations of the `Swap` segment: store `7`, fence (the locked exchange needs an
    empty buffer), exchange through `.rcx` into `r4`. -/
def bigSwapMem : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r12 7, none),
   (S.SInstr.store ⟨.rbp, 0⟩ .r12, some S.SOp.atomic), (S.SInstr.mfence, none),
   (S.SInstr.movRR .rcx .r12, none),
   (S.SInstr.xchg ⟨.rbp, 0⟩ .rcx, some S.SOp.atomic),
   (S.SInstr.movRR .r14 .rcx, none)]

/-- The `Swap` segment template. -/
def bigSwapSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 0 0 bigSwapMem []

theorem bigSwapSegT_length (off : Nat) : (bigSwapSegT off).length = 26 := by
  simp only [bigSwapSegT, pairSegT_length, bigSwapMem, List.length_cons,
    List.length_nil]

/-- The store an allocation pair performs before its operation. -/
def bigPairStore : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r12 7, none),
   (S.SInstr.store ⟨.rbp, 0⟩ .r12, some S.SOp.atomic)]

/-- The `Quarantine` segment template: the quarantine move (reuse `false`) in the tail. -/
def bigQuarantineSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  opSegT off 0 0 0 bigPairStore
    [(S.SInstr.movRI .r11 0, some (S.SOp.finishRegion .rbp false))]

theorem bigQuarantineSegT_length (off : Nat) : (bigQuarantineSegT off).length = 22 := by
  simp only [bigQuarantineSegT, opSegT_length, bigPairStore, List.length_cons,
    List.length_nil]

/-- The `Erase` segment template: the erasure itself writes no word and marks nothing (its A
    step marks nothing either); the store of the pair is the segment's only access. -/
def bigEraseSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 0 0 bigPairStore []

theorem bigEraseSegT_length (off : Nat) : (bigEraseSegT off).length = 22 := by
  simp only [bigEraseSegT, pairSegT_length, bigPairStore, List.length_cons,
    List.length_nil]

/-- The `Persist` segment template: a flush of the stored word's line after the store. -/
def bigPersistSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 0 0
    [(S.SInstr.movRI .r12 7, none),
     (S.SInstr.store ⟨.rbp, 0⟩ .r12, some S.SOp.atomic),
     (S.SInstr.clflush ⟨.rbp, 0⟩, none)]
    []

theorem bigPersistSegT_length (off : Nat) : (bigPersistSegT off).length = 23 := by
  simp only [bigPersistSegT, pairSegT_length, List.length_cons, List.length_nil]

/-- The `Protect` segment template: the protect move in the tail. -/
def bigProtectSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  opSegT off 0 0 0 bigPairStore
    [(S.SInstr.movRI .r11 0, some (S.SOp.protect .rbp))]

theorem bigProtectSegT_length (off : Nat) : (bigProtectSegT off).length = 22 := by
  simp only [bigProtectSegT, opSegT_length, bigPairStore, List.length_cons,
    List.length_nil]

/-- The `Revoke` segment template: call `7` at the tail, staging party `1` and the base, the
    revoke mark on the call. -/
def bigRevokeSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  opSegT off 0 0 0 bigPairStore
    [(S.SInstr.movRI .rdi 1, none), (S.SInstr.movRR .rsi .rbp, none),
     (S.SInstr.movRI .rax 7, none),
     (S.SInstr.syscall, some (S.SOp.revoke .rbp))]

theorem bigRevokeSegT_length (off : Nat) : (bigRevokeSegT off).length = 25 := by
  simp only [bigRevokeSegT, opSegT_length, bigPairStore, List.length_cons,
    List.length_nil]

/-- The `Grant` segment template: one page by `allocP` (`r3 = 1` staged in `pageSegT`), then
    the two constants `r3 = 1` of `p_big`, each realised by a plain move into `.r13` (`r3`) with
    no mark, on both the success and the failure path. -/
def bigGrantSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pageSegT off 0 0 []
    [(S.SInstr.movRI .r13 1, none), (S.SInstr.movRI .r13 1, none)]

theorem bigGrantSegT_length (off : Nat) : (bigGrantSegT off).length = 21 := by
  simp only [bigGrantSegT, pageSegT_length, List.length_cons, List.length_nil]

/-- The `Share` segment template: one page by `allocP`, then the two constants `r3 = 1` of
    `p_big` as plain moves into `.r13`, then call `7` with the revoke mark on the call (party
    `1` and the base staged as in the `Revoke` segment), on both paths. No free follows. -/
def bigShareSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pageSegT off 0 0 []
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

/-- The `Mac` segment template: a key cell (kind `1`, purpose `3`), freed at the tail. -/
def bigMacSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  pairSegT off 0 1 3 bigMacMem []

theorem bigMacSegT_length (off : Nat) : (bigMacSegT off).length = 22 := by
  simp only [bigMacSegT, pairSegT_length, bigMacMem, List.length_cons,
    List.length_nil]

end Gabbro.Core.Goal.M1
