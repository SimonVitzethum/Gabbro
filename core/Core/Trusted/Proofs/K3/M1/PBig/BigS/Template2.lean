module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Template

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The remaining segment templates of `p_big` on S and their assembly into `bigTemplate`, the
  template of the one form `p_big`. Segment starts are the numerals forced by the segment
  lengths (`Template.lean`); `bigTemplate_length` checks the arithmetic.
-/

/-- The `CryptoWrap` segment template: a key cell (kind `1`, purpose `3`) in `.rbp`, a nonce
    cell (kind `2`) in `.r12` and a data cell (kind `0`) in `.r13`, each by its own guarded
    mapping call; then the crypto mark (key `.rbp`, nonce `.r12`, purpose `3`) on a move, the
    wrap mark (key `.rbp` into `.r13`) on a move, and the three finish moves. -/
def bigCryptoWrapSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  allocOneT off .rbp 1 3 ++ allocOneT (off + 17) .r12 2 0 ++
  allocOneT (off + 34) .r13 0 0 ++
  [(S.SInstr.movRI .r11 0, some (S.SOp.crypto .rbp (some .r12) 3)),
   (S.SInstr.movRI .r11 0, some (S.SOp.wrap .rbp .r13)),
   (S.SInstr.movRI .r11 0, some (S.SOp.finishRegion .rbp true)),
   (S.SInstr.movRI .r11 0, some (S.SOp.finishRegion .r12 true)),
   (S.SInstr.movRI .r11 0, some (S.SOp.finishRegion .r13 true))]

theorem bigCryptoWrapSegT_length (off : Nat) : (bigCryptoWrapSegT off).length = 56 := by
  simp only [bigCryptoWrapSegT, allocOneT_length, List.length_append, List.length_cons,
    List.length_nil]

/-- The `CtEq` segment template: two allocations with independent guards, a guarded store into
    each, the constant-time comparison (`ctBegin` move, both loads, compare, `setcc`, `ctEnd`
    move), then both frees. Each failure move sets its handle register to `0` (A's `noCap`)
    with no allocation mark (A emits `allocFail`, which carries no mark), and the zero handle
    is what skips the guarded store and load below. -/
def bigCtEqSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 512, none), (S.SInstr.movRI .rdi 4096, none),
   (S.SInstr.movRI .rax 2, none), (S.SInstr.syscall, none)] ++
  bigGuard (off + 16) ++
  [(S.SInstr.movRR .rbp .rax, some (S.SOp.alloc .rbp .rdi 0 0 0)),
   (S.SInstr.jmp (off + 17), none),
   (S.SInstr.movRI .rbp 0, none),
   (S.SInstr.movRI .rdi 4096, none), (S.SInstr.movRI .rax 2, none),
   (S.SInstr.syscall, none)] ++
  bigGuard (off + 32) ++
  [(S.SInstr.movRR .r14 .rax, some (S.SOp.alloc .r14 .rdi 0 0 0)),
   (S.SInstr.jmp (off + 33), none),
   (S.SInstr.movRI .r14 0, none),
   (S.SInstr.movRI .r12 7, none), (S.SInstr.movRI .r11 0, none),
   (S.SInstr.cmp .rbp .r11, none), (S.SInstr.jcc .e (off + 39), none),
   (S.SInstr.store ⟨.rbp, 0⟩ .r12, some S.SOp.atomic),
   (S.SInstr.jmp (off + 40), none),
   (S.SInstr.movRI .r11 0, some S.SOp.atomic),
   (S.SInstr.movRI .r11 0, none), (S.SInstr.cmp .r14 .r11, none),
   (S.SInstr.jcc .e (off + 45), none),
   (S.SInstr.store ⟨.r14, 0⟩ .r12, some S.SOp.atomic),
   (S.SInstr.jmp (off + 46), none),
   (S.SInstr.movRI .r11 0, some S.SOp.atomic),
   (S.SInstr.movRI .r11 0, some S.SOp.ctBegin),
   (S.SInstr.movRI .r11 0, none), (S.SInstr.cmp .rbp .r11, none),
   (S.SInstr.jcc .e (off + 52), none),
   (S.SInstr.load .rcx ⟨.rbp, 0⟩, none),
   (S.SInstr.jmp (off + 53), none),
   (S.SInstr.movRI .rcx 0, none), (S.SInstr.movRI .r11 0, none),
   (S.SInstr.cmp .r14 .r11, none), (S.SInstr.jcc .e (off + 58), none),
   (S.SInstr.load .rdx ⟨.r14, 0⟩, none),
   (S.SInstr.jmp (off + 59), none),
   (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r9 0, none),
   (S.SInstr.cmp .rcx .rdx, none), (S.SInstr.setcc .r9 .e, none),
   (S.SInstr.movRI .r11 0, some S.SOp.ctEnd),
   (S.SInstr.movRI .r11 0, some (S.SOp.finishRegion .rbp true)),
   (S.SInstr.movRI .r11 0, some (S.SOp.finishRegion .r14 true))]

theorem bigCtEqSegT_length (off : Nat) : (bigCtEqSegT off).length = 65 := by
  simp only [bigCtEqSegT, bigGuard_length, List.length_append, List.length_cons,
    List.length_nil]

/-- The `Released` segment template: the output call `1` on channel `0` with question `512`
    (the value `r0` still holds from the `CtEq` head on A), payload `r6` (`.r9`, the `ctEq`
    result on A), no read range, the released mark on the call. -/
def bigReleasedSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 512, none),
   (S.SInstr.movRR .rdx .r9, none), (S.SInstr.movRI .r10 0, none),
   (S.SInstr.movRI .r8 0, none), (S.SInstr.movRI .rax 1, none),
   (S.SInstr.syscall, some S.SOp.released)]

theorem bigReleasedSegT_length (off : Nat) : (bigReleasedSegT off).length = 7 := by
  simp only [bigReleasedSegT, List.length_cons, List.length_nil]

/-- The `Hash` segment template. -/
def bigHashSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r15 7, none), (S.SInstr.movRI .r9 0, none),
   (S.SInstr.hash .r10 .r15 .r9, none)]

theorem bigHashSegT_length (off : Nat) : (bigHashSegT off).length = 3 := by
  simp only [bigHashSegT, List.length_cons, List.length_nil]

/-- The `Fence` segment template. -/
def bigFenceSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.mfence, none)]

theorem bigFenceSegT_length (off : Nat) : (bigFenceSegT off).length = 1 := by
  simp only [bigFenceSegT, List.length_cons, List.length_nil]

/-- The `Lock` segment template: the first move realises the ticket wait (no mark on A either),
    the second the acquisition, the third the release. -/
def bigLockSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r11 0, none),
   (S.SInstr.movRI .r11 0, some (S.SOp.acquire 0 0)),
   (S.SInstr.movRI .r11 0, some (S.SOp.release 0))]

theorem bigLockSegT_length (off : Nat) : (bigLockSegT off).length = 3 := by
  simp only [bigLockSegT, List.length_cons, List.length_nil]

/-- The `Mark` segment template. -/
def bigMarkSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r11 0, some (S.SOp.mark 0)),
   (S.SInstr.movRI .r11 0, some (S.SOp.require 0))]

theorem bigMarkSegT_length (off : Nat) : (bigMarkSegT off).length = 2 := by
  simp only [bigMarkSegT, List.length_cons, List.length_nil]

/-- The `Assert` segment template: `r5 = 1`, then the clause move reading it. -/
def bigAssertSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .r15 1, none),
   (S.SInstr.movRI .r11 0, some (S.SOp.clause .r15))]

theorem bigAssertSegT_length (off : Nat) : (bigAssertSegT off).length = 2 := by
  simp only [bigAssertSegT, List.length_cons, List.length_nil]

/-- The fifteen zero moves of a domain switch (every register but `.rsp`). -/
def bigZeroMoves : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rcx 0, none),
   (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .rbx 0, none),
   (S.SInstr.movRI .rbp 0, none), (S.SInstr.movRI .rsi 0, none),
   (S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .r8 0, none),
   (S.SInstr.movRI .r9 0, none), (S.SInstr.movRI .r10 0, none),
   (S.SInstr.movRI .r11 0, none), (S.SInstr.movRI .r12 0, none),
   (S.SInstr.movRI .r13 0, none), (S.SInstr.movRI .r14 0, none),
   (S.SInstr.movRI .r15 0, none)]

theorem bigZeroMoves_length : bigZeroMoves.length = 15 := by
  simp only [bigZeroMoves, List.length_cons, List.length_nil]

/-- The `Switch` segment template: a fence (so the buffer is empty at the switch), every register
    but `.rsp` zeroed as A's control is cleared, then the two switch moves `1` and `0`. -/
def bigSwitchSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.mfence, none)] ++ bigZeroMoves ++
  [(S.SInstr.movRI .r11 0, some (S.SOp.switchDomain 1)),
   (S.SInstr.movRI .r11 0, some (S.SOp.switchDomain 0))]

theorem bigSwitchSegT_length (off : Nat) : (bigSwitchSegT off).length = 18 := by
  simp only [bigSwitchSegT, bigZeroMoves_length, List.length_append, List.length_cons,
    List.length_nil]

/-- The `Auth` segment template: the input call `0` for question `0`, its answer through `.rsi`
    (the message register) into `r2`, then the output call answering question `0` with payload
    `r2`, the use mark on the call. -/
def bigAuthSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rax 0, none),
   (S.SInstr.syscall, none), (S.SInstr.movRR .rsi .rax, none),
   (S.SInstr.movRR .r12 .rsi, none), (S.SInstr.movRI .rdi 0, none),
   (S.SInstr.movRI .rsi 0, none), (S.SInstr.movRR .rdx .r12, none),
   (S.SInstr.movRI .r10 0, none), (S.SInstr.movRI .r8 0, none),
   (S.SInstr.movRI .rax 1, none),
   (S.SInstr.syscall, some (S.SOp.use 0 .r12))]

theorem bigAuthSegT_length (off : Nat) : (bigAuthSegT off).length = 12 := by
  simp only [bigAuthSegT, List.length_cons, List.length_nil]

/-- The `Tail` segment template: the exit call `4`. -/
def bigTailSegT (off : Nat) : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]

theorem bigTailSegT_length (off : Nat) : (bigTailSegT off).length = 2 := by
  simp only [bigTailSegT, List.length_cons, List.length_nil]

/-- The start address of the `Branch` segment in `bigTemplate`. -/
def bigOffBranch : Nat := 0

/-- The start address of the `CryptoWrap` segment in `bigTemplate`. -/
def bigOffCryptoWrap : Nat := 12

/-- The start address of the first `AllocFree` segment in `bigTemplate`. -/
def bigOffAllocFree1 : Nat := 68

/-- The start address of the `AllocFail` segment in `bigTemplate`. -/
def bigOffAllocFail : Nat := 86

/-- The start address of the `Access` segment in `bigTemplate`. -/
def bigOffAccess : Nat := 91

/-- The start address of the `Swap` segment in `bigTemplate`. -/
def bigOffSwap : Nat := 114

/-- The start address of the second `AllocFree` segment in `bigTemplate`. -/
def bigOffAllocFree2 : Nat := 140

/-- The start address of the `Quarantine` segment in `bigTemplate`. -/
def bigOffQuarantine : Nat := 158

/-- The start address of the `Erase` segment in `bigTemplate`. -/
def bigOffErase : Nat := 179

/-- The start address of the `Persist` segment in `bigTemplate`. -/
def bigOffPersist : Nat := 200

/-- The start address of the `Protect` segment in `bigTemplate`. -/
def bigOffProtect : Nat := 222

/-- The start address of the `Revoke` segment in `bigTemplate`. -/
def bigOffRevoke : Nat := 243

/-- The start address of the `Grant` segment in `bigTemplate`. -/
def bigOffGrant : Nat := 267

/-- The start address of the `Share` segment in `bigTemplate`. -/
def bigOffShare : Nat := 288

/-- The start address of the `CtEq` segment in `bigTemplate`. -/
def bigOffCtEq : Nat := 313

/-- The start address of the `Released` segment in `bigTemplate`. -/
def bigOffReleased : Nat := 378

/-- The start address of the `Hash` segment in `bigTemplate`. -/
def bigOffHash : Nat := 385

/-- The start address of the `Mac` segment in `bigTemplate`. -/
def bigOffMac : Nat := 388

/-- The start address of the `Fence` segment in `bigTemplate`. -/
def bigOffFence : Nat := 409

/-- The start address of the `Lock` segment in `bigTemplate`. -/
def bigOffLock : Nat := 410

/-- The start address of the `Mark` segment in `bigTemplate`. -/
def bigOffMark : Nat := 413

/-- The start address of the `Assert` segment in `bigTemplate`. -/
def bigOffAssert : Nat := 415

/-- The start address of the `Switch` segment in `bigTemplate`. -/
def bigOffSwitch : Nat := 417

/-- The start address of the `Auth` segment in `bigTemplate`. -/
def bigOffAuth : Nat := 435

/-- The start address of the `Tail` segment in `bigTemplate`. -/
def bigOffTail : Nat := 447

/-- The segment templates of `p_big` in body order. -/
def bigSegList : List (List (S.SInstr × Option S.SOp)) :=
  [bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap,
   bigAllocFreeSegT bigOffAllocFree1,
   bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess, bigSwapSegT bigOffSwap,
   bigAllocFreeSegT bigOffAllocFree2, bigQuarantineSegT bigOffQuarantine,
   bigEraseSegT bigOffErase, bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
   bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant, bigShareSegT bigOffShare,
   bigCtEqSegT bigOffCtEq, bigReleasedSegT bigOffReleased, bigHashSegT bigOffHash,
   bigMacSegT bigOffMac, bigFenceSegT bigOffFence, bigLockSegT bigOffLock,
   bigMarkSegT bigOffMark, bigAssertSegT bigOffAssert, bigSwitchSegT bigOffSwitch,
   bigAuthSegT bigOffAuth, bigTailSegT bigOffTail]

/-- The template of `p_big`: its segments in body order, flattened. -/
def bigTemplate : List (S.SInstr × Option S.SOp) := bigSegList.flatten

theorem bigTemplate_length : bigTemplate.length = 449 := by
  simp only [bigTemplate, bigSegList, List.length_flatten, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, bigBranchSegT_length, bigCryptoWrapSegT_length,
    bigAllocFreeSegT_length,
    bigAllocFailSegT_length, bigAccessSegT_length, bigSwapSegT_length,
    bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
    bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
    bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
    bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
    bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length] <;>
    omega

/-- The splits of `p_big` under any rules whose forms for `p_big` are `[p_big]` (assumption
    (S) of the K3.3 frame). -/
theorem k3m1_big_splits {M : CodeModel} (hS : M.srules.forms p_big = [p_big]) :
    M.srules.Splits p_big := by
  simp only [S.Rules.Splits, hS]
  rw [String.join_cons, String.join_nil]
  apply String.toList_injective
  rw [String.toList_append]
  show p_big.toList ++ [] = p_big.toList
  exact List.append_nil _

/-- Relocating by `0` is the identity on every instruction. -/
theorem reloc_zero_apply (i : S.SInstr) : i.reloc 0 = i := by
  cases i <;> simp only [S.SInstr.reloc, Nat.add_zero]

/-- Relocating a list by `0` is the identity. -/
theorem reloc_zero_map (l : List (S.SInstr × Option S.SOp)) :
    l.map (fun p => (p.1.reloc 0, p.2)) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, ih]
      cases x with
      | mk i o => simp only [reloc_zero_apply]

/-- The code list `S.Rules.code` produces for `p_big` under the (S) assumptions is
    `bigTemplate`. -/
theorem k3m1_big_code_list {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate) : M.srules.code p_big = bigTemplate := by
  simp only [S.Rules.code, hS, hT, S.layout, List.map_cons, List.map_nil, List.append_nil,
    Nat.add_zero]
  exact reloc_zero_map bigTemplate

/-- The instruction of the image of `p_big` at each address, under the (S) assumptions. -/
theorem k3m1_big_image_code {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate) (a : Nat) :
    (M.simage p_big).code a = (bigTemplate[a]?).map Prod.fst := by
  show (((M.srules.code p_big)[a]?).map Prod.fst) = (bigTemplate[a]?).map Prod.fst
  rw [k3m1_big_code_list hS hT]

/-- The mark of the image of `p_big` at each address, under the (S) assumptions. -/
theorem k3m1_big_image_ann {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate) (a : Nat) :
    (M.simage p_big).ann a = (bigTemplate[a]?).bind Prod.snd := by
  show (((M.srules.code p_big)[a]?).bind Prod.snd) = (bigTemplate[a]?).bind Prod.snd
  rw [k3m1_big_code_list hS hT]

/-- The call sites of `bigTemplate` as (address, call number): every mapping call `2` at its
    segment head (+3; the three `CryptoWrap` calls at +3, +20, +37 and the second `CtEq` call
    at +19), the revoke call `7` at `+23` of `Revoke` and `+24` of `Share`, the output calls
    `1`, the input call `0` and the exit call `4`. -/
def bigCallTable : List (Nat × Nat) :=
  [(bigOffCryptoWrap + 3, 2), (bigOffCryptoWrap + 20, 2), (bigOffCryptoWrap + 37, 2),
   (bigOffAllocFree1 + 3, 2), (bigOffAllocFail + 3, 2), (bigOffAccess + 3, 2),
   (bigOffSwap + 3, 2), (bigOffAllocFree2 + 3, 2), (bigOffQuarantine + 3, 2),
   (bigOffErase + 3, 2), (bigOffPersist + 3, 2), (bigOffProtect + 3, 2),
   (bigOffRevoke + 3, 2), (bigOffGrant + 3, 2), (bigOffShare + 3, 2),
   (bigOffCtEq + 3, 2), (bigOffCtEq + 19, 2), (bigOffRevoke + 23, 7),
   (bigOffShare + 24, 7),
   (bigOffReleased + 6, 1), (bigOffMac + 3, 2),
   (bigOffAuth + 2, 0), (bigOffAuth + 11, 1), (bigOffTail + 1, 4)]

end Gabbro.Core.Goal.M1
