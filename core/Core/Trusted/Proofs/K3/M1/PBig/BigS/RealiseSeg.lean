module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Blockers
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Segmentwise annotation lists of `bigTemplate` and the `ScOnly` premise of the third
  conjunct of `SRealises` at `p_big` (assignment K3-W4): the marks of each segment template
  in template order, read off the templates. The failure move of a guarded allocation carries
  no allocation mark, matching A's `allocFail` (the success move alone contributes the mark).
  `p_big` contains a fence, so its elaborated code is not `ScOnly` and the third conjunct
  of `CodeModel.SRealises` is vacuous at `p_big` under the pinning
  `M.elaborate = elaborateText`.
-/

/-- The annotations of a template fragment, in order. -/
def bigAnns (l : List (S.SInstr × Option S.SOp)) : List S.SOp := l.filterMap Prod.snd

theorem bigAnns_append (l₁ l₂ : List (S.SInstr × Option S.SOp)) :
    bigAnns (l₁ ++ l₂) = bigAnns l₁ ++ bigAnns l₂ := by
  simp only [bigAnns, List.filterMap_append]

theorem bigAnns_guard (f : Nat) : bigAnns (bigGuard f) = [] := by
  simp only [bigAnns, bigGuard, List.filterMap_cons, List.filterMap_nil]

theorem bigAnns_branch (off : Nat) : bigAnns (bigBranchSegT off) = [] := by
  simp only [bigAnns, bigBranchSegT, List.filterMap_cons, List.filterMap_nil]

theorem bigAnns_allocOne (off : Nat) (h : S.GReg) (kind purpose : Nat) :
    bigAnns (allocOneT off h kind purpose) =
      [S.SOp.alloc h .rdi 0 kind purpose] := by
  simp only [bigAnns, allocOneT, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, bigAnns_guard]
  rfl

theorem bigAnns_cryptoWrap (off : Nat) :
    bigAnns (bigCryptoWrapSegT off) =
      [S.SOp.alloc .rbp .rdi 0 1 3,
       S.SOp.alloc .r12 .rdi 0 2 0,
       S.SOp.alloc .r13 .rdi 0 0 0,
       S.SOp.crypto .rbp (some .r12) 3, S.SOp.wrap .rbp .r13,
       S.SOp.finishRegion .rbp true, S.SOp.finishRegion .r12 true,
       S.SOp.finishRegion .r13 true] := by
  simp only [bigCryptoWrapSegT, bigAnns_append, bigAnns_allocOne, bigAnns,
    List.filterMap_cons, List.filterMap_nil]
  rfl

theorem bigAnns_pair (off label kind purpose : Nat)
    (memOps failOps tailOps : List (S.SInstr × Option S.SOp)) :
    bigAnns (pairSegT off label kind purpose memOps failOps tailOps) =
      [S.SOp.alloc .rbp .rdi label kind purpose] ++ bigAnns memOps ++
      bigAnns failOps ++ bigAnns tailOps ++ [S.SOp.finishRegion .rbp true] := by
  simp only [pairSegT, bigAnns_append, bigAnns_guard, bigAnns, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc]
  rfl

theorem bigAnns_op (off label kind purpose : Nat)
    (memOps failOps tailOps : List (S.SInstr × Option S.SOp)) :
    bigAnns (opSegT off label kind purpose memOps failOps tailOps) =
      [S.SOp.alloc .rbp .rdi label kind purpose] ++ bigAnns memOps ++
      bigAnns failOps ++ bigAnns tailOps := by
  simp only [opSegT, bigAnns_append, bigAnns_guard, bigAnns, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc]
  rfl

theorem bigAnns_page (off label purpose : Nat)
    (memOps failOps tailOps : List (S.SInstr × Option S.SOp)) :
    bigAnns (pageSegT off label purpose memOps failOps tailOps) =
      [S.SOp.alloc .rbp .rdi label 0 purpose] ++ bigAnns memOps ++
      bigAnns failOps ++ bigAnns tailOps := by
  simp only [pageSegT, bigAnns_append, bigAnns_guard, bigAnns, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc]
  rfl

theorem bigAnns_allocFree (off : Nat) :
    bigAnns (bigAllocFreeSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0, S.SOp.finishRegion .rbp true] := by
  simp only [bigAllocFreeSegT, bigAnns_pair, bigAnns, List.filterMap_nil,
    List.append_nil]
  rfl

theorem bigAnns_allocFail (off : Nat) : bigAnns (bigAllocFailSegT off) = [] := by
  simp only [bigAnns, bigAllocFailSegT, List.filterMap_cons, List.filterMap_nil]

theorem bigAnns_grant (off : Nat) :
    bigAnns (bigGrantSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0] := by
  simp only [bigGrantSegT, bigAnns_page, bigAnns, List.filterMap_cons, List.filterMap_nil,
    List.append_nil]
  rfl

theorem bigAnns_share (off : Nat) :
    bigAnns (bigShareSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0, S.SOp.revoke .rbp] := by
  simp only [bigShareSegT, bigAnns_page, bigAnns, List.filterMap_cons, List.filterMap_nil,
    List.append_nil]
  rfl

theorem bigAnns_revoke (off : Nat) :
    bigAnns (bigRevokeSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0, S.SOp.atomic, S.SOp.atomic, S.SOp.revoke .rbp] := by
  simp only [bigRevokeSegT, bigAnns_op, bigPairStore, bigPairFail, bigAnns,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc]
  rfl

theorem bigAnns_quarantine (off : Nat) :
    bigAnns (bigQuarantineSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0, S.SOp.atomic, S.SOp.atomic,
       S.SOp.finishRegion .rbp false] := by
  simp only [bigQuarantineSegT, bigAnns_op, bigPairStore, bigPairFail, bigAnns,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc]
  rfl

theorem bigAnns_protect (off : Nat) :
    bigAnns (bigProtectSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0, S.SOp.atomic, S.SOp.atomic,
       S.SOp.protect .rbp] := by
  simp only [bigProtectSegT, bigAnns_op, bigPairStore, bigPairFail, bigAnns,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc]
  rfl

theorem bigAnns_mac (off : Nat) :
    bigAnns (bigMacSegT off) =
      [S.SOp.alloc .rbp .rdi 0 1 3, S.SOp.crypto .rbp none 3,
       S.SOp.crypto .rbp none 3, S.SOp.finishRegion .rbp true] := by
  simp only [bigMacSegT, bigAnns_pair, bigMacMem, bigMacFail, bigAnns,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc, List.append_nil]
  rfl

theorem bigAnns_access (off : Nat) :
    bigAnns (bigAccessSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0, S.SOp.atomic, S.SOp.atomic, S.SOp.atomic,
       S.SOp.atomic, S.SOp.finishRegion .rbp true] := by
  simp only [bigAccessSegT, bigAnns_pair, bigAccessMem, bigAccessFail, bigAnns,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc, List.append_nil]
  rfl

theorem bigAnns_swap (off : Nat) :
    bigAnns (bigSwapSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0, S.SOp.atomic, S.SOp.atomic, S.SOp.atomic,
       S.SOp.atomic, S.SOp.finishRegion .rbp true] := by
  simp only [bigSwapSegT, bigAnns_pair, bigSwapMem, bigSwapFail, bigAnns,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc, List.append_nil]
  rfl

theorem bigAnns_erase (off : Nat) :
    bigAnns (bigEraseSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0, S.SOp.atomic, S.SOp.atomic,
       S.SOp.finishRegion .rbp true] := by
  simp only [bigEraseSegT, bigAnns_pair, bigPairStore, bigPairFail, bigAnns,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc, List.append_nil]
  rfl

theorem bigAnns_persist (off : Nat) :
    bigAnns (bigPersistSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0, S.SOp.atomic, S.SOp.atomic,
       S.SOp.finishRegion .rbp true] := by
  simp only [bigPersistSegT, bigAnns_pair, bigPairFail, bigAnns,
    List.filterMap_cons, List.filterMap_nil, List.append_assoc, List.append_nil]
  rfl

theorem bigAnns_ctEq (off : Nat) :
    bigAnns (bigCtEqSegT off) =
      [S.SOp.alloc .rbp .rdi 0 0 0, S.SOp.alloc .r14 .rdi 0 0 0, S.SOp.atomic,
       S.SOp.atomic, S.SOp.atomic, S.SOp.atomic, S.SOp.ctBegin, S.SOp.ctEnd,
       S.SOp.finishRegion .rbp true, S.SOp.finishRegion .r14 true] := by
  simp only [bigCtEqSegT, bigAnns_append, bigAnns_guard, bigAnns, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil]
  rfl

theorem bigAnns_hash (off : Nat) : bigAnns (bigHashSegT off) = [] := by
  simp only [bigAnns, bigHashSegT, List.filterMap_cons, List.filterMap_nil, List.append_nil]

theorem bigAnns_fence (off : Nat) : bigAnns (bigFenceSegT off) = [] := by
  simp only [bigAnns, bigFenceSegT, List.filterMap_cons, List.filterMap_nil]

theorem bigAnns_lock (off : Nat) :
    bigAnns (bigLockSegT off) = [S.SOp.acquire 0 0, S.SOp.release 0] := by
  simp only [bigAnns, bigLockSegT, List.filterMap_cons, List.filterMap_nil]
  rfl

theorem bigAnns_mark (off : Nat) :
    bigAnns (bigMarkSegT off) = [S.SOp.mark 0, S.SOp.require 0] := by
  simp only [bigAnns, bigMarkSegT, List.filterMap_cons, List.filterMap_nil]
  rfl

theorem bigAnns_assert (off : Nat) :
    bigAnns (bigAssertSegT off) = [S.SOp.clause .r15] := by
  simp only [bigAnns, bigAssertSegT, List.filterMap_cons, List.filterMap_nil]
  rfl

theorem bigAnns_switch (off : Nat) :
    bigAnns (bigSwitchSegT off) = [S.SOp.switchDomain 1, S.SOp.switchDomain 0] := by
  simp only [bigSwitchSegT, bigAnns_append, bigZeroMoves, bigAnns, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil]
  rfl

theorem bigAnns_released (off : Nat) :
    bigAnns (bigReleasedSegT off) = [S.SOp.released] := by
  simp only [bigAnns, bigReleasedSegT, List.filterMap_cons, List.filterMap_nil]

theorem bigAnns_auth (off : Nat) :
    bigAnns (bigAuthSegT off) = [S.SOp.use 0 .r12] := by
  simp only [bigAnns, bigAuthSegT, List.filterMap_cons, List.filterMap_nil]

theorem bigAnns_tail (off : Nat) : bigAnns (bigTailSegT off) = [] := by
  simp only [bigAnns, bigTailSegT, List.filterMap_cons, List.filterMap_nil]

/-- The elaborated code of `p_big` is not `ScOnly`: the `Fence` segment's fence stands at
    body index `95`. -/
theorem big_not_scOnly {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ¬ Code.ScOnly (M.code p_big) := by
  intro hsc
  have h95 : pBigS[95]? = some (.fence .sc) := by
    rw [show (95 : Nat) = 95 + 0 by omega, pBigS_fence (k := 0) (by omega)]
    rfl
  have hinstr := pBig_instr_at hM h95
  have h := hsc (pBigBase + 95) _ hinstr
  simp only [pBigFenceSeg, elaborateStmt, Instr.scOnly] at h
  cases h

end Gabbro.Core.Goal.M1
