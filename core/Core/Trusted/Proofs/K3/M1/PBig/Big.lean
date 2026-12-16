module

public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.StmtOk
public import Core.Trusted.Proofs.K3.M1.LineSites
public import Core.Trusted.Proofs.K3.M1.PBig.Big.CryptoOk

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The program `p_big` of M1 and its ground facts from the transport: a straight-line
  prologue of segments, each exercising one instruction kind, ending in `stop`. The
  cryptographic segment allocates a key cell (kind `1`, purpose `3`), a nonce cell
  (kind `2`) and a data cell (kind `0`), runs one `crypto` with the nonce handle and one
  `wrap` of the key into the data handle, and frees all three cells; it runs exactly once,
  since the prologue has no backward jump.
-/

/-- The header of `p_big`: both domain switches, channel `0` released, context `1`
    declared an outside party with clearance `0`, so the grant and the share of the
    prologue pass their handle to a declared outside party, catalogue row `32`, which
    confines that outside party to the pages of the cells it holds, and row `304`, which
    bounds the page size by `2 ^ 9` words (4 KiB pages), so the page cells of the prologue
    are at most 512 words long, as every other cell of it, and have room on every admitted
    hardware. -/
def pBigD : List DeclLine := [.switch 0 1, .switch 1 0, .release 0 0, .outside 1 0, .row 32, .row 304]

/-- The base address of the body of `p_big`: the length of its header. Every phase window
    and every segment lemma of `p_big` is stated relative to this address, so a change of
    the header shifts nothing else. -/
def pBigBase : Nat := pBigD.length

/-- The base address of `p_big` is `6`. -/
theorem pBigBase_eq : pBigBase = 6 := by
  simp only [pBigBase, pBigD, List.length_cons, List.length_nil]

/-- An allocation pair around one operation on its handle: allocate a 512-word cell,
    store `7` in it, perform the operation, free the cell. -/
def allocPairBody (op : Stmt) : List Stmt :=
  [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 0 0 false, .const (.num 2) 7,
    .const (.num 3) 0, .store (.num 1) (.num 3) (.num 2) .sc 0 1 none, op, .free (.num 1)]

theorem allocPairBody_textOk {op : Stmt} (hop : StmtTextOk op) :
    ∀ s ∈ allocPairBody op, StmtTextOk s := by
  intro s hs
  simp only [allocPairBody, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_alloc
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_store
  · exact hop
  · exact stmtTextOk_free

/-- An allocation pair around one operation on its handle, with no trailing free: for the
    operations that end the cell's usability themselves (quarantine, revoke) or take its
    write right (protect), a following free would name a handle that is no longer usable. -/
def allocOpBody (op : Stmt) : List Stmt :=
  [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 0 0 false, .const (.num 2) 7,
    .const (.num 3) 0, .store (.num 1) (.num 3) (.num 2) .sc 0 1 none, op]

theorem allocOpBody_textOk {op : Stmt} (hop : StmtTextOk op) :
    ∀ s ∈ allocOpBody op, StmtTextOk s := by
  intro s hs
  simp only [allocOpBody, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_alloc
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_store
  · exact hop

/-- The `Branch` segment of `p_big`. -/
def pBigBranchSeg : List Stmt := [.const (.num 5) 1, .branch (.num 5) 9, .arith .div (.num 6) (.num 5) (.num 5),
    .arith .add (.num 6) (.num 5) (.num 5)]

theorem pBigBranchSeg_textOk : ∀ s ∈ pBigBranchSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigBranchSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_branch
  · exact stmtTextOk_arith
  · exact stmtTextOk_arith

/-- The `CryptoWrap` segment of `p_big`: a key cell (kind `1`, purpose `3`) in handle `1`,
    a nonce cell (kind `2`) in handle `2`, a data cell (kind `0`) in handle `3`; one
    `crypto` with the nonce handle and purpose `3` and no algorithm register, then one
    `wrap` of the key into the data handle, then all three cells freed. -/
def pBigCryptoWrapSeg : List Stmt :=
  [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 1 3 false,
    .alloc (.num 2) (.num 0) 0 2 0 false, .alloc (.num 3) (.num 0) 0 0 0 false,
    .crypto (.num 1) (some (.num 2)) 3 none, .wrap (.num 1) (.num 3),
    .free (.num 1), .free (.num 2), .free (.num 3)]

theorem pBigCryptoWrapSeg_textOk : ∀ s ∈ pBigCryptoWrapSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigCryptoWrapSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_alloc
  · exact stmtTextOk_alloc
  · exact stmtTextOk_alloc
  · exact stmtTextOk_crypto_nonce
  · exact stmtTextOk_wrap
  · exact stmtTextOk_free
  · exact stmtTextOk_free
  · exact stmtTextOk_free

/-- The `AllocFree` segment of `p_big`. -/
def pBigAllocFreeSeg : List Stmt := [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 0 0 false, .free (.num 1)]

theorem pBigAllocFreeSeg_textOk : ∀ s ∈ pBigAllocFreeSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigAllocFreeSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_alloc
  · exact stmtTextOk_free

/-- The `AllocFail` segment of `p_big`. -/
def pBigAllocFailSeg : List Stmt := [.const (.num 0) 0, .alloc (.num 1) (.num 0) 0 0 0 false]

theorem pBigAllocFailSeg_textOk : ∀ s ∈ pBigAllocFailSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigAllocFailSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_alloc

/-- The `Grant` segment of `p_big`: a cell of one whole page (`allocP` with the page count `1` in register `3`
    and its status in register `9`, which `p_big` never reads), page aligned and a whole number of pages long on
    every hardware, is passed to the outside party `1` (register `3` again) and not freed here, since the grant
    takes the handle out of context `0`. -/
def pBigGrantSeg : List Stmt := [.const (.num 3) 1, .allocP (.num 1) (.num 9) (.num 3) 0 0, .const (.num 3) 1,
    .grant (.num 1) (.num 3) none]

theorem pBigGrantSeg_textOk : ∀ s ∈ pBigGrantSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigGrantSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocP
  · exact stmtTextOk_const
  · exact stmtTextOk_grant_none

/-- The `Share` segment of `p_big`: a cell of one whole page (`allocP`, as in the grant segment) is shared with
    the outside party `1` and then revoked
    by context `0`, which takes the outside party's mapping away. A free would end the
    cell while the outside party still holds its handle, and a confined write after the
    free would name a cell that is no longer live. -/
def pBigShareSeg : List Stmt := [.const (.num 3) 1, .allocP (.num 1) (.num 9) (.num 3) 0 0, .const (.num 3) 1,
    .share (.num 1) (.num 3), .revoke (.num 1)]

theorem pBigShareSeg_textOk : ∀ s ∈ pBigShareSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigShareSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocP
  · exact stmtTextOk_const
  · exact stmtTextOk_share
  · exact stmtTextOk_revoke

/-- The `CtEq` segment of `p_big`. -/
def pBigCtEqSeg : List Stmt := [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 0 0 false,
    .alloc (.num 4) (.num 0) 0 0 0 false, .const (.num 2) 7, .const (.num 3) 0,
    .store (.num 1) (.num 3) (.num 2) .sc 0 1 none,
    .store (.num 4) (.num 3) (.num 2) .sc 0 1 none, .ctEq (.num 6) (.num 1) (.num 4),
    .free (.num 1), .free (.num 4)]

theorem pBigCtEqSeg_textOk : ∀ s ∈ pBigCtEqSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigCtEqSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_alloc
  · exact stmtTextOk_alloc
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_store
  · exact stmtTextOk_store
  · exact stmtTextOk_ctEq
  · exact stmtTextOk_free
  · exact stmtTextOk_free

/-- The `Released` segment of `p_big`. -/
def pBigReleasedSeg : List Stmt := [.send (.num 0) (.num 6) 0 0 true none]

theorem pBigReleasedSeg_textOk : ∀ s ∈ pBigReleasedSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigReleasedSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact stmtTextOk_send_none

/-- The `Hash` segment of `p_big`. -/
def pBigHashSeg : List Stmt := [.const (.num 5) 7, .const (.num 6) 0, .hash (.num 7) (.num 5) (.num 6)]

theorem pBigHashSeg_textOk : ∀ s ∈ pBigHashSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigHashSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_hash

/-- The `Mac` segment of `p_big`: a key cell of purpose `3` (the purpose the `mac` form
    names), the data word `7` in a register, and the keyed hash; the key cell is never
    accessed as data. -/
def pBigMacSeg : List Stmt := [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 1 3 false, .const (.num 2) 7,
    .mac (.num 6) (.num 1) (.num 2) 3, .free (.num 1)]

theorem pBigMacSeg_textOk : ∀ s ∈ pBigMacSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigMacSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_alloc
  · exact stmtTextOk_const
  · exact stmtTextOk_mac
  · exact stmtTextOk_free

/-- The `Fence` segment of `p_big`. -/
def pBigFenceSeg : List Stmt := [.fence .sc]

theorem pBigFenceSeg_textOk : ∀ s ∈ pBigFenceSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigFenceSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact stmtTextOk_fence

/-- The `Lock` segment of `p_big`. -/
def pBigLockSeg : List Stmt := [.lock 0 0, .lock 0 0, .unlock 0]

theorem pBigLockSeg_textOk : ∀ s ∈ pBigLockSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigLockSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact stmtTextOk_lock
  · exact stmtTextOk_lock
  · exact stmtTextOk_unlock

/-- The `Mark` segment of `p_big`. -/
def pBigMarkSeg : List Stmt := [.mark 0, .require 0]

theorem pBigMarkSeg_textOk : ∀ s ∈ pBigMarkSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigMarkSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_mark
  · exact stmtTextOk_require

/-- The `Assert` segment of `p_big`. -/
def pBigAssertSeg : List Stmt := [.const (.num 5) 1, .assert (.num 5)]

theorem pBigAssertSeg_textOk : ∀ s ∈ pBigAssertSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigAssertSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_assert

/-- The `Switch` segment of `p_big`. -/
def pBigSwitchSeg : List Stmt := [.switchDomain 1, .switchDomain 0]

theorem pBigSwitchSeg_textOk : ∀ s ∈ pBigSwitchSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigSwitchSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_switchDomain
  · exact stmtTextOk_switchDomain

/-- The `Auth` segment of `p_big`: ask once, take the answer, send its payload; the send
    cites no answer as its authority. -/
def pBigAuthSeg : List Stmt := [.ask (.num 0), .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1),
    .send (.num 0) (.num 2) 0 0 false none]

theorem pBigAuthSeg_textOk : ∀ s ∈ pBigAuthSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigAuthSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_send_none

/-- The `Tail` segment of `p_big`. -/
def pBigTailSeg : List Stmt := [.stop]

theorem pBigTailSeg_textOk : ∀ s ∈ pBigTailSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigTailSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact stmtTextOk_stop

/-- The `Access` segment of `p_big`: an allocation pair. -/
def pBigAccessSeg : List Stmt := allocPairBody (.load (.num 3) (.num 1) (.num 3) .sc 0 1)

/-- The `Swap` segment of `p_big`: an allocation pair. -/
def pBigSwapSeg : List Stmt := allocPairBody (.swap (.num 4) (.num 1) (.num 3) (.num 2) .sc 0 1)

/-- The `Quarantine` segment of `p_big`: an allocation pair without a trailing free. -/
def pBigQuarantineSeg : List Stmt := allocOpBody (.quarantine (.num 1))

/-- The `Erase` segment of `p_big`: an allocation pair. -/
def pBigEraseSeg : List Stmt := allocPairBody (.erase (.num 1))

/-- The `Persist` segment of `p_big`: an allocation pair. -/
def pBigPersistSeg : List Stmt := allocPairBody (.persist (.num 1))

/-- The `Protect` segment of `p_big`: an allocation pair without a trailing free. -/
def pBigProtectSeg : List Stmt := allocOpBody (.protect (.num 1))

/-- The `Revoke` segment of `p_big`: an allocation pair without a trailing free. -/
def pBigRevokeSeg : List Stmt := allocOpBody (.revoke (.num 1))

/-- The body of `p_big`: the segments in order, ending in `stop`. -/
def pBigS : List Stmt :=
  pBigBranchSeg ++
    pBigCryptoWrapSeg ++
    pBigAllocFreeSeg ++
    pBigAllocFailSeg ++
    pBigAccessSeg ++
    pBigSwapSeg ++
    pBigAllocFreeSeg ++
    pBigQuarantineSeg ++
    pBigEraseSeg ++
    pBigPersistSeg ++
    pBigProtectSeg ++
    pBigRevokeSeg ++
    pBigGrantSeg ++
    pBigShareSeg ++
    pBigCtEqSeg ++
    pBigReleasedSeg ++
    pBigHashSeg ++
    pBigMacSeg ++
    pBigFenceSeg ++
    pBigLockSeg ++
    pBigMarkSeg ++
    pBigAssertSeg ++
    pBigSwitchSeg ++
    pBigAuthSeg ++
    pBigTailSeg

/-- The big program. -/
def p_big : String := printTextOf pBigD pBigS

theorem pBig_ne : pBigD.length + pBigS.length ≠ 0 := by
  simp only [pBigD, pBigS, pBigBranchSeg, List.length_append, List.length_cons,
    List.length_nil]
  omega

theorem textOk_append {l₁ l₂ : List Stmt} (h₁ : ∀ s ∈ l₁, StmtTextOk s)
    (h₂ : ∀ s ∈ l₂, StmtTextOk s) : ∀ s ∈ l₁ ++ l₂, StmtTextOk s := by
  intro s hs
  rw [List.mem_append] at hs
  rcases hs with hs | hs
  · exact h₁ s hs
  · exact h₂ s hs

theorem pBig_textOk : ∀ s ∈ pBigS, StmtTextOk s := by
  refine textOk_append ?_ pBigTailSeg_textOk
  refine textOk_append ?_ pBigAuthSeg_textOk
  refine textOk_append ?_ pBigSwitchSeg_textOk
  refine textOk_append ?_ pBigAssertSeg_textOk
  refine textOk_append ?_ pBigMarkSeg_textOk
  refine textOk_append ?_ pBigLockSeg_textOk
  refine textOk_append ?_ pBigFenceSeg_textOk
  refine textOk_append ?_ pBigMacSeg_textOk
  refine textOk_append ?_ pBigHashSeg_textOk
  refine textOk_append ?_ pBigReleasedSeg_textOk
  refine textOk_append ?_ pBigCtEqSeg_textOk
  refine textOk_append ?_ pBigShareSeg_textOk
  refine textOk_append ?_ pBigGrantSeg_textOk
  refine textOk_append ?_ (allocOpBody_textOk stmtTextOk_revoke)
  refine textOk_append ?_ (allocOpBody_textOk stmtTextOk_protect)
  refine textOk_append ?_ (allocPairBody_textOk stmtTextOk_persist)
  refine textOk_append ?_ (allocPairBody_textOk stmtTextOk_erase)
  refine textOk_append ?_ (allocOpBody_textOk stmtTextOk_quarantine)
  refine textOk_append ?_ pBigAllocFreeSeg_textOk
  refine textOk_append ?_ (allocPairBody_textOk stmtTextOk_swap)
  refine textOk_append ?_ (allocPairBody_textOk stmtTextOk_load)
  refine textOk_append ?_ pBigAllocFailSeg_textOk
  refine textOk_append ?_ pBigAllocFreeSeg_textOk
  refine textOk_append ?_ pBigCryptoWrapSeg_textOk
  exact pBigBranchSeg_textOk

theorem pBig_declPrintable : ∀ d ∈ pBigD, DeclPrintable d := by
  intro d hd
  simp only [pBigD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem pBig_code : ∀ i s, pBigS[i]? = some s →
    (elaborateText p_big).instr (pBigD.length + i) =
      some (elaborateStmt (namedRegs p_big) s) :=
  fun i s hs => elaborateText_printTextOf_instr pBig_textOk pBig_ne hs

theorem pBig_text : declLines p_big = pBigD ∧ rowsOfText p_big = [32, 304] ∧
    osOfText p_big = 0 ∧ entriesOfText p_big = [] ∧ durableOfText p_big = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_big, declLines_printTextOf pBig_declPrintable pBig_textOk pBig_ne,
      rowsOfText_printTextOf pBig_declPrintable pBig_textOk pBig_ne,
      osOfText_printTextOf pBig_declPrintable pBig_textOk pBig_ne,
      entriesOfText_printTextOf pBig_declPrintable pBig_textOk pBig_ne,
      durableOfText_printTextOf pBig_declPrintable pBig_textOk pBig_ne] <;>
    simp only [pBigD] <;> rfl

theorem pBig_decl : (Decl.ofText p_big).switches 0 1 = true ∧
    (Decl.ofText p_big).switches 1 0 = true ∧ (Decl.ofText p_big).release 0 0 = true := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [p_big, decl_switches_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · simp only [p_big, decl_switches_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · simp only [p_big, decl_release_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl

theorem pBig_sites : sitesOf p_big =
    (pBigS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pBig_textOk pBig_ne

end Gabbro.Core.Goal.M1

