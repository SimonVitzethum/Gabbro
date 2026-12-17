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

/-- The header of `p_big`: both domain switches, channel `0` released, and catalogue
    row `304`, which bounds the page size by `2 ^ 9` words (4 KiB pages), so the page
    cells of the prologue are at most 512 words long, as every other cell of it, and
    have room on every admitted hardware. No context is declared an outside party. -/
def pBigD : List DeclLine := [.switch 0 1, .switch 1 0, .release 0 0, .row 304]

/-- The base address of the body of `p_big`: the length of its header. Every phase window
    and every segment lemma of `p_big` is stated relative to this address, so a change of
    the header shifts nothing else. -/
def pBigBase : Nat := pBigD.length

/-- The base address of `p_big` is `4`. -/
theorem pBigBase_eq : pBigBase = 4 := by
  simp only [pBigBase, pBigD, List.length_cons, List.length_nil]

/-- The form `.allocS (.num k) (.num st) (.num size) label kind purpose false` fits a
    printed line. -/
theorem stmtTextOk_allocS {k st size label kind purpose : Nat} :
    StmtTextOk (.allocS (.num k) (.num st) (.num size) label kind purpose false) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, execSuffix, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_allocS_word
    · exact wordOk_numWord k
    · exact wordOk_numWord st
    · exact wordOk_numWord size
    · exact wordOk_numWord label
    · exact wordOk_numWord kind
    · exact wordOk_numWord purpose

/-- An allocation pair around one operation on its handle: allocate a 512-word cell with
    status in register `8`, branch to the instruction after the jump on success (register
    `8` nonzero) and jump to `next` on failure without ever using the handle, store `7` in
    the cell, perform the operation, free the cell. `ok` and `next` are absolute text
    lines. -/
def allocPairBody (ok next : Nat) (op : Stmt) : List Stmt :=
  [.const (.num 0) 512, .allocS (.num 1) (.num 8) (.num 0) 0 0 0 false,
    .branch (.num 8) ok, .jump next, .const (.num 2) 7,
    .const (.num 3) 0, .store (.num 1) (.num 3) (.num 2) .sc 0 1 none, op, .free (.num 1)]

theorem allocPairBody_textOk {ok next : Nat} {op : Stmt} (hop : StmtTextOk op) :
    ∀ s ∈ allocPairBody ok next op, StmtTextOk s := by
  intro s hs
  simp only [allocPairBody, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocS
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_store
  · exact hop
  · exact stmtTextOk_free

/-- An allocation pair around one operation on its handle, with no trailing free: for the
    operations that end the cell's usability themselves (quarantine, revoke) or take its
    write right (protect), a following free would name a handle that is no longer usable.
    The allocation is status-checked exactly as in `allocPairBody`. -/
def allocOpBody (ok next : Nat) (op : Stmt) : List Stmt :=
  [.const (.num 0) 512, .allocS (.num 1) (.num 8) (.num 0) 0 0 0 false,
    .branch (.num 8) ok, .jump next, .const (.num 2) 7,
    .const (.num 3) 0, .store (.num 1) (.num 3) (.num 2) .sc 0 1 none, op]

theorem allocOpBody_textOk {ok next : Nat} {op : Stmt} (hop : StmtTextOk op) :
    ∀ s ∈ allocOpBody ok next op, StmtTextOk s := by
  intro s hs
  simp only [allocOpBody, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocS
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_store
  · exact hop

/-- The `Branch` segment of `p_big`. -/
def pBigBranchSeg : List Stmt := [.const (.num 5) 1, .branch (.num 5) 7, .arith .div (.num 6) (.num 5) (.num 5),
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
  [.const (.num 0) 512, .allocS (.num 1) (.num 8) (.num 0) 0 1 3 false,
    .branch (.num 8) (pBigBase + 8), .jump (pBigBase + 22),
    .allocS (.num 2) (.num 8) (.num 0) 0 2 0 false,
    .branch (.num 8) (pBigBase + 11), .jump (pBigBase + 21),
    .allocS (.num 3) (.num 8) (.num 0) 0 0 0 false,
    .branch (.num 8) (pBigBase + 14), .jump (pBigBase + 20),
    .crypto (.num 1) (some (.num 2)) 3 none, .wrap (.num 1) (.num 3),
    .free (.num 1), .free (.num 2), .free (.num 3), .jump (pBigBase + 22),
    .free (.num 2), .free (.num 1)]

theorem pBigCryptoWrapSeg_textOk : ∀ s ∈ pBigCryptoWrapSeg, StmtTextOk s := by
  intro s hs
  simp only [pBigCryptoWrapSeg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocS
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_allocS
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_allocS
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_crypto_nonce
  · exact stmtTextOk_wrap
  · exact stmtTextOk_free
  · exact stmtTextOk_free
  · exact stmtTextOk_free
  · exact stmtTextOk_jump
  · exact stmtTextOk_free
  · exact stmtTextOk_free

end Gabbro.Core.Goal.M1
