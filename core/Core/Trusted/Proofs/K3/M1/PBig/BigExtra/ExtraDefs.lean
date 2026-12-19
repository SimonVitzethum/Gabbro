module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.InvR
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Class
public import Core.Trusted.Proofs.Code.Faithful

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The residual extra facts at `p_big` over reachable states: `PBigExtra`
  with the domain-switch clause weakened in exactly one place — the held
  clause of `leakFreeAt` at the first domain switch. The two cells the
  program still holds live at that switch (the protected cell of the
  protect segment and the page cell of the grant segment) are never
  disposed of before the switch, and after the protect step no classified
  step can touch the protected cell (its held entry no longer matches the
  register handle), so that clause is false on reachable runs; see the
  report of this assignment. Every other clause, including the lock and
  ticket clauses of leak freedom at both switches and at the end, holds.
-/

/-- The residual extra predicate over reachable states. -/
def PBigExtraR (h : Hw) (s : State) (r : Step) : Prop :=
  match r with
  | .switchDomain c _ => SecretsErased (Decl.ofText p_big).outside s (s.dom c) ∧
      (∀ w ∈ s.secretWrites, w.1 ≠ s.dom c) ∧
      (∀ l r, s.locks l ≠ some (c, r)) ∧ (∀ l, s.ticket c l = none)
  | _ => PBigExtra h s r

/-- The residual extra hypothesis of `p_big` over reachable states. -/
def PBigExtraOkR {M : CodeModel} (h : Hw) : Prop :=
  ∀ {s : CSys} {e : Option CEv} {v : CSys}, PBigInvR s →
    CStep (M.code p_big) (M.decl p_big) h s e v →
    ∀ st ∈ CEv.emit e, PBigExtraR h s.ref st ∧ PBigExtraCap s.ref st

/-- The layout of an `allocS` instruction of `p_big` is the total one-word
    layout of its elaboration. -/
theorem pBig_layout_of_allocS_instr {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc k st sz lb kd pu : Nat} {ex : Bool} {layout : Nat → Option (Nat × Nat)}
    (hins : (M.code p_big).instr pc = some (.allocS k st sz lb kd pu layout ex)) :
    layout = (fun _ => some (0, 1)) := by
  obtain ⟨h1, h2⟩ := pBig_instr_range hM hins
  obtain ⟨s0, hs0⟩ : ∃ s0, pBigS[pc - pBigBase]? = some s0 := by
    have hne : pBigS[pc - pBigBase]? ≠ none := by
      intro hh
      rw [List.getElem?_eq_none_iff, pBigS_length] at hh
      omega
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists.mp hne
    exact ⟨s0, hs0.symm⟩
  have hi2 := pBig_instr_at hM hs0
  rw [show pBigBase + (pc - pBigBase) = pc by omega] at hi2
  rw [hi2] at hins
  simp only [Option.some.injEq] at hins
  cases s0 <;> simp only [elaborateStmt] at hins
  all_goals
    first
      | exact absurd hins (by simp only [reduceCtorEq, not_false_eq_true])
      | injection hins with _ _ _ _ _ _ hlay _
        exact hlay.symm

/-- The layout of an `alloc` instruction of `p_big` is the total one-word
    layout of its elaboration. -/
theorem pBig_layout_of_alloc_instr {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc k sz lb kd pu : Nat} {ex : Bool} {layout : Nat → Option (Nat × Nat)}
    (hins : (M.code p_big).instr pc = some (.alloc k sz lb kd pu layout ex)) :
    layout = (fun _ => some (0, 1)) := by
  obtain ⟨h1, h2⟩ := pBig_instr_range hM hins
  obtain ⟨s0, hs0⟩ : ∃ s0, pBigS[pc - pBigBase]? = some s0 := by
    have hne : pBigS[pc - pBigBase]? ≠ none := by
      intro hh
      rw [List.getElem?_eq_none_iff, pBigS_length] at hh
      omega
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists.mp hne
    exact ⟨s0, hs0.symm⟩
  have hi2 := pBig_instr_at hM hs0
  rw [show pBigBase + (pc - pBigBase) = pc by omega] at hi2
  rw [hi2] at hins
  simp only [Option.some.injEq] at hins
  cases s0 <;> simp only [elaborateStmt] at hins
  all_goals
    first
      | exact absurd hins (by simp only [reduceCtorEq, not_false_eq_true])
      | injection hins with _ _ _ _ _ hlay _
        exact hlay.symm

/-- The only `crypto` instruction of `p_big` is the one of the crypto/wrap
    segment, with key register `1`, nonce register `2` and purpose `3`. -/
theorem pBig_instr_crypto {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc k p : Nat} {n a : Option Nat}
    (hins : (M.code p_big).instr pc = some (.crypto k n p a)) :
    k = 1 ∧ n = some 2 ∧ p = 3 := by
  obtain ⟨h1, h2⟩ := pBig_instr_range hM hins
  obtain ⟨s0, hs0⟩ : ∃ s0, pBigS[pc - pBigBase]? = some s0 := by
    have hne : pBigS[pc - pBigBase]? ≠ none := by
      intro hh
      rw [List.getElem?_eq_none_iff, pBigS_length] at hh
      omega
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists.mp hne
    exact ⟨s0, hs0.symm⟩
  have hi2 := pBig_instr_at hM hs0
  rw [show pBigBase + (pc - pBigBase) = pc by omega] at hi2
  rw [hi2] at hins
  simp only [Option.some.injEq] at hins
  have hs0mem : s0 ∈ pBigS := List.mem_of_getElem? hs0
  simp only [pBigS, pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
    pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
    pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
    pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
    pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
    allocPairBody, allocOpBody, List.mem_append, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hs0mem
  rcases hs0mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    rfl | rfl | rfl | rfl
  all_goals
    simp only [elaborateStmt, elaborateOperand] at hins
    first
      | exact absurd hins (by simp only [reduceCtorEq, not_false_eq_true])
      | injection hins with h1 h2 h3 _
        exact ⟨h1.symm, h2.symm, h3.symm⟩

end Gabbro.Core.Goal.M1
