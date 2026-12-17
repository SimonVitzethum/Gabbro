module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Facts
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Segment instruction facts of `p_big` for the instantiation of
  `PBigFacts`: one generic lemma (the instruction at an address of a
  segment is the elaboration of that segment's form there, via the segment
  index lemmas of `PBig/Big/Index*.lean`) and one lemma per segment,
  stated over the segment's own disjunction. Each lemma is its own
  declaration, so the kernel-defeq work stays within the per-declaration
  heartbeat bound.
-/

/-- The instruction at a body address in one segment of `p_big` is the
    elaboration of that segment's form there. -/
theorem pBig_instrCases_at {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} {off : Nat} {seg : List Stmt}
    (hseg : ∀ j, j < seg.length → pBigS[off + j]? = seg[j]?)
    (hlo : pBigBase + off ≤ pc) (hhi : pc < pBigBase + (off + seg.length))
    (hins : (M.code p_big).instr pc = some i) :
    ∃ j, pc = pBigBase + (off + j) ∧ j < seg.length ∧
      i = elaborateStmt (namedRegs p_big) (Option.getD ((seg)[j]?) .stop) := by
  obtain ⟨j, hjpc, hjlen⟩ : ∃ j, pc = pBigBase + (off + j) ∧ j < seg.length :=
    ⟨pc - pBigBase - off, by omega, by omega⟩
  refine ⟨j, hjpc, hjlen, ?_⟩
  have hs : pBigS[pc - pBigBase]? = some ((Option.getD ((seg)[j]?) .stop)) := by
    have hidx : pc - pBigBase = off + j := by omega
    rw [hidx, hseg j hjlen]
    cases h2 : seg[j]? with
    | none =>
      have hle := List.getElem?_eq_none_iff.mp h2
      omega
    | some s => rfl
  have hi2 := pBig_instr_at hM hs
  have hlo2 : pBigBase ≤ pc := by omega
  rw [Nat.add_sub_cancel' hlo2] at hi2
  rw [hi2] at hins
  injection hins with hins
  exact hins.symm

/-- The segment of `p_big` at body index 0: its instructions. -/
theorem pBig_instrCases_branch {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 0 ≤ pc ∧ pc < pBigBase + 4)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 0 ∧ i = .const 5 1) ∨ (pc = pBigBase + 1 ∧ i = .branch 5 (pBigBase + 3)) ∨
    (pc = pBigBase + 2 ∧ i = .arith .div 6 5 5) ∨ (pc = pBigBase + 3 ∧ i = .arith .add 6 5 5) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigBranchSeg) (off := 0)
    (fun j hj => pBigS_branch hj) hpc.1 hpc.2 hins
  have hjlen' : j < 4 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 4: its instructions. -/
theorem pBig_instrCases_cryptoWrap {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 4 ≤ pc ∧ pc < pBigBase + 22)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 4 ∧ i = .const 0 512) ∨ (pc = pBigBase + 5 ∧ i = .allocS 1 8 0 0 1 3 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 6 ∧ i = .branch 8 (pBigBase + 8)) ∨ (pc = pBigBase + 7 ∧ i = .jump (pBigBase + 22)) ∨
    (pc = pBigBase + 8 ∧ i = .allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false) ∨ 
      (pc = pBigBase + 9 ∧ i = .branch 8 (pBigBase + 11)) ∨
    (pc = pBigBase + 10 ∧ i = .jump (pBigBase + 21)) ∨ (pc = pBigBase + 11 ∧ i = .allocS 3 8 0 0 0 0 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 12 ∧ i = .branch 8 (pBigBase + 14)) ∨ (pc = pBigBase + 13 ∧ i = .jump (pBigBase + 20)) ∨
    (pc = pBigBase + 14 ∧ i = .crypto 1 (some 2) 3 none) ∨ (pc = pBigBase + 15 ∧ i = .wrap 1 3) ∨
    (pc = pBigBase + 16 ∧ i = .free 1) ∨ (pc = pBigBase + 17 ∧ i = .free 2) ∨
    (pc = pBigBase + 18 ∧ i = .free 3) ∨ (pc = pBigBase + 19 ∧ i = .jump (pBigBase + 22)) ∨
    (pc = pBigBase + 20 ∧ i = .free 2) ∨ (pc = pBigBase + 21 ∧ i = .free 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigCryptoWrapSeg) (off := 4)
    (fun j hj => pBigS_cryptoWrap hj) hpc.1 hpc.2 hins
  have hjlen' : j < 18 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 22: its instructions. -/
theorem pBig_instrCases_allocFree1 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 22 ≤ pc ∧ pc < pBigBase + 27)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 22 ∧ i = .const 0 512) ∨ (pc = pBigBase + 23 ∧ i = .allocS 1 8 0 0 0 0 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 24 ∧ i = .branch 8 (pBigBase + 26)) ∨ (pc = pBigBase + 25 ∧ i = .jump (pBigBase + 27)) ∨
    (pc = pBigBase + 26 ∧ i = .free 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (s
    eg := pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) (off := 22)
    (fun j hj => pBigS_allocFree1 hj) hpc.1 hpc.2 hins
  have hjlen' : j < 5 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 27: its instructions. -/
theorem pBig_instrCases_allocFail {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 27 ≤ pc ∧ pc < pBigBase + 29)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 27 ∧ i = .const 0 0) ∨ (pc = pBigBase + 28 ∧ i = .allocS 1 8 0 0 0 0 (f
      un _ => some (0, 1)) false) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigAllocFailSeg) (off := 27)
    (fun j hj => pBigS_allocFail hj) hpc.1 hpc.2 hins
  have hjlen' : j < 2 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 29: its instructions. -/
theorem pBig_instrCases_access {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 29 ≤ pc ∧ pc < pBigBase + 38)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 29 ∧ i = .const 0 512) ∨ (pc = pBigBase + 30 ∧ i = .allocS 1 8 0 0 0 0 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 31 ∧ i = .branch 8 (pBigBase + 33)) ∨ (pc = pBigBase + 32 ∧ i = .jump (pBigBase + 38)) ∨
    (pc = pBigBase + 33 ∧ i = .const 2 7) ∨ (pc = pBigBase + 34 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 35 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 36 ∧ i = .load 3 1 3 .sc 0 1) ∨
    (pc = pBigBase + 37 ∧ i = .free 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigAccessSeg) (off := 29)
    (fun j hj => pBigS_access hj) hpc.1 hpc.2 hins
  have hjlen' : j < 9 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 38: its instructions. -/
theorem pBig_instrCases_swap {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 38 ≤ pc ∧ pc < pBigBase + 47)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 38 ∧ i = .const 0 512) ∨ (pc = pBigBase + 39 ∧ i = .allocS 1 8 0 0 0 0 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 40 ∧ i = .branch 8 (pBigBase + 42)) ∨ (pc = pBigBase + 41 ∧ i = .jump (pBigBase + 47)) ∨
    (pc = pBigBase + 42 ∧ i = .const 2 7) ∨ (pc = pBigBase + 43 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 44 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 45 ∧ i = .swap 4 1 3 2 .sc 0 1) ∨
    (pc = pBigBase + 46 ∧ i = .free 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigSwapSeg) (off := 38)
    (fun j hj => pBigS_swap hj) hpc.1 hpc.2 hins
  have hjlen' : j < 9 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 47: its instructions. -/
theorem pBig_instrCases_allocFree2 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 47 ≤ pc ∧ pc < pBigBase + 52)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 47 ∧ i = .const 0 512) ∨ (pc = pBigBase + 48 ∧ i = .allocS 1 8 0 0 0 0 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 49 ∧ i = .branch 8 (pBigBase + 51)) ∨ (pc = pBigBase + 50 ∧ i = .jump (pBigBase + 52)) ∨
    (pc = pBigBase + 51 ∧ i = .free 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (s
    eg := pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) (off := 47)
    (fun j hj => pBigS_allocFree2 hj) hpc.1 hpc.2 hins
  have hjlen' : j < 5 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 52: its instructions. -/
theorem pBig_instrCases_quarantine {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 52 ≤ pc ∧ pc < pBigBase + 60)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 52 ∧ i = .const 0 512) ∨ (pc = pBigBase + 53 ∧ i = .allocS 1 8 0 0 0 0 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 54 ∧ i = .branch 8 (pBigBase + 56)) ∨ (pc = pBigBase + 55 ∧ i = .jump (pBigBase + 60)) ∨
    (pc = pBigBase + 56 ∧ i = .const 2 7) ∨ (pc = pBigBase + 57 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 58 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 59 ∧ i = .quarantine 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigQuarantineSeg) (off := 52)
    (fun j hj => pBigS_quarantine hj) hpc.1 hpc.2 hins
  have hjlen' : j < 8 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 60: its instructions. -/
theorem pBig_instrCases_erase {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 60 ≤ pc ∧ pc < pBigBase + 69)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 60 ∧ i = .const 0 512) ∨ (pc = pBigBase + 61 ∧ i = .allocS 1 8 0 0 0 0 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 62 ∧ i = .branch 8 (pBigBase + 64)) ∨ (pc = pBigBase + 63 ∧ i = .jump (pBigBase + 69)) ∨
    (pc = pBigBase + 64 ∧ i = .const 2 7) ∨ (pc = pBigBase + 65 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 66 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 67 ∧ i = .erase 1) ∨
    (pc = pBigBase + 68 ∧ i = .free 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigEraseSeg) (off := 60)
    (fun j hj => pBigS_erase hj) hpc.1 hpc.2 hins
  have hjlen' : j < 9 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 69: its instructions. -/
theorem pBig_instrCases_persist {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 69 ≤ pc ∧ pc < pBigBase + 78)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 69 ∧ i = .const 0 512) ∨ (pc = pBigBase + 70 ∧ i = .allocS 1 8 0 0 0 0 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 71 ∧ i = .branch 8 (pBigBase + 73)) ∨ (pc = pBigBase + 72 ∧ i = .jump (pBigBase + 78)) ∨
    (pc = pBigBase + 73 ∧ i = .const 2 7) ∨ (pc = pBigBase + 74 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 75 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 76 ∧ i = .persist 1) ∨
    (pc = pBigBase + 77 ∧ i = .free 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigPersistSeg) (off := 69)
    (fun j hj => pBigS_persist hj) hpc.1 hpc.2 hins
  have hjlen' : j < 9 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 78: its instructions. -/
theorem pBig_instrCases_protect {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 78 ≤ pc ∧ pc < pBigBase + 86)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 78 ∧ i = .const 0 512) ∨ (pc = pBigBase + 79 ∧ i = .allocS 1 8 0 0 0 0 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 80 ∧ i = .branch 8 (pBigBase + 82)) ∨ (pc = pBigBase + 81 ∧ i = .jump (pBigBase + 86)) ∨
    (pc = pBigBase + 82 ∧ i = .const 2 7) ∨ (pc = pBigBase + 83 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 84 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 85 ∧ i = .protect 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigProtectSeg) (off := 78)
    (fun j hj => pBigS_protect hj) hpc.1 hpc.2 hins
  have hjlen' : j < 8 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 86: its instructions. -/
theorem pBig_instrCases_revoke {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 86 ≤ pc ∧ pc < pBigBase + 94)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 86 ∧ i = .const 0 512) ∨ (pc = pBigBase + 87 ∧ i = .allocS 1 8 0 0 0 0 (f
      un _ => some (0, 1)) false) ∨
    (pc = pBigBase + 88 ∧ i = .branch 8 (pBigBase + 90)) ∨ (pc = pBigBase + 89 ∧ i = .jump (pBigBase + 94)) ∨
    (pc = pBigBase + 90 ∧ i = .const 2 7) ∨ (pc = pBigBase + 91 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 92 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 93 ∧ i = .revoke 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigRevokeSeg) (off := 86)
    (fun j hj => pBigS_revoke hj) hpc.1 hpc.2 hins
  have hjlen' : j < 8 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 94: its instructions. -/
theorem pBig_instrCases_grant {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 94 ≤ pc ∧ pc < pBigBase + 100)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 94 ∧ i = .const 3 1) ∨ (pc = pBigBase + 95 ∧ i = .allocP 1 9 3 0 0) ∨
    (pc = pBigBase + 96 ∧ i = .branch 9 (pBigBase + 98)) ∨ (pc = pBigBase + 97 ∧ i = .jump (pBigBase + 100)) ∨
    (pc = pBigBase + 98 ∧ i = .const 3 1) ∨ (pc = pBigBase + 99 ∧ i = .const 3 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigGrantSeg) (off := 94)
    (fun j hj => pBigS_grant hj) hpc.1 hpc.2 hins
  have hjlen' : j < 6 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

end Gabbro.Core.Goal.M1.BigB
