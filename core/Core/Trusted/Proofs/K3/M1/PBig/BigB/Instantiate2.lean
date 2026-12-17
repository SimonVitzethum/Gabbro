module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Instantiate1

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The remaining segment instruction facts of `p_big` and the instantiation
  of `PBigFacts` for the concrete text: the segment cases assemble into
  `instrCases` over all 148 body addresses, the declaration fields are
  those of `pBig_declAt`, and the hardware rows are row `304` (page
  bound), row `3` (reliable memory) and row `7` (reliable compute).
-/

/-- The segment of `p_big` at body index 100: its instructions. -/
theorem pBig_instrCases_share {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 100 ≤ pc ∧ pc < pBigBase + 107)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 100 ∧ i = .const 3 1) ∨ (pc = pBigBase + 101 ∧ i = .allocP 1 9 3 0 0) ∨
    (pc = pBigBase + 102 ∧ i = .branch 9 (pBigBase + 104)) ∨ (pc = pBigBase + 103 ∧ i = .jump (pBigBase + 107)) ∨
    (pc = pBigBase + 104 ∧ i = .const 3 1) ∨ (pc = pBigBase + 105 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 106 ∧ i = .revoke 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigShareSeg) (off := 100)
    (fun j hj => pBigS_share hj) hpc.1 hpc.2 hins
  have hjlen' : j < 7 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 107: its instructions. -/
theorem pBig_instrCases_ctEq {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 107 ≤ pc ∧ pc < pBigBase + 123)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 107 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 108 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 109 ∧ i = .branch 8 (pBigBase + 111)) ∨ (pc = pBigBase + 110 ∧ i = .jump (pBigBase + 123)) ∨
    (pc = pBigBase + 111 ∧ i = .allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 112 ∧ i = .branch 8 (pBigBase + 114)) ∨ (pc = pBigBase + 113 ∧ i = .jump (pBigBase + 122)) ∨
    (pc = pBigBase + 114 ∧ i = .const 2 7) ∨ (pc = pBigBase + 115 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 116 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 117 ∧ i = .store 4 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 118 ∧ i = .ctEq 6 1 4) ∨ (pc = pBigBase + 119 ∧ i = .free 1) ∨
    (pc = pBigBase + 120 ∧ i = .free 4) ∨ (pc = pBigBase + 121 ∧ i = .jump (pBigBase + 123)) ∨
    (pc = pBigBase + 122 ∧ i = .free 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigCtEqSeg) (off := 107)
    (fun j hj => pBigS_ctEq hj) hpc.1 hpc.2 hins
  have hjlen' : j < 16 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 123: its instructions. -/
theorem pBig_instrCases_released {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 123 ≤ pc ∧ pc < pBigBase + 124)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 123 ∧ i = .send 0 6 0 0 true none) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigReleasedSeg) (off := 123)
    (fun j hj => pBigS_released hj) hpc.1 hpc.2 hins
  have hjlen' : j < 1 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 124: its instructions. -/
theorem pBig_instrCases_hash {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 124 ≤ pc ∧ pc < pBigBase + 127)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 124 ∧ i = .const 5 7) ∨ (pc = pBigBase + 125 ∧ i = .const 6 0) ∨
    (pc = pBigBase + 126 ∧ i = .hash 7 5 6) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigHashSeg) (off := 124)
    (fun j hj => pBigS_hash hj) hpc.1 hpc.2 hins
  have hjlen' : j < 3 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 127: its instructions. -/
theorem pBig_instrCases_mac {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 127 ≤ pc ∧ pc < pBigBase + 134)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 127 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 128 ∧ i = .allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 129 ∧ i = .branch 8 (pBigBase + 131)) ∨ (pc = pBigBase + 130 ∧ i = .jump (pBigBase + 134)) ∨
    (pc = pBigBase + 131 ∧ i = .const 2 7) ∨ (pc = pBigBase + 132 ∧ i = .mac 6 1 2 3) ∨
    (pc = pBigBase + 133 ∧ i = .free 1) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigMacSeg) (off := 127)
    (fun j hj => pBigS_mac hj) hpc.1 hpc.2 hins
  have hjlen' : j < 7 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 134: its instructions. -/
theorem pBig_instrCases_fence {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 134 ≤ pc ∧ pc < pBigBase + 135)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 134 ∧ i = .fence .sc) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigFenceSeg) (off := 134)
    (fun j hj => pBigS_fence hj) hpc.1 hpc.2 hins
  have hjlen' : j < 1 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 135: its instructions. -/
theorem pBig_instrCases_lock {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 135 ≤ pc ∧ pc < pBigBase + 137)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 135 ∧ i = .lock 0 0) ∨ (pc = pBigBase + 136 ∧ i = .unlock 0) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigLockSeg) (off := 135)
    (fun j hj => pBigS_lock hj) hpc.1 hpc.2 hins
  have hjlen' : j < 2 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 137: its instructions. -/
theorem pBig_instrCases_mark {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 137 ≤ pc ∧ pc < pBigBase + 139)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 137 ∧ i = .mark 0) ∨ (pc = pBigBase + 138 ∧ i = .require 0) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigMarkSeg) (off := 137)
    (fun j hj => pBigS_mark hj) hpc.1 hpc.2 hins
  have hjlen' : j < 2 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 139: its instructions. -/
theorem pBig_instrCases_assert {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 139 ≤ pc ∧ pc < pBigBase + 141)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 139 ∧ i = .const 5 1) ∨ (pc = pBigBase + 140 ∧ i = .assert 5) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigAssertSeg) (off := 139)
    (fun j hj => pBigS_assert hj) hpc.1 hpc.2 hins
  have hjlen' : j < 2 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 141: its instructions. -/
theorem pBig_instrCases_switch {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 141 ≤ pc ∧ pc < pBigBase + 143)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 141 ∧ i = .switchDomain 1) ∨ (pc = pBigBase + 142 ∧ i = .switchDomain 0) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigSwitchSeg) (off := 141)
    (fun j hj => pBigS_switch hj) hpc.1 hpc.2 hins
  have hjlen' : j < 2 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 143: its instructions. -/
theorem pBig_instrCases_auth {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 143 ≤ pc ∧ pc < pBigBase + 147)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 143 ∧ i = .ask 0) ∨ (pc = pBigBase + 144 ∧ i = .take 1 0) ∨
    (pc = pBigBase + 145 ∧ i = .msgPayload 2 1) ∨ (pc = pBigBase + 146 ∧ i = .send 0 2 0 0 false none) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigAuthSeg) (off := 143)
    (fun j hj => pBigS_auth hj) hpc.1 hpc.2 hins
  have hjlen' : j < 4 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- The segment of `p_big` at body index 147: its instructions. -/
theorem pBig_instrCases_tail {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hpc : pBigBase + 147 ≤ pc ∧ pc < pBigBase + 148)
    (hins : (M.code p_big).instr pc = some i) :
    (pc = pBigBase + 147 ∧ i = .stop) := by
  obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigTailSeg) (off := 147)
    (fun j hj => pBigS_tail hj) hpc.1 hpc.2 hins
  have hjlen' : j < 1 := hjlen
  subst hieq; subst hjpc
  interval_cases j
  all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

end Gabbro.Core.Goal.M1.BigB
