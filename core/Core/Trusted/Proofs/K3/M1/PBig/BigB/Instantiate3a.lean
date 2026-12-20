module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Instantiate2

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Assembly, part 1, of the segment instruction facts of `p_big` into the
  full `instrCases` field: the 148 cases are collected in `PBigInstr`,
  and the body addresses below 86 are dispatched by segment, in slices
  small enough for the heartbeat budget.
-/

/-- The 148 instruction cases at the body addresses of `p_big`. -/
def PBigInstr (pc : Nat) (i : Instr) : Prop :=
    (pc = pBigBase + 0 ∧ i = .const 5 1) ∨ (pc = pBigBase + 1 ∧ i = .branch 5 (pBigBase + 3)) ∨
    (pc = pBigBase + 2 ∧ i = .arith .div 6 5 5) ∨ (pc = pBigBase + 3 ∧ i = .arith .add 6 5 5) ∨
    (pc = pBigBase + 4 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 5 ∧ i = .allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 6 ∧ i = .branch 8 (pBigBase + 8)) ∨ (pc = pBigBase + 7 ∧ i = .jump (pBigBase + 22)) ∨
    (pc = pBigBase + 8 ∧ i = .allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 9 ∧ i = .branch 8 (pBigBase + 11)) ∨ (pc = pBigBase + 10 ∧ i = .jump (pBigBase + 21)) ∨
    (pc = pBigBase + 11 ∧ i = .allocS 3 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 12 ∧ i = .branch 8 (pBigBase + 14)) ∨ (pc = pBigBase + 13 ∧ i = .jump (pBigBase + 20)) ∨
    (pc = pBigBase + 14 ∧ i = .crypto 1 (some 2) 3 none) ∨ (pc = pBigBase + 15 ∧ i = .wrap 1 3) ∨
    (pc = pBigBase + 16 ∧ i = .free 1) ∨ (pc = pBigBase + 17 ∧ i = .free 2) ∨ (pc = pBigBase + 18 ∧ i = .free 3) ∨
    (pc = pBigBase + 19 ∧ i = .jump (pBigBase + 22)) ∨ (pc = pBigBase + 20 ∧ i = .free 2) ∨
    (pc = pBigBase + 21 ∧ i = .free 1) ∨ (pc = pBigBase + 22 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 23 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 24 ∧ i = .branch 8 (pBigBase + 26)) ∨ (pc = pBigBase + 25 ∧ i = .jump (pBigBase + 27)) ∨
    (pc = pBigBase + 26 ∧ i = .free 1) ∨ (pc = pBigBase + 27 ∧ i = .const 0 0) ∨
    (pc = pBigBase + 28 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 29 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 30 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 31 ∧ i = .branch 8 (pBigBase + 33)) ∨ (pc = pBigBase + 32 ∧ i = .jump (pBigBase + 38)) ∨
    (pc = pBigBase + 33 ∧ i = .const 2 7) ∨ (pc = pBigBase + 34 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 35 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 36 ∧ i = .load 3 1 3 .sc 0 1) ∨
    (pc = pBigBase + 37 ∧ i = .free 1) ∨ (pc = pBigBase + 38 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 39 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 40 ∧ i = .branch 8 (pBigBase + 42)) ∨ (pc = pBigBase + 41 ∧ i = .jump (pBigBase + 47)) ∨
    (pc = pBigBase + 42 ∧ i = .const 2 7) ∨ (pc = pBigBase + 43 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 44 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 45 ∧ i = .swap 4 1 3 2 .sc 0 1) ∨
    (pc = pBigBase + 46 ∧ i = .free 1) ∨ (pc = pBigBase + 47 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 48 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 49 ∧ i = .branch 8 (pBigBase + 51)) ∨ (pc = pBigBase + 50 ∧ i = .jump (pBigBase + 52)) ∨
    (pc = pBigBase + 51 ∧ i = .free 1) ∨ (pc = pBigBase + 52 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 53 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 54 ∧ i = .branch 8 (pBigBase + 56)) ∨ (pc = pBigBase + 55 ∧ i = .jump (pBigBase + 60)) ∨
    (pc = pBigBase + 56 ∧ i = .const 2 7) ∨ (pc = pBigBase + 57 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 58 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 59 ∧ i = .quarantine 1) ∨
    (pc = pBigBase + 60 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 61 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 62 ∧ i = .branch 8 (pBigBase + 64)) ∨ (pc = pBigBase + 63 ∧ i = .jump (pBigBase + 69)) ∨
    (pc = pBigBase + 64 ∧ i = .const 2 7) ∨ (pc = pBigBase + 65 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 66 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 67 ∧ i = .erase 1) ∨
    (pc = pBigBase + 68 ∧ i = .free 1) ∨ (pc = pBigBase + 69 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 70 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 71 ∧ i = .branch 8 (pBigBase + 73)) ∨ (pc = pBigBase + 72 ∧ i = .jump (pBigBase + 78)) ∨
    (pc = pBigBase + 73 ∧ i = .const 2 7) ∨ (pc = pBigBase + 74 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 75 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 76 ∧ i = .persist 1) ∨
    (pc = pBigBase + 77 ∧ i = .free 1) ∨ (pc = pBigBase + 78 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 79 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 80 ∧ i = .branch 8 (pBigBase + 82)) ∨ (pc = pBigBase + 81 ∧ i = .jump (pBigBase + 87)) ∨
    (pc = pBigBase + 82 ∧ i = .const 2 7) ∨ (pc = pBigBase + 83 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 84 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 85 ∧ i = .protect 1) ∨
    (pc = pBigBase + 86 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 87 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 88 ∧ i = .branch 8 (pBigBase + 90)) ∨ (pc = pBigBase + 89 ∧ i = .jump (pBigBase + 94)) ∨
    (pc = pBigBase + 90 ∧ i = .const 2 7) ∨ (pc = pBigBase + 91 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 92 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 93 ∧ i = .revoke 1) ∨
    (pc = pBigBase + 94 ∧ i = .const 3 1) ∨ (pc = pBigBase + 95 ∧ i = .allocP 1 9 3 0 0) ∨
    (pc = pBigBase + 96 ∧ i = .branch 9 (pBigBase + 98)) ∨ (pc = pBigBase + 97 ∧ i = .jump (pBigBase + 100)) ∨
    (pc = pBigBase + 98 ∧ i = .const 3 1) ∨ (pc = pBigBase + 99 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 100 ∧ i = .const 3 1) ∨ (pc = pBigBase + 101 ∧ i = .allocP 1 9 3 0 0) ∨
    (pc = pBigBase + 102 ∧ i = .branch 9 (pBigBase + 104)) ∨ (pc = pBigBase + 103 ∧ i = .jump (pBigBase + 107)) ∨
    (pc = pBigBase + 104 ∧ i = .const 3 1) ∨ (pc = pBigBase + 105 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 106 ∧ i = .revoke 1) ∨ (pc = pBigBase + 107 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 108 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 109 ∧ i = .branch 8 (pBigBase + 111)) ∨ (pc = pBigBase + 110 ∧ i = .jump (pBigBase + 123)) ∨
    (pc = pBigBase + 111 ∧ i = .allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 112 ∧ i = .branch 8 (pBigBase + 114)) ∨ (pc = pBigBase + 113 ∧ i = .jump (pBigBase + 122)) ∨
    (pc = pBigBase + 114 ∧ i = .const 2 7) ∨ (pc = pBigBase + 115 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 116 ∧ i = .store 1 3 2 .sc 0 1 none) ∨ (pc = pBigBase + 117 ∧ i = .store 4 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 118 ∧ i = .ctEq 6 1 4) ∨ (pc = pBigBase + 119 ∧ i = .free 1) ∨
    (pc = pBigBase + 120 ∧ i = .free 4) ∨ (pc = pBigBase + 121 ∧ i = .jump (pBigBase + 123)) ∨
    (pc = pBigBase + 122 ∧ i = .free 1) ∨ (pc = pBigBase + 123 ∧ i = .send 0 6 0 0 true none) ∨
    (pc = pBigBase + 124 ∧ i = .const 5 7) ∨ (pc = pBigBase + 125 ∧ i = .const 6 0) ∨
    (pc = pBigBase + 126 ∧ i = .hash 7 5 6) ∨ (pc = pBigBase + 127 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 128 ∧ i = .allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 129 ∧ i = .branch 8 (pBigBase + 131)) ∨ (pc = pBigBase + 130 ∧ i = .jump (pBigBase + 134)) ∨
    (pc = pBigBase + 131 ∧ i = .const 2 7) ∨ (pc = pBigBase + 132 ∧ i = .mac 6 1 2 3) ∨
    (pc = pBigBase + 133 ∧ i = .free 1) ∨ (pc = pBigBase + 134 ∧ i = .fence .sc) ∨
    (pc = pBigBase + 135 ∧ i = .lock 0 0) ∨ (pc = pBigBase + 136 ∧ i = .unlock 0) ∨
    (pc = pBigBase + 137 ∧ i = .mark 0) ∨ (pc = pBigBase + 138 ∧ i = .require 0) ∨
    (pc = pBigBase + 139 ∧ i = .const 5 1) ∨ (pc = pBigBase + 140 ∧ i = .assert 5) ∨
    (pc = pBigBase + 141 ∧ i = .switchDomain 1) ∨ (pc = pBigBase + 142 ∧ i = .switchDomain 0) ∨
    (pc = pBigBase + 143 ∧ i = .ask 0) ∨ (pc = pBigBase + 144 ∧ i = .take 1 0) ∨
    (pc = pBigBase + 145 ∧ i = .msgPayload 2 1) ∨ (pc = pBigBase + 146 ∧ i = .send 0 2 0 0 false none) ∨
    (pc = pBigBase + 147 ∧ i = .stop)

/-- Every instruction of `p_big` below 29, by segment. -/
theorem pBig_instrCases_lo1 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 0 ≤ pc → pc < pBigBase + 29 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  have hrange : (pBigBase + 0 ≤ pc ∧ pc < pBigBase + 4) ∨ (pBigBase + 4 ≤ pc ∧ pc < pBigBase + 22) ∨
    (pBigBase + 22 ≤ pc ∧ pc < pBigBase + 27) ∨ (pBigBase + 27 ≤ pc ∧ pc < pBigBase + 29) := by omega
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · obtain h := pBig_instrCases_branch hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
  · obtain h := pBig_instrCases_cryptoWrap hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
  · obtain h := pBig_instrCases_allocFree1 hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
  · obtain h := pBig_instrCases_allocFail hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- Every instruction of `p_big` from 29 to below 52, by segment. -/
theorem pBig_instrCases_lo2 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 29 ≤ pc → pc < pBigBase + 52 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  have hrange : (pBigBase + 29 ≤ pc ∧ pc < pBigBase + 38) ∨ (pBigBase + 38 ≤ pc ∧ pc < pBigBase + 47) ∨
    (pBigBase + 47 ≤ pc ∧ pc < pBigBase + 52) := by omega
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · obtain h := pBig_instrCases_access hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
  · obtain h := pBig_instrCases_swap hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
  · obtain h := pBig_instrCases_allocFree2 hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- Every instruction of `p_big` from 52 to below 69, by segment. -/
theorem pBig_instrCases_lo3 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 52 ≤ pc → pc < pBigBase + 69 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  have hrange : (pBigBase + 52 ≤ pc ∧ pc < pBigBase + 60) ∨ (pBigBase + 60 ≤ pc ∧ pc < pBigBase + 69) := by omega
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · obtain h := pBig_instrCases_quarantine hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
  · obtain h := pBig_instrCases_erase hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

/-- Every instruction of `p_big` from 69 to below 86, by segment. -/
theorem pBig_instrCases_lo4 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 69 ≤ pc → pc < pBigBase + 86 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  have hrange : (pBigBase + 69 ≤ pc ∧ pc < pBigBase + 78) ∨ (pBigBase + 78 ≤ pc ∧ pc < pBigBase + 86) := by omega
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · obtain h := pBig_instrCases_persist hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
  · obtain h := pBig_instrCases_protect hM ⟨hlo, hhi⟩ hins
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      | ⟨rfl, rfl⟩
    all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)

end Gabbro.Core.Goal.M1.BigB
