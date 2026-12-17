module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Form
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The facts about a code model at `p_big` that the B legs read (assignment
  K3-BB1, as `MemFacts` at `p_mem`): the body elaborates at the 148 body
  addresses from `pBigBase` to the forms listed in `instrCases` — the branch
  segment, the cryptographic segment with its failure blocks, the allocation
  pairs each guarded by a status branch and a jump to the next segment, the
  allocation that always fails, and the remaining segments, ending in `stop`
  — every context enters at the base, no context is an outside party and none
  is a device, and the declarations are those of the header (`row 304` only,
  with the rows the code itself selects). The classification theorems are
  stated over these facts alone, so they stand when the text of `p_big`
  changes its header or its grant and share lines.
-/

/-- The facts about a code model at `p_big` that the B legs read. -/
structure PBigFacts (M : CodeModel) : Prop where
  codeEq : M.code p_big = elaborateText p_big
  elaborateEq : M.elaborate = elaborateText
  entryEq : ∀ c, (M.code p_big).entry c = pBigBase
  instrCases : ∀ pc i, (M.code p_big).instr pc = some i →
    (pc = pBigBase + 0 ∧ i = .const 5 1) ∨
    (pc = pBigBase + 1 ∧ i = .branch 5 (pBigBase + 3)) ∨
    (pc = pBigBase + 2 ∧ i = .arith .div 6 5 5) ∨
    (pc = pBigBase + 3 ∧ i = .arith .add 6 5 5) ∨
    (pc = pBigBase + 4 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 5 ∧ i = .allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 6 ∧ i = .branch 8 (pBigBase + 8)) ∨
    (pc = pBigBase + 7 ∧ i = .jump (pBigBase + 22)) ∨
    (pc = pBigBase + 8 ∧ i = .allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 9 ∧ i = .branch 8 (pBigBase + 11)) ∨
    (pc = pBigBase + 10 ∧ i = .jump (pBigBase + 21)) ∨
    (pc = pBigBase + 11 ∧ i = .allocS 3 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 12 ∧ i = .branch 8 (pBigBase + 14)) ∨
    (pc = pBigBase + 13 ∧ i = .jump (pBigBase + 20)) ∨
    (pc = pBigBase + 14 ∧ i = .crypto 1 (some 2) 3 none) ∨
    (pc = pBigBase + 15 ∧ i = .wrap 1 3) ∨
    (pc = pBigBase + 16 ∧ i = .free 1) ∨
    (pc = pBigBase + 17 ∧ i = .free 2) ∨
    (pc = pBigBase + 18 ∧ i = .free 3) ∨
    (pc = pBigBase + 19 ∧ i = .jump (pBigBase + 22)) ∨
    (pc = pBigBase + 20 ∧ i = .free 2) ∨
    (pc = pBigBase + 21 ∧ i = .free 1) ∨
    (pc = pBigBase + 22 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 23 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 24 ∧ i = .branch 8 (pBigBase + 26)) ∨
    (pc = pBigBase + 25 ∧ i = .jump (pBigBase + 27)) ∨
    (pc = pBigBase + 26 ∧ i = .free 1) ∨
    (pc = pBigBase + 27 ∧ i = .const 0 0) ∨
    (pc = pBigBase + 28 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 29 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 30 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 31 ∧ i = .branch 8 (pBigBase + 33)) ∨
    (pc = pBigBase + 32 ∧ i = .jump (pBigBase + 38)) ∨
    (pc = pBigBase + 33 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 34 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 35 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 36 ∧ i = .load 3 1 3 .sc 0 1) ∨
    (pc = pBigBase + 37 ∧ i = .free 1) ∨
    (pc = pBigBase + 38 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 39 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 40 ∧ i = .branch 8 (pBigBase + 42)) ∨
    (pc = pBigBase + 41 ∧ i = .jump (pBigBase + 47)) ∨
    (pc = pBigBase + 42 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 43 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 44 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 45 ∧ i = .swap 4 1 3 2 .sc 0 1) ∨
    (pc = pBigBase + 46 ∧ i = .free 1) ∨
    (pc = pBigBase + 47 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 48 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 49 ∧ i = .branch 8 (pBigBase + 51)) ∨
    (pc = pBigBase + 50 ∧ i = .jump (pBigBase + 52)) ∨
    (pc = pBigBase + 51 ∧ i = .free 1) ∨
    (pc = pBigBase + 52 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 53 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 54 ∧ i = .branch 8 (pBigBase + 56)) ∨
    (pc = pBigBase + 55 ∧ i = .jump (pBigBase + 60)) ∨
    (pc = pBigBase + 56 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 57 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 58 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 59 ∧ i = .quarantine 1) ∨
    (pc = pBigBase + 60 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 61 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 62 ∧ i = .branch 8 (pBigBase + 64)) ∨
    (pc = pBigBase + 63 ∧ i = .jump (pBigBase + 69)) ∨
    (pc = pBigBase + 64 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 65 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 66 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 67 ∧ i = .erase 1) ∨
    (pc = pBigBase + 68 ∧ i = .free 1) ∨
    (pc = pBigBase + 69 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 70 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 71 ∧ i = .branch 8 (pBigBase + 73)) ∨
    (pc = pBigBase + 72 ∧ i = .jump (pBigBase + 78)) ∨
    (pc = pBigBase + 73 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 74 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 75 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 76 ∧ i = .persist 1) ∨
    (pc = pBigBase + 77 ∧ i = .free 1) ∨
    (pc = pBigBase + 78 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 79 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 80 ∧ i = .branch 8 (pBigBase + 82)) ∨
    (pc = pBigBase + 81 ∧ i = .jump (pBigBase + 86)) ∨
    (pc = pBigBase + 82 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 83 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 84 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 85 ∧ i = .protect 1) ∨
    (pc = pBigBase + 86 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 87 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 88 ∧ i = .branch 8 (pBigBase + 90)) ∨
    (pc = pBigBase + 89 ∧ i = .jump (pBigBase + 94)) ∨
    (pc = pBigBase + 90 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 91 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 92 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 93 ∧ i = .revoke 1) ∨
    (pc = pBigBase + 94 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 95 ∧ i = .allocP 1 9 3 0 0) ∨
    (pc = pBigBase + 96 ∧ i = .branch 9 (pBigBase + 98)) ∨
    (pc = pBigBase + 97 ∧ i = .jump (pBigBase + 100)) ∨
    (pc = pBigBase + 98 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 99 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 100 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 101 ∧ i = .allocP 1 9 3 0 0) ∨
    (pc = pBigBase + 102 ∧ i = .branch 9 (pBigBase + 104)) ∨
    (pc = pBigBase + 103 ∧ i = .jump (pBigBase + 107)) ∨
    (pc = pBigBase + 104 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 105 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 106 ∧ i = .revoke 1) ∨
    (pc = pBigBase + 107 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 108 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 109 ∧ i = .branch 8 (pBigBase + 111)) ∨
    (pc = pBigBase + 110 ∧ i = .jump (pBigBase + 123)) ∨
    (pc = pBigBase + 111 ∧ i = .allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 112 ∧ i = .branch 8 (pBigBase + 114)) ∨
    (pc = pBigBase + 113 ∧ i = .jump (pBigBase + 122)) ∨
    (pc = pBigBase + 114 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 115 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 116 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 117 ∧ i = .store 4 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 118 ∧ i = .ctEq 6 1 4) ∨
    (pc = pBigBase + 119 ∧ i = .free 1) ∨
    (pc = pBigBase + 120 ∧ i = .free 4) ∨
    (pc = pBigBase + 121 ∧ i = .jump (pBigBase + 123)) ∨
    (pc = pBigBase + 122 ∧ i = .free 1) ∨
    (pc = pBigBase + 123 ∧ i = .send 0 6 0 0 true none) ∨
    (pc = pBigBase + 124 ∧ i = .const 5 7) ∨
    (pc = pBigBase + 125 ∧ i = .const 6 0) ∨
    (pc = pBigBase + 126 ∧ i = .hash 7 5 6) ∨
    (pc = pBigBase + 127 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 128 ∧ i = .allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 129 ∧ i = .branch 8 (pBigBase + 131)) ∨
    (pc = pBigBase + 130 ∧ i = .jump (pBigBase + 134)) ∨
    (pc = pBigBase + 131 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 132 ∧ i = .mac 6 1 2 3) ∨
    (pc = pBigBase + 133 ∧ i = .free 1) ∨
    (pc = pBigBase + 134 ∧ i = .fence .sc) ∨
    (pc = pBigBase + 135 ∧ i = .lock 0 0) ∨
    (pc = pBigBase + 136 ∧ i = .unlock 0) ∨
    (pc = pBigBase + 137 ∧ i = .mark 0) ∨
    (pc = pBigBase + 138 ∧ i = .require 0) ∨
    (pc = pBigBase + 139 ∧ i = .const 5 1) ∨
    (pc = pBigBase + 140 ∧ i = .assert 5) ∨
    (pc = pBigBase + 141 ∧ i = .switchDomain 1) ∨
    (pc = pBigBase + 142 ∧ i = .switchDomain 0) ∨
    (pc = pBigBase + 143 ∧ i = .ask 0) ∨
    (pc = pBigBase + 144 ∧ i = .take 1 0) ∨
    (pc = pBigBase + 145 ∧ i = .msgPayload 2 1) ∨
    (pc = pBigBase + 146 ∧ i = .send 0 2 0 0 false none) ∨
    (pc = pBigBase + 147 ∧ i = .stop)
  outsideF : ∀ c, (M.decl p_big).outside c = false
  qlabelF : ∀ q, (M.decl p_big).qlabel q = 0
  protocolF : ∀ ch, (M.decl p_big).protocol ch = none
  reachF : ∀ c, (M.decl p_big).reach c = none
  budgetF : ∀ d, (M.decl p_big).budget d = none
  memLimitF : ∀ d, (M.decl p_big).memLimit d = none
  holdLimitF : ∀ l, (M.decl p_big).holdLimit l = none
  recoverF : ∀ w, (M.decl p_big).recover w = true
  constDurationF : (M.decl p_big).constDuration = none
  deterministicF : (M.decl p_big).deterministic = false
  faultsF : (M.decl p_big).faults = none
  shareF : ∀ d, (M.decl p_big).share d = none
  clearanceF : ∀ c, (M.decl p_big).clearance c = 0
  domainsF : ∀ c, M.initDom p_big c = 0
  durableF : durableOfText p_big = none
  devicesF : devicesOfText p_big = []
  rowsFF : ∀ h, M.rowsHold p_big h → h.faults = false ∧ h.cpuFaults = false
  rowsPw : ∀ h, M.rowsHold p_big h → h.pageWords ≤ 512 ∧ h.pageWords ≠ 0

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
  have hs : pBigS[pc - pBigBase]? = some (Option.getD ((seg)[j]?) .stop) := by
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

/-- The facts bundle at `p_big` for a code model whose elaboration is the
    reference elaboration: the body instructions from `pBigS`, the declaration
    fields from `pBig_declAt`, and the hardware rows from the selected rows
    (row `304` for the page bound, row `3` for reliable memory, row `7` for
    reliable compute). -/
theorem pBigFacts_of_elaborate {M : CodeModel} (hM : M.elaborate = elaborateText) :
    PBigFacts M := by
  obtain ⟨ho, hq, hp, hr, hb, hm, hl, hrec, hcd, hf, hd, hs, -, hc, -, -, hdom, hdur, -⟩ :=
    pBig_declAt
  refine ⟨pBig_code_eq hM, hM, fun c => pBig_entry hM c, ?_, ho, hq, hp, hr, hb, hm, hl, hrec,
    hcd, hd, hf, hs, hc, hdom, hdur, pBig_devices, ?_, ?_⟩
  · intro pc i hins
    obtain ⟨hlo, hhi⟩ := pBig_instr_range hM hins
    rcases (show (pBigBase + 0 ≤ pc ∧ pc < pBigBase + 4) ∨ (pBigBase + 4 ≤ pc ∧ pc < pBigBase + 22) ∨
      (pBigBase + 22 ≤ pc ∧ pc < pBigBase + 27) ∨ (pBigBase + 27 ≤ pc ∧ pc < pBigBase + 29) ∨
      (pBigBase + 29 ≤ pc ∧ pc < pBigBase + 38) ∨ (pBigBase + 38 ≤ pc ∧ pc < pBigBase + 47) ∨
      (pBigBase + 47 ≤ pc ∧ pc < pBigBase + 52) ∨ (pBigBase + 52 ≤ pc ∧ pc < pBigBase + 60) ∨
      (pBigBase + 60 ≤ pc ∧ pc < pBigBase + 69) ∨ (pBigBase + 69 ≤ pc ∧ pc < pBigBase + 78) ∨
      (pBigBase + 78 ≤ pc ∧ pc < pBigBase + 86) ∨ (pBigBase + 86 ≤ pc ∧ pc < pBigBase + 94) ∨
      (pBigBase + 94 ≤ pc ∧ pc < pBigBase + 100) ∨ (pBigBase + 100 ≤ pc ∧ pc < pBigBase + 107) ∨
      (pBigBase + 107 ≤ pc ∧ pc < pBigBase + 123) ∨ (pBigBase + 123 ≤ pc ∧ pc < pBigBase + 124) ∨
      (pBigBase + 124 ≤ pc ∧ pc < pBigBase + 127) ∨ (pBigBase + 127 ≤ pc ∧ pc < pBigBase + 134) ∨
      (pBigBase + 134 ≤ pc ∧ pc < pBigBase + 135) ∨ (pBigBase + 135 ≤ pc ∧ pc < pBigBase + 137) ∨
      (pBigBase + 137 ≤ pc ∧ pc < pBigBase + 139) ∨ (pBigBase + 139 ≤ pc ∧ pc < pBigBase + 141) ∨
      (pBigBase + 141 ≤ pc ∧ pc < pBigBase + 143) ∨ (pBigBase + 143 ≤ pc ∧ pc < pBigBase + 147) ∨
      (pBigBase + 147 ≤ pc ∧ pc < pBigBase + 148) from by omega) with ⟨hlo, hhi⟩ |
      ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      | ⟨hlo, hhi⟩
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigBranchSeg) (off := 0)
        (fun j hj => pBigS_branch hj) hlo hhi hins
      have hjlen' : j < 4 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigCryptoWrapSeg) (off := 4)
        (fun j hj => pBigS_cryptoWrap hj) hlo hhi hins
      have hjlen' : j < 18 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM
        (seg := pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) (off := 22
        )
        (fun j hj => pBigS_allocFree1 hj) hlo hhi hins
      have hjlen' : j < 5 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigAllocFailSeg) (off := 27)
        (fun j hj => pBigS_allocFail hj) hlo hhi hins
      have hjlen' : j < 2 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigAccessSeg) (off := 29)
        (fun j hj => pBigS_access hj) hlo hhi hins
      have hjlen' : j < 9 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigSwapSeg) (off := 38)
        (fun j hj => pBigS_swap hj) hlo hhi hins
      have hjlen' : j < 9 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM
        (seg := pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) (off := 47
        )
        (fun j hj => pBigS_allocFree2 hj) hlo hhi hins
      have hjlen' : j < 5 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigQuarantineSeg) (off := 52)
        (fun j hj => pBigS_quarantine hj) hlo hhi hins
      have hjlen' : j < 8 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigEraseSeg) (off := 60)
        (fun j hj => pBigS_erase hj) hlo hhi hins
      have hjlen' : j < 9 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigPersistSeg) (off := 69)
        (fun j hj => pBigS_persist hj) hlo hhi hins
      have hjlen' : j < 9 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigProtectSeg) (off := 78)
        (fun j hj => pBigS_protect hj) hlo hhi hins
      have hjlen' : j < 8 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigRevokeSeg) (off := 86)
        (fun j hj => pBigS_revoke hj) hlo hhi hins
      have hjlen' : j < 8 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigGrantSeg) (off := 94)
        (fun j hj => pBigS_grant hj) hlo hhi hins
      have hjlen' : j < 6 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigShareSeg) (off := 100)
        (fun j hj => pBigS_share hj) hlo hhi hins
      have hjlen' : j < 7 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigCtEqSeg) (off := 107)
        (fun j hj => pBigS_ctEq hj) hlo hhi hins
      have hjlen' : j < 16 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigReleasedSeg) (off := 123)
        (fun j hj => pBigS_released hj) hlo hhi hins
      have hjlen' : j < 1 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigHashSeg) (off := 124)
        (fun j hj => pBigS_hash hj) hlo hhi hins
      have hjlen' : j < 3 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigMacSeg) (off := 127)
        (fun j hj => pBigS_mac hj) hlo hhi hins
      have hjlen' : j < 7 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigFenceSeg) (off := 134)
        (fun j hj => pBigS_fence hj) hlo hhi hins
      have hjlen' : j < 1 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigLockSeg) (off := 135)
        (fun j hj => pBigS_lock hj) hlo hhi hins
      have hjlen' : j < 2 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigMarkSeg) (off := 137)
        (fun j hj => pBigS_mark hj) hlo hhi hins
      have hjlen' : j < 2 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigAssertSeg) (off := 139)
        (fun j hj => pBigS_assert hj) hlo hhi hins
      have hjlen' : j < 2 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigSwitchSeg) (off := 141)
        (fun j hj => pBigS_switch hj) hlo hhi hins
      have hjlen' : j < 2 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigAuthSeg) (off := 143)
        (fun j hj => pBigS_auth hj) hlo hhi hins
      have hjlen' : j < 4 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
    · obtain ⟨j, hjpc, hjlen, hieq⟩ := pBig_instrCases_at hM (seg := pBigTailSeg) (off := 147)
        (fun j hj => pBigS_tail hj) hlo hhi hins
      have hjlen' : j < 1 := hjlen
      subst hieq; subst hjpc
      interval_cases j
      all_goals repeat (first | (apply Or.inl; refine ⟨rfl, ?_⟩; rfl) | apply Or.inr | exact ⟨rfl, rfl⟩)
  · intro h hrows
    have hmac : ∃ pc r k d pu, (M.code p_big).instr pc = some (.mac r k d pu) := by
      have hs : pBigS[132]? = some (.mac (.num 6) (.num 1) (.num 2) 3) := by
        rw [pBigS_mac (show (5 : Nat) < 7 by omega)]
        simp only [pBigMacSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact ⟨pBigBase + 132, 6, 1, 2, 3, hh⟩
    have hct : ∃ pc r a b, (M.code p_big).instr pc = some (.ctEq r a b) := by
      have hs : pBigS[118]? = some (.ctEq (.num 6) (.num 1) (.num 4)) := by
        rw [pBigS_ctEq (show (11 : Nat) < 16 by omega)]
        simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact ⟨pBigBase + 118, 6, 1, 4, hh⟩
    have hblindEq : ((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false =
        false := by
      rw [pBig_text.2.2.1]
      rfl
    have hblind : ¬ (((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false =
        true) := by
      rw [hblindEq]
      exact Bool.false_ne_true
    have hrowsEq : M.rowsOf p_big = [304] ++ [5, 10, 12, 15] ++ [5, 15] ++ [] ++ [7] ++ [3] := by
      simp only [CodeModel.rowsOf, pBig_text.2.1, if_pos (Or.inl hmac), if_pos hct,
        hblind, if_pos hf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have h3m : 3 ∈ M.rowsOf p_big := by
      rw [hrowsEq]
      exact List.mem_append_right _ List.mem_cons_self
    have h7m : 7 ∈ M.rowsOf p_big := by
      rw [hrowsEq]
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ List.mem_cons_self)))
    exact ⟨hrows.1 3 h3m, hrows.1 7 h7m⟩
  · intro h hrows
    have h304m : 304 ∈ M.rowsOf p_big := by
      simp only [CodeModel.rowsOf, pBig_text.2.1, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      exact Or.inl rfl
    have hbound : h.pageWords ≤ 2 ^ (304 / 32) := hrows.1 304 h304m
    obtain ⟨k, hk⟩ := hrows.2.1.2.1
    exact ⟨by omega, by rw [hk]; exact pow_pos (by omega) k⟩

end Gabbro.Core.Goal.M1.BigB
