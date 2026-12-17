module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Form

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The facts about a code model at `p_big` that the B legs read (assignment
  K3-BB1, as `MemFacts` at `p_mem`): the body elaborates at the 110 body
  addresses from `pBigBase` to the forms listed in `instrCases` — the branch
  segment, the cryptographic segment, the allocation pairs and the remaining
  one-form segments, ending in `stop` — every context enters at the base, no
  context is an outside party and none is a device, and the declarations are
  those of the header (`row 304` only, with the rows the code itself selects).
  The classification theorems are stated over these facts alone, so they stand
  when the text of `p_big` changes its header or its grant and share lines.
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
    (pc = pBigBase + 5 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 6 ∧ i = .alloc 2 0 0 2 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 7 ∧ i = .alloc 3 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 8 ∧ i = .crypto 1 (some 2) 3 none) ∨
    (pc = pBigBase + 9 ∧ i = .wrap 1 3) ∨
    (pc = pBigBase + 10 ∧ i = .free 1) ∨
    (pc = pBigBase + 11 ∧ i = .free 2) ∨
    (pc = pBigBase + 12 ∧ i = .free 3) ∨
    (pc = pBigBase + 13 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 14 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 15 ∧ i = .free 1) ∨
    (pc = pBigBase + 16 ∧ i = .const 0 0) ∨
    (pc = pBigBase + 17 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 18 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 19 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 20 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 21 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 22 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 23 ∧ i = .load 3 1 3 .sc 0 1) ∨
    (pc = pBigBase + 24 ∧ i = .free 1) ∨
    (pc = pBigBase + 25 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 26 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 27 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 28 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 29 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 30 ∧ i = .swap 4 1 3 2 .sc 0 1) ∨
    (pc = pBigBase + 31 ∧ i = .free 1) ∨
    (pc = pBigBase + 32 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 33 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 34 ∧ i = .free 1) ∨
    (pc = pBigBase + 35 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 36 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 37 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 38 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 39 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 40 ∧ i = .quarantine 1) ∨
    (pc = pBigBase + 41 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 42 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 43 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 44 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 45 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 46 ∧ i = .erase 1) ∨
    (pc = pBigBase + 47 ∧ i = .free 1) ∨
    (pc = pBigBase + 48 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 49 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 50 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 51 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 52 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 53 ∧ i = .persist 1) ∨
    (pc = pBigBase + 54 ∧ i = .free 1) ∨
    (pc = pBigBase + 55 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 56 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 57 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 58 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 59 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 60 ∧ i = .protect 1) ∨
    (pc = pBigBase + 61 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 62 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 63 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 64 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 65 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 66 ∧ i = .revoke 1) ∨
    (pc = pBigBase + 67 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 68 ∧ i = .allocP 1 9 3 0 0) ∨
    (pc = pBigBase + 69 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 70 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 71 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 72 ∧ i = .allocP 1 9 3 0 0) ∨
    (pc = pBigBase + 73 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 74 ∧ i = .const 3 1) ∨
    (pc = pBigBase + 75 ∧ i = .revoke 1) ∨
    (pc = pBigBase + 76 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 77 ∧ i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 78 ∧ i = .alloc 4 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 79 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 80 ∧ i = .const 3 0) ∨
    (pc = pBigBase + 81 ∧ i = .store 1 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 82 ∧ i = .store 4 3 2 .sc 0 1 none) ∨
    (pc = pBigBase + 83 ∧ i = .ctEq 6 1 4) ∨
    (pc = pBigBase + 84 ∧ i = .free 1) ∨
    (pc = pBigBase + 85 ∧ i = .free 4) ∨
    (pc = pBigBase + 86 ∧ i = .send 0 6 0 0 true none) ∨
    (pc = pBigBase + 87 ∧ i = .const 5 7) ∨
    (pc = pBigBase + 88 ∧ i = .const 6 0) ∨
    (pc = pBigBase + 89 ∧ i = .hash 7 5 6) ∨
    (pc = pBigBase + 90 ∧ i = .const 0 512) ∨
    (pc = pBigBase + 91 ∧ i = .alloc 1 0 0 1 3 (fun _ => some (0, 1)) false) ∨
    (pc = pBigBase + 92 ∧ i = .const 2 7) ∨
    (pc = pBigBase + 93 ∧ i = .mac 6 1 2 3) ∨
    (pc = pBigBase + 94 ∧ i = .free 1) ∨
    (pc = pBigBase + 95 ∧ i = .fence .sc) ∨
    (pc = pBigBase + 96 ∧ i = .lock 0 0) ∨
    (pc = pBigBase + 97 ∧ i = .lock 0 0) ∨
    (pc = pBigBase + 98 ∧ i = .unlock 0) ∨
    (pc = pBigBase + 99 ∧ i = .mark 0) ∨
    (pc = pBigBase + 100 ∧ i = .require 0) ∨
    (pc = pBigBase + 101 ∧ i = .const 5 1) ∨
    (pc = pBigBase + 102 ∧ i = .assert 5) ∨
    (pc = pBigBase + 103 ∧ i = .switchDomain 1) ∨
    (pc = pBigBase + 104 ∧ i = .switchDomain 0) ∨
    (pc = pBigBase + 105 ∧ i = .ask 0) ∨
    (pc = pBigBase + 106 ∧ i = .take 1 0) ∨
    (pc = pBigBase + 107 ∧ i = .msgPayload 2 1) ∨
    (pc = pBigBase + 108 ∧ i = .send 0 2 0 0 false none) ∨
    (pc = pBigBase + 109 ∧ i = .stop)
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

end Gabbro.Core.Goal.M1.BigB
