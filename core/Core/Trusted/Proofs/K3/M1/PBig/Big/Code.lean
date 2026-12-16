module

public import Core.Trusted.Proofs.K3.M1.PBig.Big
public import Core.Trusted.Goal.Statement

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Code and declaration facts of `p_big` under a model whose elaboration is pinned to
  `elaborateText` (assignment K3-W3): no devices, entry at the first body address, no
  instruction at a header address or past the body, and the declaration fields read off
  the concrete header (switches, the release of channel `0`, and context `1` outside
  with clearance `0`).
-/

/-- The header of `p_big` has six lines. -/
theorem pBigD_length : pBigD.length = 6 := by
  simp only [pBigD, List.length_cons, List.length_nil]

/-- The body of `p_big` has 110 forms. -/
theorem pBigS_length : pBigS.length = 110 := by
  simp only [pBigS, pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
    pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
    pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg,
    pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg,
    pBigSwitchSeg, pBigAuthSeg, pBigTailSeg, allocPairBody, allocOpBody, List.length_append,
    List.length_cons, List.length_nil, Nat.reduceAdd]

/-- `p_big` declares no device. -/
theorem pBig_devices : devicesOfText p_big = [] := by
  simp only [p_big, devicesOfText_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
  simp only [pBigD]
  rfl

/-- Under the pinning `M.elaborate = elaborateText`, the code of `p_big` is its elaboration. -/
theorem pBig_code_eq {M : CodeModel} (hM : M.elaborate = elaborateText) :
    M.code p_big = elaborateText p_big := by
  simp only [CodeModel.code, hM, pBig_devices, Gabbro.Core.LibAB.withDevices]

/-- Every context enters `p_big` at the first body address, the base address. -/
theorem pBig_entry {M : CodeModel} (hM : M.elaborate = elaborateText) (c : Ctx) :
    (M.code p_big).entry c = pBigBase := by
  rw [pBig_code_eq hM]
  have hfind : (pBigD.filterMap fun d => match d with | .entry c l => some (c, l) | _ => none).find?
      (fun e => e.1 == c) = none := by
    simp only [pBigD]
    rfl
  simp only [p_big, entry_printTextOf_default pBig_declPrintable pBig_textOk pBig_ne c hfind,
    pBigBase, pBigD_length]

/-- No header address of `p_big` holds an instruction. -/
theorem pBig_instr_header {M : CodeModel} (hM : M.elaborate = elaborateText) {j : Nat}
    (hj : j < pBigBase) : (M.code p_big).instr j = none := by
  rw [pBig_code_eq hM]
  have hj' : j < pBigD.length := hj
  simp only [p_big, elaborateText_printTextOf_instr_header pBig_textOk pBig_ne hj']

/-- No address past the body of `p_big` holds an instruction. -/
theorem pBig_instr_beyond {M : CodeModel} (hM : M.elaborate = elaborateText) {pc : Nat}
    (hpc : pBigBase + 110 ≤ pc) : (M.code p_big).instr pc = none := by
  rw [pBig_code_eq hM]
  have hlen : (placed p_big).length = pBigBase + 110 := by
    simp only [p_big, placed_printTextOf pBig_textOk pBig_ne, List.length_map, List.length_range,
      pBigBase, pBigD_length, pBigS_length]
  simp only [elaborateText]
  rw [List.getElem?_eq_none_iff.mpr (by omega : (placed p_big).length ≤ pc)]
  simp only [Option.bind_none]

/-- The instruction of `p_big` at a body address is the elaboration of its form there. -/
theorem pBig_instr_at {M : CodeModel} (hM : M.elaborate = elaborateText) {i : Nat} {s : Stmt}
    (hs : pBigS[i]? = some s) :
    (M.code p_big).instr (pBigBase + i) = some (elaborateStmt (namedRegs p_big) s) := by
  rw [pBig_code_eq hM]
  exact pBig_code i s hs

/-- An instruction of `p_big` stands at a body address. -/
theorem pBig_instr_range {M : CodeModel} (hM : M.elaborate = elaborateText) {pc : Nat}
    {ins : Instr} (h : (M.code p_big).instr pc = some ins) :
    pBigBase ≤ pc ∧ pc ≤ pBigBase + 109 := by
  by_cases h3 : pc < pBigBase
  · rw [pBig_instr_header hM h3] at h
    cases h
  · by_cases h113 : pBigBase + 110 ≤ pc
    · rw [pBig_instr_beyond hM h113] at h
      cases h
    · omega

/-- The declarations of `p_big`: context `1` outside, every other context not, at label
    `0`, with no protocol, reach, budget or limit, recovery everywhere, no constant
    duration, no faults and no determinism flag. -/
theorem pBig_declAt : ((Decl.ofText p_big).outside 1 = true ∧
    (∀ c, c ≠ 1 → (Decl.ofText p_big).outside c = false)) ∧
    (∀ q, (Decl.ofText p_big).qlabel q = 0) ∧ (∀ ch, (Decl.ofText p_big).protocol ch = none) ∧
    (∀ c, (Decl.ofText p_big).reach c = none) ∧ (∀ d, (Decl.ofText p_big).budget d = none) ∧
    (∀ d, (Decl.ofText p_big).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_big).holdLimit l = none) ∧ (∀ w, (Decl.ofText p_big).recover w = true) ∧
    (Decl.ofText p_big).constDuration = none ∧ (Decl.ofText p_big).faults = none ∧
    (Decl.ofText p_big).deterministic = false ∧ (∀ c, (Decl.ofText p_big).share c = none) ∧
    (∀ ch, (Decl.ofText p_big).level ch = 0) ∧ (∀ c, (Decl.ofText p_big).clearance c = 0) ∧
    (∀ ch, (Decl.ofText p_big).session ch = none) ∧ (∀ c, (Decl.ofText p_big).device c = false) ∧
    (∀ c, domainsOfText p_big c = 0) ∧ durableOfText p_big = none ∧
    (∀ c, deviceCtx p_big c = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [p_big, decl_outside_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
      simp only [pBigD]
      rfl
    · intro c hc
      have hbeq : ((1 : Nat) == c) = false := by
        cases hcb : (1 : Nat) == c with
        | false => rfl
        | true =>
          have heq := beq_iff_eq.mp hcb
          exact absurd heq.symm hc
      simp only [p_big, decl_outside_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
      simp only [pBigD, List.any_cons, List.any_nil, hbeq, Bool.false_or]
  · intro q
    simp only [p_big, decl_qlabel_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro ch
    simp only [p_big, decl_protocol_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro c
    simp only [p_big, decl_reach_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro d
    simp only [p_big, decl_budget_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro d
    simp only [p_big, decl_memLimit_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro l
    simp only [p_big, decl_holdLimit_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro w
    simp only [p_big, decl_recover_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · simp only [p_big, decl_constDuration_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · simp only [p_big, decl_faults_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · simp only [p_big, decl_deterministic_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro c
    simp only [p_big, decl_share_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro ch
    simp only [p_big, decl_level_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro c
    simp only [p_big, decl_clearance_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD, List.foldl_cons, List.foldl_nil]
    by_cases hc : (1 : Nat) = c
    · rw [if_pos hc]
    · rw [if_neg hc]
  · intro ch
    simp only [p_big, decl_session_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro c
    simp only [p_big, decl_device_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · intro c
    simp only [p_big, domainsOfText_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    simp only [pBigD]
    rfl
  · exact pBig_text.2.2.2.2
  · intro c
    simp only [deviceCtx, pBig_devices]
    rfl

end Gabbro.Core.Goal.M1
