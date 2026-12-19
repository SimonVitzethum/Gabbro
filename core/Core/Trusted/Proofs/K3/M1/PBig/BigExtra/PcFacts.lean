module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Program-counter facts about `p_big` used by the reachable invariant: every
  jump or branch target of the text is at most `pBigBase + 142` (the second
  domain switch stands at `pBigBase + 142`; the authenticate segment and the
  stop follow by fallthrough), the instructions at the tail addresses, and
  the instruction succession of one `Exec` step. Together they bound how the
  program counter can reach `pBigBase + 143` and beyond: only by fallthrough
  from `pBigBase + 142` or from beyond.
-/

/-- Every jump or branch target in the body of `p_big` is at most
    `pBigBase + 142`. -/
theorem pBigS_target_le {s : Stmt} (hs : s ∈ pBigS) {t : Nat}
    (ht : s = .jump t ∨ ∃ r, s = .branch r t) : t ≤ pBigBase + 142 := by
  simp only [pBigS, pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
    pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg,
    pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg,
    pBigMacSeg, pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg,
    pBigAuthSeg, pBigTailSeg, allocPairBody, allocOpBody, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  repeat' (try rcases hs with rfl | hs)
  all_goals
    first
      | cases hs
      | (rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega)

/-- The form at a body address whose elaboration is a jump: a jump form. -/
theorem pBigS_of_jump_instr {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc t : Nat} (hins : (M.code p_big).instr pc = some (.jump t)) :
    ∃ s, s ∈ pBigS ∧ s = .jump t := by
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
  cases s0 <;> simp only [elaborateStmt] at hins
  all_goals
    first
      | exact absurd hins (by simp)
      | (injection hins with hins; refine ⟨_, hs0mem, ?_⟩; rw [hins])

/-- The form at a body address whose elaboration is a branch: a branch form. -/
theorem pBigS_of_branch_instr {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc r t : Nat} (hins : (M.code p_big).instr pc = some (.branch r t)) :
    ∃ s, s ∈ pBigS ∧ ∃ r0, s = .branch r0 t := by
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
  cases s0 <;> simp only [elaborateStmt, elaborateOperand] at hins
  all_goals
    first
      | exact absurd hins (by simp)
      | (injection hins with h1' h2'; refine ⟨_, hs0mem, _, ?_⟩; rw [h2'])

/-- Every jump target of `p_big` is at most `pBigBase + 142`. -/
theorem pBig_instr_jump_target_le {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc t : Nat} (hins : (M.code p_big).instr pc = some (.jump t)) :
    t ≤ pBigBase + 142 := by
  obtain ⟨s, hs, rfl⟩ := pBigS_of_jump_instr hM hins
  exact pBigS_target_le hs (Or.inl rfl)

/-- Every branch target of `p_big` is at most `pBigBase + 142`. -/
theorem pBig_instr_branch_target_le {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc r t : Nat} (hins : (M.code p_big).instr pc = some (.branch r t)) :
    t ≤ pBigBase + 142 := by
  obtain ⟨s, hs, r0, rfl⟩ := pBigS_of_branch_instr hM hins
  exact pBigS_target_le hs (Or.inr ⟨r0, rfl⟩)

/-- The instruction at `pBigBase + 142` of `p_big` is the second domain switch. -/
theorem pBig_instr_142 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    (M.code p_big).instr (pBigBase + 142) = some (.switchDomain 0) := by
  rw [pBig_code_eq hM]
  have hs : pBigS[141 + 1]? = some (.switchDomain 0) := by
    rw [pBigS_switch (show (1 : Nat) < 2 by omega)]
    simp only [pBigSwitchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hh := pBig_instr_at hM hs
  simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
  exact hh

/-- The instruction at `pBigBase + 143` of `p_big` is the authenticate ask. -/
theorem pBig_instr_143 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    (M.code p_big).instr (pBigBase + 143) = some (.ask 0) := by
  rw [pBig_code_eq hM]
  have hs : pBigS[143 + 0]? = some (.ask (.num 0)) := by
    rw [pBigS_auth (show (0 : Nat) < 4 by omega)]
    simp only [pBigAuthSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hh := pBig_instr_at hM hs
  simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
  exact hh

/-- The instruction at `pBigBase + 144` of `p_big` is the authenticate take. -/
theorem pBig_instr_144 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    (M.code p_big).instr (pBigBase + 144) = some (.take 1 0) := by
  rw [pBig_code_eq hM]
  have hs : pBigS[143 + 1]? = some (.take (.num 1) (.num 0)) := by
    rw [pBigS_auth (show (1 : Nat) < 4 by omega)]
    simp only [pBigAuthSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hh := pBig_instr_at hM hs
  simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
  exact hh

/-- The instruction at `pBigBase + 145` of `p_big` is the message payload. -/
theorem pBig_instr_145 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    (M.code p_big).instr (pBigBase + 145) = some (.msgPayload 2 1) := by
  rw [pBig_code_eq hM]
  have hs : pBigS[143 + 2]? = some (.msgPayload (.num 2) (.num 1)) := by
    rw [pBigS_auth (show (2 : Nat) < 4 by omega)]
    simp only [pBigAuthSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hh := pBig_instr_at hM hs
  simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
  exact hh

/-- The instruction at `pBigBase + 146` of `p_big` is the authenticate send. -/
theorem pBig_instr_146 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    (M.code p_big).instr (pBigBase + 146) = some (.send 0 2 0 0 false none) := by
  rw [pBig_code_eq hM]
  have hs : pBigS[143 + 3]? = some (.send (.num 0) (.num 2) 0 0 false none) := by
    rw [pBigS_auth (show (3 : Nat) < 4 by omega)]
    simp only [pBigAuthSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hh := pBig_instr_at hM hs
  simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
  exact hh

/-- The instruction at `pBigBase + 147` of `p_big` is the stop. -/
theorem pBig_instr_147 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    (M.code p_big).instr (pBigBase + 147) = some (.stop) := by
  rw [pBig_code_eq hM]
  have hs : pBigS[147 + 0]? = some (.stop) := by
    rw [pBigS_tail (show (0 : Nat) < 1 by omega)]
    simp only [pBigTailSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hh := pBig_instr_at hM hs
  simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
  exact hh

/-- The program counter after one instruction execution: the next address, the
    same address, or a jump or branch target. -/
theorem exec_succPc {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step} {l' : Ctl}
    (hexec : Exec hw s c l d tl i r l') :
    l'.pc = l.pc + 1 ∨ l'.pc = l.pc ∨ (∃ t, i = .jump t ∧ l'.pc = t) ∨
      (∃ r0 t, i = .branch r0 t ∧ l'.pc = t) := by
  cases hexec <;>
    first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))

/-- How the program counter of context `0` can first reach `pBigBase + 143`:
    only from `pBigBase + 142` or beyond. -/
theorem pBig_succPc_ge_143 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hc : h.cpuFaults = false) (hf : h.faults = false)
    {u : CSys} (hu : PBigInv u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code p_big) (M.decl p_big) h u e v)
    (hge : pBigBase + 143 ≤ (v.ctl 0).pc) : pBigBase + 142 ≤ (u.ctl 0).pc := by
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := pBig_ctx_eq_zero hu hstarted
    subst hc0
    rename_i iS rS lS
    have hsucc := exec_succPc hexec
    change pBigBase + 143 ≤ lS.pc at hge
    have hjoin : (((u.ctl 0).atJoin (M.code p_big))).pc = (u.ctl 0).pc :=
      (atJoin_fields).1
    rcases hsucc with h1 | h1 | ⟨t, hit, h1⟩ | ⟨r0, t, hit, h1⟩
    · omega
    · omega
    · have hinstr2 : (M.code p_big).instr (u.ctl 0).pc = some (.jump t) := by
        rw [hit] at hinstr
        exact hinstr
      have ht := pBig_instr_jump_target_le hM hinstr2
      omega
    · have hinstr2 : (M.code p_big).instr (u.ctl 0).pc = some (.branch r0 t) := by
        rw [hit] at hinstr
        exact hinstr
      have ht := pBig_instr_branch_target_le hM hinstr2
      omega
  | env houtStep =>
    rcases outsideStep_pBig_class hf hu.started hu.devPending houtStep with
      (⟨c, m, rfl, hc0, -, -⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      change pBigBase + 143 ≤ (u.ctl 0).pc at hge
      omega
    · change pBigBase + 143 ≤ (M.code p_big).entry 0 at hge
      have hentry : (M.code p_big).entry 0 = pBigBase := pBig_entry hM 0
      omega
    · change pBigBase + 143 ≤ (u.ctl 0).pc at hge
      omega
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    change pBigBase + 143 ≤ (u.ctl 0).pc at hge
    omega
  | noise htouches =>
    change pBigBase + 143 ≤ (u.ctl 0).pc at hge
    omega
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1
