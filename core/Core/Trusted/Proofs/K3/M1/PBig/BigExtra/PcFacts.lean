module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.PcTarget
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
  generalize hgen : (v.ctl 0).pc = y at hge
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := pBig_ctx_eq_zero hu hstarted
    subst hc0
    rename_i iS rS lS
    have hsucc := exec_succPc hexec
    have hpcv : ((⟨Step.apply (applyOpt u.ref rS) (.tick 0
        (h.dur iS (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) iS)) iS.readsArrival),
        upd u.ctl 0 lS,
        upd u.uarch (h.timingCell (u.ref.dom 0))
          (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) iS (touchOf (u.ctl 0) lS iS)),
        u.timeline ++ [(0, (applyOpt u.ref rS).dom 0,
          h.dur iS (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) iS))]⟩ : CSys).ctl 0).pc =
        lS.pc := by
      simp only [updAtSelf]
    rw [hpcv] at hgen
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
      have hpcv : ((⟨Step.apply u.ref (.recv 0 m),
          afterOutside (M.code p_big) (.recv 0 m) u.ctl, u.uarch, u.timeline⟩ : CSys).ctl 0).pc =
          (u.ctl 0).pc := by
        simp only [afterOutside]
      omega
    · have hpcv : ((⟨Step.apply u.ref .crash,
          afterOutside (M.code p_big) .crash u.ctl, u.uarch, u.timeline⟩ : CSys).ctl 0).pc =
          (M.code p_big).entry 0 := by
        simp only [afterOutside, Ctl.init]
      have hentry : (M.code p_big).entry 0 = pBigBase := pBig_entry hM 0
      omega
    · have hpcv : ((⟨Step.apply u.ref (.writeBack l),
          afterOutside (M.code p_big) (.writeBack l) u.ctl, u.uarch, u.timeline⟩ : CSys).ctl 0).pc =
          (u.ctl 0).pc := by
        simp only [afterOutside]
      omega
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := pBig_ctx_eq_zero hu hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    have hpcv : ((⟨(Step.spec 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS).apply u.ref,
        u.ctl, upd u.uarch (h.timingCell (u.ref.dom 0)) wS,
        u.timeline ++ [(0, u.ref.dom 0, dsS)]⟩ : CSys).ctl 0).pc = (u.ctl 0).pc := rfl
    omega
  | noise htouches =>
    rename_i cellS wS
    have hpcv : ((⟨u.ref, u.ctl, upd u.uarch cellS wS, u.timeline⟩ : CSys).ctl 0).pc =
        (u.ctl 0).pc := rfl
    omega
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1
