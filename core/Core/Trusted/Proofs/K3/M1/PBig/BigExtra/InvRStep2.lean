module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.InvRStep
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.PcFacts

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Preservation of the lock fields and the held-tail field of the reachable
  invariant at `p_big`: lock steps touch lock `0` only (the only lock the
  text names), a crash clears locks and tickets but keeps the rank, and the
  held handles stay empty from the authenticate segment on because the
  second domain switch clears them, the tail instructions allocate nothing,
  and the program counter reaches the tail only by fallthrough.
-/

/-- The lock fields stay at lock `0` along a classified step. -/
theorem pBigInvR_locks_step {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u : CSys} (hu : PBigInv u)
    (hlocks : ∀ l, l ≠ 0 → u.ref.locks l = none)
    (hlrank : u.ref.lockRank 0 = none ∨ u.ref.lockRank 0 = some 0)
    (hticket : ∀ l, l ≠ 0 → u.ref.ticket 0 l = none)
    {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code p_big) (M.decl p_big) h u e v) :
    (∀ l, l ≠ 0 → v.ref.locks l = none) ∧
    (v.ref.lockRank 0 = none ∨ v.ref.lockRank 0 = some 0) ∧
    (∀ l, l ≠ 0 → v.ref.ticket 0 l = none) := by
  obtain ⟨-, -, hform⟩ := cstep_pBig_class hM hc hf hpw hu hstep
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := pBig_ctx_eq_zero hu hstarted
    subst hc0
    rename_i iS rS lS
    cases rS with
    | none => exact ⟨hlocks, hlrank, hticket⟩
    | some st0 =>
      have hf0 : PBigForm u.ref st0 := hform st0 (by
        simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
          List.append_assoc, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl True.intro)
      rcases hf0 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
        ⟨c', pc', n', cell', w', sc', ds', heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq |
        ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
        ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
        ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
        ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
        ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
        ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
        ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest', dcell', dcap', heq, -⟩ |
        ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq |
        ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
      cases heq
      all_goals
        first
          | exact ⟨hlocks, hlrank, hticket⟩
          | refine ⟨?_, ?_, ?_⟩
            · intro l hl
              show (upd u.ref.locks 0 (some (0, 0))) l = none
              rw [updAtOther _ _ hl]
              exact hlocks l hl
            · exact Or.inr (by
                show (upd u.ref.lockRank 0 (some 0)) 0 = some 0
                rw [updAtSelf])
            · intro l hl
              show ((upd u.ref.ticket 0 (upd (u.ref.ticket 0) 0 none)) 0) l = none
              rw [updAtSelf, updAtOther _ _ hl]
              exact hticket l hl
          | refine ⟨hlocks, hlrank, ?_⟩
            intro l hl
            show ((upd u.ref.ticket 0 (upd (u.ref.ticket 0) 0
              (some (u.ref.nextTicket 0)))) 0) l = none
            rw [updAtSelf, updAtOther _ _ hl]
            exact hticket l hl
          | refine ⟨?_, hlrank, hticket⟩
            intro l hl
            show (if l = 0 ∧ (u.ref.locks 0).map Prod.fst = some 0 then none
              else u.ref.locks l) = none
            rw [if_neg (fun hh => hl hh.1)]
            exact hlocks l hl
          | refine ⟨?_, hlrank, ?_⟩
            · intro l _
              rfl
            · intro l _
              rfl
  | env houtStep =>
    rcases outsideStep_pBig_class hf hu.started hu.devPending houtStep with
      (⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩)
    · exact ⟨hlocks, hlrank, hticket⟩
    · refine ⟨?_, hlrank, ?_⟩
      · intro l _
        rfl
      · intro l _
        rfl
    · exact ⟨hlocks, hlrank, hticket⟩
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    exact ⟨hlocks, hlrank, hticket⟩
  | noise htouches =>
    exact ⟨hlocks, hlrank, hticket⟩
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- One instruction execution from the authenticate segment on keeps the
    held handles empty: the second domain switch (the only step that can
    first reach the segment end) clears them, the tail instructions
    allocate nothing, and the program counter reaches the tail only by
    fallthrough from the switch. -/
theorem pBigInvR_heldTail_exec {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} {u : CSys} (hu : PBigInv u)
    (hheld0 : pBigBase + 143 ≤ (u.ctl 0).pc → u.ref.held 0 = [])
    {i : Instr} {r : Option Step} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    (hinstr : (M.code p_big).instr (u.ctl 0).pc = some i)
    (hexec : Exec h u.ref 0 (((u.ctl 0).atJoin (M.code p_big))) d tl i r l)
    (hge : pBigBase + 143 ≤ l.pc) :
    (applyOpt u.ref r).held 0 = [] := by
  by_cases h142 : (u.ctl 0).pc = pBigBase + 142
  · rw [h142] at hinstr
    rw [pBig_instr_142 hM] at hinstr
    simp only [Option.some.injEq] at hinstr
    subst hinstr
    cases hexec
    exact rfl
  · by_cases hge3 : pBigBase + 143 ≤ (u.ctl 0).pc
    · have hpcases : (u.ctl 0).pc = pBigBase + 143 ∨ (u.ctl 0).pc = pBigBase + 144 ∨
          (u.ctl 0).pc = pBigBase + 145 ∨ (u.ctl 0).pc = pBigBase + 146 ∨
          (u.ctl 0).pc = pBigBase + 147 := by
        have hr := hu.pcRange
        omega
      rcases hpcases with hpc | hpc | hpc | hpc | hpc
      · rw [hpc] at hinstr
        rw [pBig_instr_143 hM] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        exact hheld0 hge3
      · rw [hpc] at hinstr
        rw [pBig_instr_144 hM] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        exact hheld0 hge3
      · rw [hpc] at hinstr
        rw [pBig_instr_145 hM] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        exact hheld0 hge3
      · rw [hpc] at hinstr
        rw [pBig_instr_146 hM] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        exact hheld0 hge3
      · rw [hpc] at hinstr
        rw [pBig_instr_147 hM] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        exact rfl
    · have hsucc := exec_succPc hexec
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

/-- An outside step from the authenticate segment on keeps the held
    handles empty: a receive or a write-back does not change the program
    counter, and a crash restarts at the entry. -/
theorem pBigInvR_heldTail_env {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hf : h.faults = false)
    {u : CSys} (hu : PBigInv u)
    (hheld0 : pBigBase + 143 ≤ (u.ctl 0).pc → u.ref.held 0 = [])
    {r : Step}
    (hr : OutsideStep (M.decl p_big) h h.confined h.faults h.crashes u.ref r)
    (hge : pBigBase + 143 ≤ (afterOutside (M.code p_big) r u.ctl 0).pc) :
    (r.apply u.ref).held 0 = [] := by
  revert hge
  rcases outsideStep_pBig_class hf hu.started hu.devPending hr with
    (⟨c, m, rfl, hc0, -, -⟩ | rfl | ⟨l, rfl⟩)
  · intro hge
    subst hc0
    exact hheld0 hge
  · intro hge
    have hentry : (M.code p_big).entry 0 = pBigBase := pBig_entry hM 0
    change pBigBase + 143 ≤ (M.code p_big).entry 0 at hge
    rw [hentry] at hge
    exact (Nat.not_succ_le_self _ (Nat.le_trans hge (by omega))).elim
  · intro hge
    exact hheld0 hge

/-- The held handles stay empty from the authenticate segment on, along one
    classified step. -/
theorem pBigInvR_heldTail_step {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    {u : CSys} (hu : PBigInv u)
    (hheld0 : pBigBase + 143 ≤ (u.ctl 0).pc → u.ref.held 0 = [])
    {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code p_big) (M.decl p_big) h u e v)
    (hge : pBigBase + 143 ≤ (v.ctl 0).pc) : v.ref.held 0 = [] := by
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := pBig_ctx_eq_zero hu hstarted
    subst hc0
    exact pBigInvR_heldTail_exec hM hu hheld0 hinstr hexec hge
  | env houtStep =>
    exact pBigInvR_heldTail_env hM hf hu hheld0 houtStep hge
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    exact hheld0 hge
  | noise htouches =>
    exact hheld0 hge
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Step preservation of the reachable invariant at `p_big`. -/
theorem cstep_pBigInvR {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u : CSys} (hu : PBigInvR u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code p_big) (M.decl p_big) h u e v) :
    PBigInvR v ∧ PBigEvForm u e ∧ (∀ st ∈ CEv.emit e, PBigForm u.ref st) := by
  obtain ⟨hinv, hev, hform⟩ := cstep_pBig_class hM hc hf hpw hu.inv hstep
  have hlocks := pBigInvR_locks_step hM hc hf hpw hu.inv hu.locksNe hu.lockRank0
    hu.ticketNe hstep
  exact ⟨⟨hinv,
    pBigInvR_secretWrites_step hM hc hf hpw hu.inv hu.secretWrites hstep,
    pBigInvR_sinceStart_step hM hc hf hpw hu.inv hu.sinceStart hstep,
    hlocks.1, hlocks.2.1, hlocks.2.2,
    fun hge => pBigInvR_heldTail_step hM hc hf hu.inv hu.heldTail hstep hge⟩, hev, hform⟩

end Gabbro.Core.Goal.M1
