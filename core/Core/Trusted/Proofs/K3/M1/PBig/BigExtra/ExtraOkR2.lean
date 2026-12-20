module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ExtraOkR1
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ClassHigh

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The residual extra facts at `p_big` over reachable states, segments above
  the quarantine segment (body offsets `94` to `147`): the same per-step
  facts as in `ExtraOkR1.lean`, split by program counter range so each
  proof stays within the heartbeat budget.
-/

/-- The residual extra facts of the reference step of an instruction of
    `p_big` executed at context `0` from a reachable state above the quarantine segment. -/
theorem pBigExtraR_act_high {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    {u : CSys} (hu : PBigInvR u) {i : Instr} {r : Option Step} {l : Ctl}
    {d : Nat} {tl : List (Ctx × Nat)}
    (hinstr : (M.code p_big).instr (u.ctl 0).pc = some i)
    (hexec : Exec h u.ref 0 (((u.ctl 0).atJoin (M.code p_big))) d tl i r l)
    (hf0 : ∀ st, r = some st → PBigForm u.ref st)
    (hpc94 : pBigBase + 94 ≤ (u.ctl 0).pc) :
    ∀ st, r = some st → PBigExtraR h u.ref st ∧ PBigExtraCap u.ref st := by
  have hcls := pBig_class_extra_high hM hinstr ⟨hu.inv.pcRange.1, hu.inv.pcRange.2.1⟩ hpc94
  obtain ⟨hstore, hload, hswap, hmac, hwrap, hct, hunlock, hask, hreq, hswitch, hfree⟩ := hcls
  intro st hst
  have hf1 : PBigForm u.ref st := hf0 st hst
  rcases hf1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc', n', cell', w', sc', ds', heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ |
    ⟨cap', ev', aa', dd'', cell'', heq, -, hUsAcc, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
    ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨cap'', dd''', shp'', heq, hUsFree, -⟩ | ⟨cap''', heq, hUsErase, -⟩ |
    ⟨capQ, heq, hUsQuar⟩ | ⟨capPe, heq, hUsPers⟩ | ⟨capR, heq, hUsRev⟩ |
    ⟨capPr, heq, hUsProt, -⟩ |
    ⟨key', nloc', purpose', alg', dd''', cell''', ncell', ncap', heq, -, -, hUsK, -⟩ |
    ⟨keyM, purposeM, ddM, cellM, heq, -, -, -, -, -, -, -⟩ |
    ⟨keyM', dest', dcell', dcap', heq, -, -, -, -, -, -, -, -⟩ |
    ⟨aa'', bb', ddM, heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq |
    ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨mS1, ch', heq, -⟩ | ⟨mS1', heq, -⟩ | ⟨mS3, heq, -⟩ |
    heq <;>
    cases heq
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec with
    | load r0 k0 off0 o0 ty0 w0 =>
      simp only [Option.some.injEq] at hst
      cases hst
      have hk1 := hload r0 k0 off0 o0 ty0 w0 rfl
      obtain ⟨hpc36, rfl⟩ := hk1
      exact absurd hpc36 (by omega)
    | store k0 off0 v0 o0 ty0 w0 a0 =>
      simp only [Option.some.injEq] at hst
      cases hst
      obtain ⟨hpc117, rfl⟩ | ⟨hpc, rfl⟩ := hstore k0 off0 v0 o0 ty0 w0 a0 rfl
      · have hcap : CapLive u.ref ((u.ctl 0).cap 4) .data 0 :=
          hu.inv.capLive1.2.2.1 (by omega)
        refine ⟨pBigExtraR_access ?_ ?_ rfl ?_, pBigExtraCap_access ?_ hu.sinceStart⟩
        · intro _
          rw [(atJoin_fields).2.2.2.2.1]
          exact hcap.2.1
        · intro cell hcell
          exact pBigInv_cell_bound hu.inv hcell
        · refine ⟨?_, ?_⟩
          · intro i hi; cases hi
          · intro _ hk; cases hk
        · rw [(atJoin_fields).2.2.2.2.1]
          exact hcap.1
      · have hcap : CapLive u.ref ((u.ctl 0).cap 1) .data 0 :=
          hu.inv.capLive1.1 (by omega)
        refine ⟨pBigExtraR_access ?_ ?_ rfl ?_, pBigExtraCap_access ?_ hu.sinceStart⟩
        · intro _
          rw [(atJoin_fields).2.2.2.2.1]
          exact hcap.2.1
        · intro cell hcell
          exact pBigInv_cell_bound hu.inv hcell
        · refine ⟨?_, ?_⟩
          · intro i hi; cases hi
          · intro _ hk; cases hk
        · rw [(atJoin_fields).2.2.2.2.1]
          exact hcap.1
    | swap r0 k0 off0 v0 o0 ty0 w0 =>
      simp only [Option.some.injEq] at hst
      cases hst
      obtain ⟨hpc45, rfl⟩ := hswap r0 k0 off0 v0 o0 ty0 w0 rfl
      exact absurd hpc45 (by omega)
    | _ => cases hst
  · cases hexec with
    | alloc k0 sz0 lb0 kd0 pu0 lay0 ex0 base0 _ _ _ _ _ _ =>
      simp only [Option.some.injEq] at hst
      cases hst
      refine ⟨?_, pBigExtraCap_none rfl⟩
      intro off ty w hw
      have hlay := pBig_layout_of_alloc_instr hM hinstr
      rw [hlay] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      omega
    | allocS k0 st0 sz0 lb0 kd0 pu0 lay0 ex0 base0 _ _ _ _ _ _ =>
      simp only [Option.some.injEq] at hst
      cases hst
      refine ⟨?_, pBigExtraCap_none rfl⟩
      intro off ty w hw
      have hlay := pBig_layout_of_allocS_instr hM hinstr
      rw [hlay] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      omega
    | allocP k0 st0 pg0 lb0 pu0 base0 _ _ _ _ _ _ =>
      simp only [Option.some.injEq] at hst
      cases hst
      refine ⟨?_, pBigExtraCap_none rfl⟩
      intro off ty w hw
      exact rawLayout_pos hw
    | _ => cases hst
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_usable_cap rfl hUsFree hu.sinceStart⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_usable_cap rfl hUsErase hu.sinceStart⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_usable_cap rfl hUsQuar hu.sinceStart⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_usable_cap rfl hUsPers hu.sinceStart⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_usable_cap rfl hUsRev hu.sinceStart⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨True.intro, pBigExtraCap_usable_cap rfl hUsProt hu.sinceStart⟩
  · cases hexec <;> try simp only [Option.some.injEq] at hst <;> try cases hst
    all_goals exact ⟨hUsK, pBigExtraCap_usable_cap rfl hUsK hu.sinceStart⟩
  · cases hexec with
    | mac r0 key0 data0 pu0 =>
      obtain ⟨hpc132, rfl⟩ := hmac r0 key0 data0 pu0 rfl
      simp only [Option.some.injEq] at hst
      cases hst
      have hUs : Usable u.ref 0 (((u.ctl 0).atJoin (M.code p_big)).cap 1) := by
        rw [(atJoin_fields).2.2.2.2.1]
        exact (hu.inv.capLive1.2.1 (by omega)).1
      exact ⟨hUs, pBigExtraCap_usable_cap rfl hUs hu.sinceStart⟩
    | crypto key0 nonce0 pu0 al0 =>
      obtain ⟨-, hn2, -⟩ := pBig_instr_crypto hM hinstr
      simp only [Option.some.injEq, Step.crypto.injEq] at hst
      obtain ⟨_, _, hnoncemap, _, _, -⟩ := hst
      rw [hn2] at hnoncemap
      simp only [Option.map_some] at hnoncemap
      cases hnoncemap
    | _ => cases hst
  · cases hexec with
    | wrap key0 dest0 =>
      obtain ⟨hpc15, rfl, rfl⟩ := hwrap key0 dest0 rfl
      exact absurd hpc15 (by omega)
    | _ => cases hst
  · cases hexec with
    | ctEq r0 a0 b0 =>
      simp only [Option.some.injEq] at hst
      cases hst
      obtain ⟨hpc118, rfl, rfl⟩ := hct r0 a0 b0 rfl
      refine ⟨⟨?_, ?_⟩, pBigExtraCap_none rfl⟩
      · rw [(atJoin_fields).2.2.2.2.1]
        exact (hu.inv.capLive1.1 (by omega)).1
      · rw [(atJoin_fields).2.2.2.2.1]
        exact (hu.inv.capLive1.2.2.1 (by omega)).1
    | _ => cases hst
  · exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec with
    | lock _ _ hpn1 hpn2 =>
      simp only [Option.some.injEq] at hst
      cases hst
      refine ⟨⟨?_, ?_, ?_, ?_⟩, pBigExtraCap_none rfl⟩
      · intro l' r' hl'
        by_cases hl0 : l' = 0
        · subst hl0
          rw [hpn1] at hl'
          cases hl'
        · rw [hu.locksNe l' hl0] at hl'
          cases hl'
      · exact hpn1
      · intro r hr
        rcases hu.lockRank0 with h | h
        · rw [h] at hr
          cases hr
        · rw [h] at hr
          injection hr with hr
          exact hr.symm
      · exact hpn2
    | _ => cases hst
  · cases hexec with
    | lockWait _ _ hpw =>
      simp only [Option.some.injEq] at hst
      cases hst
      exact ⟨hpw, pBigExtraCap_none rfl⟩
    | _ => cases hst
  · cases hexec with
    | unlock l0 =>
      obtain ⟨hpc136, rfl⟩ := hunlock l0 rfl
      exact ⟨⟨0, hu.inv.ticketLocks.2.2.2.2.1 (by omega)⟩, pBigExtraCap_none rfl⟩
    | _ => cases hst
  · exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec with
    | require p0 =>
      obtain ⟨hpc138, rfl⟩ := hreq p0 rfl
      exact ⟨hu.inv.marked (by omega), pBigExtraCap_none rfl⟩
    | _ => cases hst
  · exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec with
    | switchDomain d0 =>
      obtain ⟨hpc141, rfl⟩ | ⟨hpc142, rfl⟩ := hswitch d0 rfl
      · refine ⟨⟨?_, ?_, ?_, ?_⟩, pBigExtraCap_none rfl⟩
        · intro b cell hb _ hlab c l _ _ _
          have h0 := (hu.inv.cells b cell hb).2.1
          rw [h0] at hlab
          exact (Nat.lt_irrefl 0 hlab).elim
        · intro w hw
          rw [hu.secretWrites] at hw
          cases hw
        · intro l r hl'
          by_cases hl0 : l = 0
          · subst hl0
            rw [hu.inv.ticketLocks.2.2.2.2.2 (by omega)] at hl'
            cases hl'
          · rw [hu.locksNe l hl0] at hl'
            cases hl'
        · intro l
          by_cases hl0 : l = 0
          · subst hl0
            exact hu.inv.ticketLocks.2.2.2.1 (by omega)
          · exact hu.ticketNe l hl0
      · refine ⟨⟨?_, ?_, ?_, ?_⟩, pBigExtraCap_none rfl⟩
        · intro b cell hb _ hlab c l _ _ _
          have h0 := (hu.inv.cells b cell hb).2.1
          rw [h0] at hlab
          exact (Nat.lt_irrefl 0 hlab).elim
        · intro w hw
          rw [hu.secretWrites] at hw
          cases hw
        · intro l r hl'
          by_cases hl0 : l = 0
          · subst hl0
            rw [hu.inv.ticketLocks.2.2.2.2.2 (by omega)] at hl'
            cases hl'
          · rw [hu.locksNe l hl0] at hl'
            cases hl'
        · intro l
          by_cases hl0 : l = 0
          · subst hl0
            exact hu.inv.ticketLocks.2.2.2.1 (by omega)
          · exact hu.ticketNe l hl0
    | _ => exact absurd hst (by simp only [Option.some.injEq, reduceCtorEq, not_false_eq_true])
  · cases hexec with
    | switchDomain d0 =>
      obtain ⟨hpc141, rfl⟩ | ⟨hpc142, rfl⟩ := hswitch d0 rfl
      · refine ⟨⟨?_, ?_, ?_, ?_⟩, pBigExtraCap_none rfl⟩
        · intro b cell hb _ hlab c l _ _ _
          have h0 := (hu.inv.cells b cell hb).2.1
          rw [h0] at hlab
          exact (Nat.lt_irrefl 0 hlab).elim
        · intro w hw
          rw [hu.secretWrites] at hw
          cases hw
        · intro l r hl'
          by_cases hl0 : l = 0
          · subst hl0
            rw [hu.inv.ticketLocks.2.2.2.2.2 (by omega)] at hl'
            cases hl'
          · rw [hu.locksNe l hl0] at hl'
            cases hl'
        · intro l
          by_cases hl0 : l = 0
          · subst hl0
            exact hu.inv.ticketLocks.2.2.2.1 (by omega)
          · exact hu.ticketNe l hl0
      · refine ⟨⟨?_, ?_, ?_, ?_⟩, pBigExtraCap_none rfl⟩
        · intro b cell hb _ hlab c l _ _ _
          have h0 := (hu.inv.cells b cell hb).2.1
          rw [h0] at hlab
          exact (Nat.lt_irrefl 0 hlab).elim
        · intro w hw
          rw [hu.secretWrites] at hw
          cases hw
        · intro l r hl'
          by_cases hl0 : l = 0
          · subst hl0
            rw [hu.inv.ticketLocks.2.2.2.2.2 (by omega)] at hl'
            cases hl'
          · rw [hu.locksNe l hl0] at hl'
            cases hl'
        · intro l
          by_cases hl0 : l = 0
          · subst hl0
            exact hu.inv.ticketLocks.2.2.2.1 (by omega)
          · exact hu.ticketNe l hl0
    | _ => exact absurd hst (by simp only [Option.some.injEq, reduceCtorEq, not_false_eq_true])
  · cases hexec with
    | ask q0 =>
      obtain ⟨hpc143, rfl⟩ := hask q0 rfl
      refine ⟨?_, pBigExtraCap_none rfl⟩
      simp only [PBigExtraR, PBigExtra]
      rw [hu.inv.askedCount (by omega)]
      exact Nat.zero_le _
    | _ => exact absurd hst (by simp only [Option.some.injEq, reduceCtorEq, not_false_eq_true])
  · exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · exact ⟨True.intro, pBigExtraCap_none rfl⟩
  · cases hexec with
    | stop =>
      have hpc147 : (u.ctl 0).pc = pBigBase + 147 := by
        obtain ⟨_, _, _, _, _, _, hstop, _, -, -, -⟩ :=
          pBig_class_high hM hinstr ⟨hu.inv.pcRange.1, hu.inv.pcRange.2.1⟩ (by omega)
        exact hstop rfl
      refine ⟨⟨?_, ?_, ?_⟩, pBigExtraCap_none rfl⟩
      · intro cap hcap _ _ _
        rw [hu.heldTail (by omega)] at hcap
        cases hcap
      · intro l r hl'
        by_cases hl0 : l = 0
        · subst hl0
          rw [hu.inv.ticketLocks.2.2.2.2.2 (by omega)] at hl'
          cases hl'
        · rw [hu.locksNe l hl0] at hl'
          cases hl'
      · intro l
        by_cases hl0 : l = 0
        · subst hl0
          exact hu.inv.ticketLocks.2.2.2.1 (by omega)
        · exact hu.ticketNe l hl0
    | _ => cases hst


/-- The residual extra facts of the reference step of an instruction of
    `p_big` executed at context `0` from a reachable state. -/
theorem pBigExtraR_act {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    {u : CSys} (hu : PBigInvR u) {i : Instr} {r : Option Step} {l : Ctl}
    {d : Nat} {tl : List (Ctx × Nat)}
    (hinstr : (M.code p_big).instr (u.ctl 0).pc = some i)
    (hexec : Exec h u.ref 0 (((u.ctl 0).atJoin (M.code p_big))) d tl i r l)
    (hf0 : ∀ st, r = some st → PBigForm u.ref st) :
    ∀ st, r = some st → PBigExtraR h u.ref st ∧ PBigExtraCap u.ref st := by
  by_cases hpc93 : (u.ctl 0).pc ≤ pBigBase + 93
  · exact pBigExtraR_act_low hM hu hinstr hexec hf0 hpc93
  · exact pBigExtraR_act_high hM hu hinstr hexec hf0 (by omega)

end Gabbro.Core.Goal.M1
