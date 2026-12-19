module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB7a
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.EmitBCases
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB1
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB2
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Live.LiveB4

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- An emitting step in address range `pBigBase + 19..pBigBase + 37` keeps the distinctness of active
    live bases at the next index: unchanged active handles were distinct
    before the step, an allocated handle differs by `basesDistB_alloc`. -/
theorem basesDistB_succ_2 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hhist : CapHistEnds x i)
    {t t' : TCtl} {ins : Instr}
    (hcapB : CapHistB x i t) (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hlo : pBigBase + 19 ≤ t.pc) (hhi : t.pc < pBigBase + 37) :
    BasesDistB x (i + 1) t' := by
  subst hc0
  rcases instrCases_19_37 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 21) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_21 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 21) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_21 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 22) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_22 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 22) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_22 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
          (by rw [emitAlloc_cap_ne (show J ≠ 1 from fun hJ => hKJ hJ.symm), tctl_atJoin_cap])
          hev (by assumption)
          (actB_of_alloc_ne hJ' (show J ≠ 1 from fun hJ => hKJ hJ.symm)
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 23) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).1))
          hlK hlJ
      · by_cases hJk : J = 1
        · subst hJk
          exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
            (by rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap])
            hev (by assumption)
            (actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 23) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_24 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 23) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 23) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_24 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_24 hL).2)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_24 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 23) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 23) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 27) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_27 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 27) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_27 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
          (by rw [emitAlloc_cap_ne (show J ≠ 1 from fun hJ => hKJ hJ.symm), tctl_atJoin_cap])
          hev (by assumption)
          (actB_of_alloc_ne hJ' (show J ≠ 1 from fun hJ => hKJ hJ.symm)
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 28) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim))
          hlK hlJ
      · by_cases hJk : J = 1
        · subst hJk
          exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
            (by rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap])
            hev (by assumption)
            (actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 28) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_false_at_29 hL).elim))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 28) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 28) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_29 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_false_at_29 hL).elim)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_29 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 28) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 28) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
          (by rw [emitAlloc_cap_ne (show J ≠ 1 from fun hJ => hKJ hJ.symm), tctl_atJoin_cap])
          hev (by assumption)
          (actB_of_alloc_ne hJ' (show J ≠ 1 from fun hJ => hKJ hJ.symm)
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 30) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).1))
          hlK hlJ
      · by_cases hJk : J = 1
        · subst hJk
          exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
            (by rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap])
            hev (by assumption)
            (actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 30) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_31 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 30) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 30) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_31 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_31 hL).2)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_31 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 30) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 30) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
  · cases hem
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 36) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_36 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 36) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_36 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 37) hpc
      (by show t.pc + 1 = pBigBase + 37; rw [hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_37 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 37) hpc
      (by show t.pc + 1 = pBigBase + 37; rw [hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_37 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)

end Gabbro.Core.Goal.M1.BigB
