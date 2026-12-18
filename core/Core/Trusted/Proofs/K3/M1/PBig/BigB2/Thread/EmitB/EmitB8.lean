module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB2
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB7
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB15

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem linkPairB_false_at_25 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 25) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_26 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 26) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_32 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 32) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_33 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 33) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_34 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 34) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_35 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 35) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_38 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 38) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_45 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 45) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_47 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 47) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_52 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 52) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapRangeB_false_all_at_27 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 27) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_38 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 38) K) :
    False := by
  unfold GenCapRangeB at h
  omega



theorem genCapLink_24_26 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 26) K) :
    GenCapRangeB pBigBase (pBigBase + 24) K ∨ LinkPairB pBigBase (pBigBase + 24) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_31_33 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 33) K) :
    GenCapRangeB pBigBase (pBigBase + 31) K ∨ LinkPairB pBigBase (pBigBase + 31) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
  all_goals exact absurd h2 (by omega)

/-- An emitting step in address range `pBigBase + 37..pBigBase + 56` keeps the distinctness of active
    live bases at the next index: unchanged active handles were distinct
    before the step, an allocated handle differs by `basesDistB_alloc`. -/
theorem basesDistB_succ_3 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 37 ≤ t.pc) (hhi : t.pc < pBigBase + 56) :
    BasesDistB x (i + 1) t' := by
  subst hc0
  rcases instrCases_37_56 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 38) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 37) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_38 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 38) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 37) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_38 hL).elim)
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
                refine genStarts_ne (base := pBigBase) (m := 39) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_40 hL).1))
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
                refine genStarts_ne (base := pBigBase) (m := 39) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_40 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 39) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_40 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 39) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_40 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_40 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_40 hL).2)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_40 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_40 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 39) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_40 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 39) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_40 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
  · cases hem
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 45) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 44) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_45 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 45) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 44) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_45 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 46) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 45) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_46 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 46) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 45) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_46 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 47) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 46) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_47 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 47) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 46) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_47 hL).elim)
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
                refine genStarts_ne (base := pBigBase) (m := 48) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_49 hL).1))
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
                refine genStarts_ne (base := pBigBase) (m := 48) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_49 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 48) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_49 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 48) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_49 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_49 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_49 hL).2)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_49 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_49 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 48) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_49 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 48) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_49 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 52) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 51) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_52 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 52) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 51) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_52 hL).elim)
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
                refine genStarts_ne (base := pBigBase) (m := 53) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_54 hL).1))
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
                refine genStarts_ne (base := pBigBase) (m := 53) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_54 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 53) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_54 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 53) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_54 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_54 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_54 hL).2)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_54 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_54 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 53) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_54 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 53) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_54 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem

/-- A silent step in address range `pBigBase + 19..pBigBase + 37` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_2 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 19 ≤ t.pc) (hhi : t.pc < pBigBase + 37) :
    BasesDistB x n t' := by
  rcases instrCases_19_37 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 22) hpc
      (by rfl) hK'
      (fun hR => (genCapRangeB_false_all_at_22 hR).elim)
      (fun st hL => (linkPairB_false_at_22 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 22) hpc
      (by rfl) hJ'
      (fun hR => (genCapRangeB_false_all_at_22 hR).elim)
      (fun st hL => (linkPairB_false_at_22 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 23) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 22) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_23 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 23) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 22) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_23 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 26) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_24_26 hR)
        (fun st hL => (linkPairB_false_at_26 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 26) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_24_26 hR)
        (fun st hL => (linkPairB_false_at_26 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 25) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 24) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_25 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 25) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 24) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_25 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 27) hpc
      (by rfl) hK'
      (fun hR => (genCapRangeB_false_all_at_27 hR).elim)
      (fun st hL => (linkPairB_false_at_27 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 27) hpc
      (by rfl) hJ'
      (fun hR => (genCapRangeB_false_all_at_27 hR).elim)
      (fun st hL => (linkPairB_false_at_27 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 28) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 27) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_28 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 28) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 27) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_28 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 30) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 29) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_30 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 30) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 29) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_30 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 33) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_31_33 hR)
        (fun st hL => (linkPairB_false_at_33 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 33) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_31_33 hR)
        (fun st hL => (linkPairB_false_at_33 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 32) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 31) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_32 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 32) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 31) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_32 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 38) hpc
      (by rfl) hK'
      (fun hR => (genCapRangeB_false_all_at_38 hR).elim)
      (fun st hL => (linkPairB_false_at_38 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 38) hpc
      (by rfl) hJ'
      (fun hR => (genCapRangeB_false_all_at_38 hR).elim)
      (fun st hL => (linkPairB_false_at_38 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 34) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 33) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_34 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 34) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 33) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_34 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 35) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 34) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_35 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 35) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 34) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_35 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs

end Gabbro.Core.Goal.M1.BigB
