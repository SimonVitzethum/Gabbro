module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB3
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB8c

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


theorem linkPairB_false_at_41 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 41) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_42 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 42) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_43 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 43) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_44 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 44) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_50 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 50) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_51 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 51) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_55 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 55) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_56 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 56) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_59 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 59) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_60 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 60) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_67 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 67) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_68 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 68) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_69 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 69) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapRangeB_false_all_at_47 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 47) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_52 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 52) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_60 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 60) K) :
    False := by
  unfold GenCapRangeB at h
  omega



theorem genCapLink_40_42 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 42) K) :
    GenCapRangeB pBigBase (pBigBase + 40) K ∨ LinkPairB pBigBase (pBigBase + 40) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_49_51 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 51) K) :
    GenCapRangeB pBigBase (pBigBase + 49) K ∨ LinkPairB pBigBase (pBigBase + 49) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_54_56 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 56) K) :
    GenCapRangeB pBigBase (pBigBase + 54) K ∨ LinkPairB pBigBase (pBigBase + 54) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))
  all_goals exact absurd h2 (by omega)


/-- An emitting step in address range `pBigBase + 56..pBigBase + 74` keeps the distinctness of active
    live bases at the next index: unchanged active handles were distinct
    before the step, an allocated handle differs by `basesDistB_alloc`. -/
theorem basesDistB_succ_4 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 56 ≤ t.pc) (hhi : t.pc < pBigBase + 74) :
    BasesDistB x (i + 1) t' := by
  subst hc0
  by_cases h65 : t.pc < pBigBase + 65
  · rcases instrCases_56_65 F hins hlo h65 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hem
    · cases hem
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 59) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_59 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 59) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_59 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 60) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_60 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 60) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_60 hL).elim)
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
                  refine genStarts_ne (base := pBigBase) (m := 61) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_62 hL).1))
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
                    refine genStarts_ne (base := pBigBase) (m := 61) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_62 hL).1))
              hlJ hlK)
          · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 61) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_62 hL).1)
            have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 61) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_62 hL).1)
            rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
            exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
      · intro K J hKJ hK' hJ' hlK hlJ
        by_cases hKk : K = 1
        · subst hKk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_62 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_62 hL).2)
            hK').elim
        · by_cases hJk : J = 1
          · subst hJk
            exact (actB_false_of_allocFail_k
              (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                  exact genCapRangeB_false_at_62 hR)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_62 hL).2)
              hJ').elim
          · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 61) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_62 hL).1)
            have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 61) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_62 hL).1)
            rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
            exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
    · cases hem
    · cases hem
  · have h65' : pBigBase + 65 ≤ t.pc := by omega
    rcases instrCases_65_74 F hins h65' hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hem
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 67) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_67 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 67) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_67 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 68) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_68 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 68) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_68 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 69) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_69 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 69) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_69 hL).elim)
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
                  refine genStarts_ne (base := pBigBase) (m := 70) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_71 hL).1))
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
                    refine genStarts_ne (base := pBigBase) (m := 70) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_71 hL).1))
              hlJ hlK)
          · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 70) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_71 hL).1)
            have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 70) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_71 hL).1)
            rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
            exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
      · intro K J hKJ hK' hJ' hlK hlJ
        by_cases hKk : K = 1
        · subst hKk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_71 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_71 hL).2)
            hK').elim
        · by_cases hJk : J = 1
          · subst hJk
            exact (actB_false_of_allocFail_k
              (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                  exact genCapRangeB_false_at_71 hR)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_71 hL).2)
              hJ').elim
          · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 70) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_71 hL).1)
            have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 70) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_71 hL).1)
            rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
            exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
    · cases hem
    · cases hem

end Gabbro.Core.Goal.M1.BigB
