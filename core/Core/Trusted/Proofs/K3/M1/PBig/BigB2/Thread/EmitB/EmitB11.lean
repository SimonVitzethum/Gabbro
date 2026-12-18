module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB10
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB4
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB16
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB17

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem linkPairB_false_at_75 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 75) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_79 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 79) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_81 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 81) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_82 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 82) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_83 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 83) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_84 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 84) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_87 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 87) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_89 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 89) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_90 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 90) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_91 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 91) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_92 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 92) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_94 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 94) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_107 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 107) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapRangeB_false_all_at_86 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 86) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_94 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 94) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapLink_80_82 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 82) K) :
    GenCapRangeB pBigBase (pBigBase + 80) K ∨ LinkPairB pBigBase (pBigBase + 80) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_88_90 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 90) K) :
    GenCapRangeB pBigBase (pBigBase + 88) K ∨ LinkPairB pBigBase (pBigBase + 88) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))
  all_goals exact absurd h2 (by omega)


/-- An emitting step in address range `pBigBase + 93..pBigBase + 111` keeps the distinctness of active
    live bases at the next index: unchanged active handles were distinct
    before the step, an allocated handle differs by `basesDistB_alloc`. -/
theorem basesDistB_succ_6 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 93 ≤ t.pc) (hhi : t.pc < pBigBase + 111) :
    BasesDistB x (i + 1) t' := by
  subst hc0
  by_cases h98 : t.pc < pBigBase + 98
  · rcases instrCases_93_98 F hins hlo h98 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 94) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_94 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 94) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_94 hL).elim)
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
                  refine genStarts_ne (base := pBigBase) (m := 95) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_96 hL).1))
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
                    refine genStarts_ne (base := pBigBase) (m := 95) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_96 hL).1))
              hlJ hlK)
          · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 95) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_96 hL).1)
            have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 95) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_96 hL).1)
            rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
            exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
      · intro K J hKJ hK' hJ' hlK hlJ
        by_cases hKk : K = 1
        · subst hKk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_96 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_96 hL).2)
            hK').elim
        · by_cases hJk : J = 1
          · subst hJk
            exact (actB_false_of_allocFail_k
              (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                  exact genCapRangeB_false_at_96 hR)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_96 hL).2)
              hJ').elim
          · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 95) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_96 hL).1)
            have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 95) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_96 hL).1)
            rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
            exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
    · cases hem
  · by_cases h102 : t.pc < pBigBase + 102
    · rcases instrCases_98_102 F hins (by omega) h102 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
        | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      · cases hem
      · cases hem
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
                    refine genStarts_ne (base := pBigBase) (m := 101) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_102 hL).1))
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
                      refine genStarts_ne (base := pBigBase) (m := 101) hn ?_
                      decide)
                  (by intro st hL
                      rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                      exact (linkPairB_at_102 hL).1))
                hlJ hlK)
            · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
                (by intro hR
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                    refine genCapRangeB_pred hR ?_
                    intro n hn
                    rw [hpc]
                    refine genStarts_ne (base := pBigBase) (m := 101) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_102 hL).1)
              have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
                (by intro hR
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                    refine genCapRangeB_pred hR ?_
                    intro n hn
                    rw [hpc]
                    refine genStarts_ne (base := pBigBase) (m := 101) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_102 hL).1)
              rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
              exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
        · intro K J hKJ hK' hJ' hlK hlJ
          by_cases hKk : K = 1
          · subst hKk
            exact (actB_false_of_allocFail_k
              (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                  exact genCapRangeB_false_at_102 hR)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_102 hL).2)
              hK').elim
          · by_cases hJk : J = 1
            · subst hJk
              exact (actB_false_of_allocFail_k
                (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
                (by intro hR
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                    exact genCapRangeB_false_at_102 hR)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_102 hL).2)
                hJ').elim
            · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
                (by intro hR
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                    refine genCapRangeB_pred hR ?_
                    intro n hn
                    rw [hpc]
                    refine genStarts_ne (base := pBigBase) (m := 101) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_102 hL).1)
              have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
                (by intro hR
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                    refine genCapRangeB_pred hR ?_
                    intro n hn
                    rw [hpc]
                    refine genStarts_ne (base := pBigBase) (m := 101) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_102 hL).1)
              rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
              exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · have h102' : pBigBase + 102 ≤ t.pc := by omega
      rcases instrCases_102_111 F hins h102' hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
        | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      · cases hem
      · cases hem
      · cases hem
      · cases hem
      · cases hem
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 107) hpc
          (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_107 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 107) hpc
          (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_107 hL).elim)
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
                    refine genStarts_ne (base := pBigBase) (m := 108) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_109 hL).1))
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
                      refine genStarts_ne (base := pBigBase) (m := 108) hn ?_
                      decide)
                  (by intro st hL
                      rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                      exact (linkPairB_at_109 hL).1))
                hlJ hlK)
            · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
                (by intro hR
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                    refine genCapRangeB_pred hR ?_
                    intro n hn
                    rw [hpc]
                    refine genStarts_ne (base := pBigBase) (m := 108) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_109 hL).1)
              have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
                (by intro hR
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                    refine genCapRangeB_pred hR ?_
                    intro n hn
                    rw [hpc]
                    refine genStarts_ne (base := pBigBase) (m := 108) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_109 hL).1)
              rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
              exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
        · intro K J hKJ hK' hJ' hlK hlJ
          by_cases hKk : K = 1
          · subst hKk
            exact (actB_false_of_allocFail_k
              (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                  exact genCapRangeB_false_at_109 hR)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_109 hL).2)
              hK').elim
          · by_cases hJk : J = 1
            · subst hJk
              exact (actB_false_of_allocFail_k
                (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
                (by intro hR
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                    exact genCapRangeB_false_at_109 hR)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_109 hL).2)
                hJ').elim
            · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
                (by intro hR
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                    refine genCapRangeB_pred hR ?_
                    intro n hn
                    rw [hpc]
                    refine genStarts_ne (base := pBigBase) (m := 108) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_109 hL).1)
              have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
                (by intro hR
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                    refine genCapRangeB_pred hR ?_
                    intro n hn
                    rw [hpc]
                    refine genStarts_ne (base := pBigBase) (m := 108) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_109 hL).1)
              rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
              exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
      · cases hem
      · cases hem

/-- A silent step in address range `pBigBase + 74..pBigBase + 93` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_5 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 74 ≤ t.pc) (hhi : t.pc < pBigBase + 93) :
    BasesDistB x n t' := by
  rcases instrCases_74_93 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 75) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 74) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_75 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 75) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 74) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_75 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
  · cases hs
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 79) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 78) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_79 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 79) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 78) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_79 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 82) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_80_82 hR)
        (fun st hL => (linkPairB_false_at_82 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 82) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_80_82 hR)
        (fun st hL => (linkPairB_false_at_82 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 81) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 80) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_81 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 81) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 80) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_81 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 86) hpc
      (by rfl) hK'
      (fun hR => (genCapRangeB_false_all_at_86 hR).elim)
      (fun st hL => (linkPairB_false_at_86 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 86) hpc
      (by rfl) hJ'
      (fun hR => (genCapRangeB_false_all_at_86 hR).elim)
      (fun st hL => (linkPairB_false_at_86 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 83) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 82) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_83 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 83) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 82) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_83 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 84) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 83) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_84 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 84) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 83) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_84 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 87) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 86) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_87 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 87) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 86) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_87 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 90) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_88_90 hR)
        (fun st hL => (linkPairB_false_at_90 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 90) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_88_90 hR)
        (fun st hL => (linkPairB_false_at_90 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 89) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 88) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_89 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 89) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 88) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_89 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 94) hpc
      (by rfl) hK'
      (fun hR => (genCapRangeB_false_all_at_94 hR).elim)
      (fun st hL => (linkPairB_false_at_94 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 94) hpc
      (by rfl) hJ'
      (fun hR => (genCapRangeB_false_all_at_94 hR).elim)
      (fun st hL => (linkPairB_false_at_94 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 91) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 90) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_91 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 91) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 90) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_91 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 92) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 91) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_92 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 92) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 91) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_92 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs

end Gabbro.Core.Goal.M1.BigB
