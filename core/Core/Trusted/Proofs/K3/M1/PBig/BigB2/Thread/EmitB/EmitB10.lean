module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB20
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB3
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB9

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem linkPairB_false_at_57 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 57) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_58 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 58) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_63 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 63) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_64 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 64) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_65 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 65) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_66 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 66) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_72 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 72) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_73 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 73) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_74 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 74) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_76 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 76) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_77 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 77) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_78 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 78) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_85 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 85) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_86 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 86) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_93 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 93) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapRangeB_false_all_at_69 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 69) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_78 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 78) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapLink_62_64 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 64) K) :
    GenCapRangeB pBigBase (pBigBase + 62) K ∨ LinkPairB pBigBase (pBigBase + 62) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_71_73 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 73) K) :
    GenCapRangeB pBigBase (pBigBase + 71) K ∨ LinkPairB pBigBase (pBigBase + 71) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl, rfl⟩))))))))))
  all_goals exact absurd h2 (by omega)


/-- An emitting step in address range `pBigBase + 74..pBigBase + 93` keeps the distinctness of active
    live bases at the next index: unchanged active handles were distinct
    before the step, an allocated handle differs by `basesDistB_alloc`. -/
theorem basesDistB_succ_5 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
  (hlo : pBigBase + 74 ≤ t.pc) (hhi : t.pc < pBigBase + 93) :
  BasesDistB x (i + 1) t' := by
  subst hc0
  rcases instrCases_74_93 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 76) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_76 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 76) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_76 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 77) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_77 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 77) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_77 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 78) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_78 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 78) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_78 hL).elim)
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
                refine genStarts_ne (base := pBigBase) (m := 79) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_80 hL).1))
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
                  refine genStarts_ne (base := pBigBase) (m := 79) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_80 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 79) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_80 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 79) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_80 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_80 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_80 hL).2)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_80 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_80 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 79) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_80 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 79) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_80 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
  · cases hem
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 85) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_85 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 85) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_85 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 86) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_86 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 86) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_86 hL).elim)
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
                refine genStarts_ne (base := pBigBase) (m := 87) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_88 hL).1))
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
                  refine genStarts_ne (base := pBigBase) (m := 87) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_88 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 87) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_88 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 87) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_88 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_88 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_88 hL).2)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_88 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_88 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 87) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_88 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                rw [hpc]
                refine genStarts_ne (base := pBigBase) (m := 87) hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_88 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
  · cases hem
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 93) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_93 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 93) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_93 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)

/-- A silent step in address range `pBigBase + 56..pBigBase + 74` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_4 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 56 ≤ t.pc) (hhi : t.pc < pBigBase + 74) :
    BasesDistB x n t' := by
  by_cases h65 : t.pc < pBigBase + 65
  · rcases instrCases_56_65 F hins hlo h65 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 57) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 56) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_57 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 57) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 56) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_57 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 58) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 57) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_58 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 58) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 57) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_58 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 61) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 60) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_61 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 61) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 60) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_61 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 64) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_62_64 hR)
          (fun st hL => (linkPairB_false_at_64 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 64) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_62_64 hR)
          (fun st hL => (linkPairB_false_at_64 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 63) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 62) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_63 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 63) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 62) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_63 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 69) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_69 hR).elim)
        (fun st hL => (linkPairB_false_at_69 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 69) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_69 hR).elim)
        (fun st hL => (linkPairB_false_at_69 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 65) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 64) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_65 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 65) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 64) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_65 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
  · have h65' : pBigBase + 65 ≤ t.pc := by omega
    rcases instrCases_65_74 F hins h65' (by omega) with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 66) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 65) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_66 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 66) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 65) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_66 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 70) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 69) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_70 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 70) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 69) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_70 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 73) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_71_73 hR)
          (fun st hL => (linkPairB_false_at_73 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 73) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_71_73 hR)
          (fun st hL => (linkPairB_false_at_73 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 72) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 71) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_72 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 72) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 71) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_72 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 78) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_78 hR).elim)
        (fun st hL => (linkPairB_false_at_78 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 78) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_78 hR).elim)
        (fun st hL => (linkPairB_false_at_78 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 74) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 73) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_74 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 74) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 73) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_74 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ

end Gabbro.Core.Goal.M1.BigB
