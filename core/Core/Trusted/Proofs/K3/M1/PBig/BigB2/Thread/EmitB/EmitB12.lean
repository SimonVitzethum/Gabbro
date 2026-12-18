module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB11
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB5

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


theorem linkPairB_false_at_97 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 97) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_98 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 98) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_99 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 99) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_100 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 100) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_103 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 103) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_104 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 104) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_105 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 105) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_106 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 106) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_110 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 110) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_117 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 117) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_118 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 118) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_120 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 120) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_121 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 121) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_123 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 123) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_124 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 124) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapRangeB_false_all_at_100 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 100) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_107 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 107) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_123 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 123) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapLink_96_98 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 98) K) :
    GenCapRangeB pBigBase (pBigBase + 96) K ∨ LinkPairB pBigBase (pBigBase + 96) K 9 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_102_104 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 104) K) :
    GenCapRangeB pBigBase (pBigBase + 102) K ∨ LinkPairB pBigBase (pBigBase + 102) K 9 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_109_111 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 111) K) :
    GenCapRangeB pBigBase (pBigBase + 109) K ∨ LinkPairB pBigBase (pBigBase + 109) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))))
  all_goals exact absurd h2 (by omega)


/-- An emitting step in address range `pBigBase + 111..pBigBase + 130` keeps the distinctness of active
    live bases at the next index: unchanged active handles were distinct
    before the step, an allocated handle differs by `basesDistB_alloc`. -/
theorem basesDistB_succ_7 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 111 ≤ t.pc) (hhi : t.pc < pBigBase + 130) :
    BasesDistB x (i + 1) t' := by
  subst hc0
  by_cases h120 : t.pc < pBigBase + 120
  · rcases instrCases_111_120 F hins hlo h120 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hem
      · intro K J hKJ hK' hJ' hlK hlJ
        by_cases hKk : K = 4
        · subst hKk
          exact basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
            (by rw [emitAlloc_cap_ne (show J ≠ 4 from fun hJ => hKJ hJ.symm), tctl_atJoin_cap])
            hev (by assumption)
            (actB_of_alloc_ne hJ' (show J ≠ 4 from fun hJ => hKJ hJ.symm)
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 111) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_112 hL).1))
            hlK hlJ
        · by_cases hJk : J = 4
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
                    refine genStarts_ne (base := pBigBase) (m := 111) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_112 hL).1))
              hlJ hlK)
          · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 111) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_112 hL).1)
            have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 111) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_112 hL).1)
            rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
            exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
      · intro K J hKJ hK' hJ' hlK hlJ
        by_cases hKk : K = 4
        · subst hKk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_112 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_112 hL).2)
            hK').elim
        · by_cases hJk : J = 4
          · subst hJk
            exact (actB_false_of_allocFail_k
              (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                  exact genCapRangeB_false_at_112 hR)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_112 hL).2)
              hJ').elim
          · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 111) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_112 hL).1)
            have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 111) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_112 hL).1)
            rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
            exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
    · cases hem
    · cases hem
    · cases hem
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 117) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_117 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 117) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_117 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 118) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_118 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 118) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_118 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 119) hpc
        (by rw [tctl_next_pc, tctl_putRel_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 118) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_119 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 119) hpc
        (by rw [tctl_next_pc, tctl_putRel_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 118) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_119 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 120) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_120 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 120) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_120 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · have h120' : pBigBase + 120 ≤ t.pc := by omega
    rcases instrCases_120_130 F hins h120' hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 121) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_121 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 121) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_121 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 123) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_123 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 123) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_123 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 124) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_124 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 124) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_124 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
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
                  refine genStarts_ne (base := pBigBase) (m := 128) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_129 hL).1))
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
                    refine genStarts_ne (base := pBigBase) (m := 128) hn ?_
                    decide)
                (by intro st hL
                    rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                    exact (linkPairB_at_129 hL).1))
              hlJ hlK)
          · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 128) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_129 hL).1)
            have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 128) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_129 hL).1)
            rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
            exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
      · intro K J hKJ hK' hJ' hlK hlJ
        by_cases hKk : K = 1
        · subst hKk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_129 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_129 hL).2)
            hK').elim
        · by_cases hJk : J = 1
          · subst hJk
            exact (actB_false_of_allocFail_k
              (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                  exact genCapRangeB_false_at_129 hR)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_129 hL).2)
              hJ').elim
          · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 128) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_129 hL).1)
            have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  rw [hpc]
                  refine genStarts_ne (base := pBigBase) (m := 128) hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_129 hL).1)
            rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
            exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem

/-- A silent step in address range `pBigBase + 93..pBigBase + 111` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_6 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 93 ≤ t.pc) (hhi : t.pc < pBigBase + 111) :
    BasesDistB x n t' := by
  by_cases h98 : t.pc < pBigBase + 98
  · rcases instrCases_93_98 F hins hlo h98 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 95) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 94) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_95 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 95) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 94) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_95 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 98) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_96_98 hR)
          (fun st hL => (linkPairB_false_at_98 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 98) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_96_98 hR)
          (fun st hL => (linkPairB_false_at_98 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 97) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 96) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_97 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 97) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 96) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_97 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 100) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_100 hR).elim)
        (fun st hL => (linkPairB_false_at_100 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 100) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_100 hR).elim)
        (fun st hL => (linkPairB_false_at_100 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
  · by_cases h102 : t.pc < pBigBase + 102
    · rcases instrCases_98_102 F hins (by omega) h102 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
        | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 99) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 98) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_99 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 99) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 98) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_99 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 100) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 99) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_100 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 100) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 99) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_100 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 101) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 100) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_101 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 101) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 100) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_101 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
    · have h102' : pBigBase + 102 ≤ t.pc := by omega
      rcases instrCases_102_111 F hins h102' hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
        | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      · cases hs with
        | branchTaken r k hr =>
          intro K J hKJ hK' hJ' hlK hlJ
          have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 104) hpc
            (by rw [tctl_branched_pc]) hK' hr
            (fun hR => genCapLink_102_104 hR)
            (fun st hL => (linkPairB_false_at_104 hL).elim)
          have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 104) hpc
            (by rw [tctl_branched_pc]) hJ' hr
            (fun hR => genCapLink_102_104 hR)
            (fun st hL => (linkPairB_false_at_104 hL).elim)
          exact hE K J hKJ hactK hactJ hlK hlJ
        | branchNext r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 103) hpc
          (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 102) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_103 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 103) hpc
          (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 102) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_103 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 107) hpc
          (by rfl) hK'
          (fun hR => (genCapRangeB_false_all_at_107 hR).elim)
          (fun st hL => (linkPairB_false_at_107 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 107) hpc
          (by rfl) hJ'
          (fun hR => (genCapRangeB_false_all_at_107 hR).elim)
          (fun st hL => (linkPairB_false_at_107 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 105) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 104) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_105 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 105) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 104) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_105 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 106) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 105) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_106 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 106) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 105) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_106 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 108) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 107) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_108 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 108) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 107) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_108 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
      · cases hs with
        | branchTaken r k hr =>
          intro K J hKJ hK' hJ' hlK hlJ
          have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 111) hpc
            (by rw [tctl_branched_pc]) hK' hr
            (fun hR => genCapLink_109_111 hR)
            (fun st hL => (linkPairB_false_at_111 hL).elim)
          have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 111) hpc
            (by rw [tctl_branched_pc]) hJ' hr
            (fun hR => genCapLink_109_111 hR)
            (fun st hL => (linkPairB_false_at_111 hL).elim)
          exact hE K J hKJ hactK hactJ hlK hlJ
        | branchNext r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 110) hpc
          (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 109) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_110 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 110) hpc
          (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 109) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_110 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 123) hpc
          (by rfl) hK'
          (fun hR => (genCapRangeB_false_all_at_123 hR).elim)
          (fun st hL => (linkPairB_false_at_123 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 123) hpc
          (by rfl) hJ'
          (fun hR => (genCapRangeB_false_all_at_123 hR).elim)
          (fun st hL => (linkPairB_false_at_123 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ

end Gabbro.Core.Goal.M1.BigB
