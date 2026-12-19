module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB12c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB6

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


theorem linkPairB_false_at_113 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 113) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_114 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 114) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_115 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 115) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_116 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 116) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_125 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 125) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_126 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 126) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_130 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 130) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_131 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 131) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_134 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 134) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_135 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 135) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_136 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 136) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_137 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 137) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_138 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 138) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_139 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 139) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_141 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 141) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_144 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 144) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_147 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 147) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_122 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 122) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_127 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 127) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapLink_112_114 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 114) K) :
    GenCapRangeB pBigBase (pBigBase + 112) K ∨ LinkPairB pBigBase (pBigBase + 112) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inl (by unfold GenCapRangeB; omega)
  · exact absurd h2 (by omega)
  · exact absurd h2 (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))))

theorem genCapLink_129_131 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 131) K) :
    GenCapRangeB pBigBase (pBigBase + 129) K ∨ LinkPairB pBigBase (pBigBase + 129) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))))
  all_goals exact absurd h2 (by omega)

theorem genCapRangeB_122_113 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 122) K) :
    GenCapRangeB pBigBase (pBigBase + 113) K := by
  unfold GenCapRangeB at h ⊢
  omega


/-- An emitting step in address range `pBigBase + 130..end` keeps the distinctness of active
    live bases at the next index: unchanged active handles were distinct
    before the step, an allocated handle differs by `basesDistB_alloc`. -/
theorem basesDistB_succ_8 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 130 ≤ t.pc) :
    BasesDistB x (i + 1) t' := by
  subst hc0
  by_cases h140 : t.pc < pBigBase + 140
  · rcases instrCases_130_140 F hins hlo h140 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩
    · cases hem
    · cases hem
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 133) hpc
        (by rw [tctl_next_pc, tctl_putRel_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_133 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 133) hpc
        (by rw [tctl_next_pc, tctl_putRel_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_133 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 134) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_134 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 134) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_134 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 135) hpc
          (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_135 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 135) hpc
          (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_135 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      · intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 136) hpc
          (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 135) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_136 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 136) hpc
          (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 135) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_136 hL).elim)
        exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
      · intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 135) hpc
          (by rw [tctl_atJoin_pc, hpc]) hK'
          (fun hR => hR)
          (fun st hL => (linkPairB_false_at_135 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 135) hpc
          (by rw [tctl_atJoin_pc, hpc]) hJ'
          (fun hR => hR)
          (fun st hL => (linkPairB_false_at_135 hL).elim)
        exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 137) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_137 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 137) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_137 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 138) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_138 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 138) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_138 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 139) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_139 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 139) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_139 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
  · have h140' : pBigBase + 140 ≤ t.pc := by omega
    rcases instrCases_140_148 F hins h140' with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 141) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_141 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 141) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_141 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      exact (actB_false_of_altPc
        (by intro hR
            rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hR
            exact genCapRangeB_false_at_142 hR)
        (by intro st hL
            rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hL
            exact linkPairB_false_at_142 hL)
        hK').elim
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      exact (actB_false_of_altPc
        (by intro hR
            rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hR
            exact genCapRangeB_false_at_143 hR)
        (by intro st hL
            rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hL
            exact linkPairB_false_at_143 hL)
        hK').elim
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 144) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_144 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 144) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_144 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem
    · cases hem
    · cases hem
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 147) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_147 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 147) hpc
        (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_147 hL).elim)
      exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · cases hem

end Gabbro.Core.Goal.M1.BigB
