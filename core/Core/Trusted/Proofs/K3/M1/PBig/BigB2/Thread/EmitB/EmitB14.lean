module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB13
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB6
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB1

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic








theorem linkPairB_false_at_145 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 145) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_132 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 132) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_140 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 140) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_146 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 146) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapRangeB_false_all_at_134 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 134) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_143 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 143) K) :
    False := by
  unfold GenCapRangeB at h
  omega


/-- A silent step in the last address range keeps the distinctness of active
    live bases. -/
theorem basesDistB_silent_8 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 130 ≤ t.pc) :
    BasesDistB x n t' := by
  by_cases h140 : t.pc < pBigBase + 140
  · rcases instrCases_130_140 F hins hlo h140 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 134) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_134 hR).elim)
        (fun st hL => (linkPairB_false_at_134 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 134) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_134 hR).elim)
        (fun st hL => (linkPairB_false_at_134 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 132) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 131) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_132 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 132) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 131) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_132 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 133) hpc
        (by rw [tctl_next_pc, tctl_putRel_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 132) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_133 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 133) hpc
        (by rw [tctl_next_pc, tctl_putRel_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 132) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_133 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 135) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 134) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_135 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 135) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 134) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_135 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 135) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 134) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_135 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 135) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 134) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_135 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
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
        exact hE K J hKJ hactK hactJ hlK hlJ
      · intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 135) hpc
          (by rw [tctl_atJoin_pc, hpc]) hK'
          (fun hR => hR)
          (fun st hL => (linkPairB_false_at_135 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 135) hpc
          (by rw [tctl_atJoin_pc, hpc]) hJ'
          (fun hR => hR)
          (fun st hL => (linkPairB_false_at_135 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 137) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 136) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_137 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 137) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 136) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_137 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 138) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 137) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_138 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 138) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 137) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_138 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 139) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 138) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_139 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 139) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 138) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_139 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 140) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 139) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_140 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 140) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 139) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_140 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
  · have h140' : pBigBase + 140 ≤ t.pc := by omega
    rcases instrCases_140_148 F hins h140' with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 141) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 140) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_141 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 141) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 140) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_141 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      exact (actB_false_of_altPc
        (by intro hR
            rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hR
            exact genCapRangeB_false_at_142 hR)
        (by intro st hL
            rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hL
            exact linkPairB_false_at_142 hL)
        hK').elim
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      exact (actB_false_of_altPc
        (by intro hR
            rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hR
            exact genCapRangeB_false_at_143 hR)
        (by intro st hL
            rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hL
            exact linkPairB_false_at_143 hL)
        hK').elim
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 144) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 143) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_144 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 144) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 143) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_144 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 145) hpc
        (by show (t.atJoin (M.code p_big).joinAt).pc + 1 = pBigBase + 145
            rw [tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 144) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_145 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 145) hpc
        (by show (t.atJoin (M.code p_big).joinAt).pc + 1 = pBigBase + 145
            rw [tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 144) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_145 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 146) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 145) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_146 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 146) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 145) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_146 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 147) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 146) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_147 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 147) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 146) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_147 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
/-- An emitting step of `p_big` keeps the distinctness of active live bases
    at the next index, dispatched by address segment. -/
theorem basesDistB_emit_at {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hev : x.event i = some e) :
    BasesDistB x (i + 1) t' := by
  subst hc0
  by_cases h1 : t.pc < pBigBase + 19
  · exact basesDistB_succ_1 F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins hem hev h1
  · by_cases h2 : t.pc < pBigBase + 37
    · exact basesDistB_succ_2 F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins hem hev
        (by omega) h2
    · by_cases h3 : t.pc < pBigBase + 56
      · exact basesDistB_succ_3 F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins hem hev
          (by omega) h3
      · by_cases h4 : t.pc < pBigBase + 74
        · exact basesDistB_succ_4 F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins hem
            hev (by omega) h4
        · by_cases h5 : t.pc < pBigBase + 93
          · exact basesDistB_succ_5 F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins
              hem hev (by omega) h5
          · by_cases h6 : t.pc < pBigBase + 111
            · exact basesDistB_succ_6 F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins
                hem hev (by omega) h6
            · by_cases h7 : t.pc < pBigBase + 130
              · exact basesDistB_succ_7 F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins
                  hem hev (by omega) h7
              · exact basesDistB_succ_8 F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins
                  hem hev (by omega)

/-- A silent step of `p_big` keeps the distinctness of active live bases,
    dispatched by address segment. -/
theorem basesDistB_silent {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t') :
    BasesDistB x n t' := by
  by_cases h1 : t.pc < pBigBase + 19
  · exact basesDistB_silent_1 F hE hins hs h1
  · by_cases h2 : t.pc < pBigBase + 37
    · exact basesDistB_silent_2 F hE hins hs (by omega) h2
    · by_cases h3 : t.pc < pBigBase + 56
      · exact basesDistB_silent_3 F hE hins hs (by omega) h3
      · by_cases h4 : t.pc < pBigBase + 74
        · exact basesDistB_silent_4 F hE hins hs (by omega) h4
        · by_cases h5 : t.pc < pBigBase + 93
          · exact basesDistB_silent_5 F hE hins hs (by omega) h5
          · by_cases h6 : t.pc < pBigBase + 111
            · exact basesDistB_silent_6 F hE hins hs (by omega) h6
            · by_cases h7 : t.pc < pBigBase + 130
              · exact basesDistB_silent_7 F hE hins hs (by omega) h7
              · exact basesDistB_silent_8 F hE hins hs (by omega)

/-- An emitting step of `p_big` keeps the distinctness of active live bases
    at the next thread index: at `i + 1` by `basesDistB_emit_at`, then over
    the quiet interval up to the next event of the thread. -/
theorem basesDistB_emit {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → i < f → (f, e0) ∈ evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f < nextIndex x evs → x.event f = some e0 →
      BEventFormBig hw.pageWords e0) :
    BasesDistB x (nextIndex x evs) t' := by
  subst hc0
  have hi_next : i < nextIndex x evs := by
    cases evs with
    | nil => exact (hwf.domain i).mp (by simp only [hev, Option.isSome_some])
    | cons p rest => exact (List.pairwise_cons.mp hincr).1 p List.mem_cons_self
  have hE1 : BasesDistB x (i + 1) t' :=
    basesDistB_emit_at F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins hem hev
  have hmin : ∀ p ∈ evs, nextIndex x evs ≤ p.1 :=
    nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2
  exact basesDistB_transfer (by omega)
    (fun base f e0 hf hf1 hf2 =>
      noEndsAll_between hev2 hmin hbform base f e0 hf (by omega) hf2) hE1

/-- The classified form of an event strictly between two consecutive thread
    events, from the node's form premise for events outside its list. -/
theorem form_between {x : Execution} {pw N j : Nat} {evs : List (Nat × Ev)}
    {e0 : Ev}
    (hbform : ∀ f e, f < N → (f, e) ∉ (j, e0) :: evs → x.event f = some e →
      BEventFormBig pw e)
    (hmin : ∀ p ∈ evs, nextIndex x evs ≤ p.1)
    {f : Nat} {e : Ev} (hfN : f < N) (hfj : j < f) (hfnext : f < nextIndex x evs)
    (hf : x.event f = some e) :
    BEventFormBig pw e :=
  hbform f e hfN (fun hm => by
    rcases List.mem_cons.mp hm with h | h
    · have hfj2 : f = j := congrArg Prod.fst h
      omega
    · have hle := hmin (f, e) h
      simp only at hle
      omega) hf

/-- On the quiet interval from a thread event `e0` at `j` to the next thread
    event, no event frees, quarantines or revokes at a given base, crashes,
    or allocates at that base: at `j` the event itself is none of those, and
    after `j` its classified form would put it in the thread's list. -/
theorem quiet_clauses {x : Execution} {pw j : Nat} {evs : List (Nat × Ev)}
    {e0 : Ev}
    (hev0 : x.event j = some e0)
    (hev_all : ∀ f e, x.event f = some e →
      ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) → j < f → (f, e) ∈ evs)
    (hmin : ∀ p ∈ evs, nextIndex x evs ≤ p.1)
    (hbform : ∀ f e, f < nextIndex x evs → j < f → x.event f = some e →
      BEventFormBig pw e)
    (hnot : ∀ h, ¬ EndsCapForm e0 h)
    (hcrash : e0 ≠ .crash)
    (halloc0 : ∀ base c sz gn ow lb kd pu du ly shp,
      e0 = .alloc c base sz gn ow lb kd pu du ly shp → False) :
    ∀ base f e, x.event f = some e → j ≤ f → f < nextIndex x evs →
      (∀ c h d shp, e = .free c h d shp → h.base ≠ base) ∧
      (∀ c h, e = .quarantine c h → h.base ≠ base) ∧
      (∀ c h, e = .revoke c h → h.base ≠ base) ∧ e ≠ .crash ∧
      (∀ c sz gn ow lb kd pu du ly shp,
        e = .alloc c base sz gn ow lb kd pu du ly shp → False) := by
  intro base f e hf hf1 hf2
  by_cases hfj : f = j
  · subst hfj
    have hee : e = e0 := Option.some.inj (hf.symm.trans hev0)
    subst hee
    refine ⟨?_, ?_, ?_, hcrash, ?_⟩
    · intro c h d shp hcon
      exact (hnot h (Or.inl ⟨c, d, shp, hcon⟩)).elim
    · intro c h hcon
      exact (hnot h (Or.inr (Or.inl ⟨c, hcon⟩))).elim
    · intro c h hcon
      exact (hnot h (Or.inr (Or.inr ⟨c, hcon⟩))).elim
    · intro c sz gn ow lb kd pu du ly shp hcon
      exact halloc0 base c sz gn ow lb kd pu du ly shp hcon
  · have hfj' : j < f := by omega
    have hform := hbform f e hf2 hfj' hf
    have hnotmem : (f, e) ∉ evs := fun hm => by
      have hle := hmin (f, e) hm
      simp only at hle
      omega
    have hcond : ¬ ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) :=
      fun hc => hnotmem (hev_all f e hf hc hfj')
    rcases hform with ⟨_, _, _, _, _, _, _, hh, _, _, _⟩ | ⟨_, _, _, _, _, hh, _, _⟩ | ⟨_, _, _, _, hh, _⟩
      | ⟨_, hh⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩
      | ⟨_, _, _, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
      | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh
      | hh | hh | hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩
      | ⟨_, hh, _, _⟩ | hh | ⟨_, _, _, _, _, _, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
      <;> first
        | (cases hh; exact (hcond (Or.inl ⟨rfl, rfl⟩)).elim)
        | exact (hcond (Or.inr hh)).elim
        | (cases hh
           refine ⟨?_, ?_, ?_, ?_, ?_⟩
           · intro c h d shp hcon; cases hcon
           · intro c h hcon; cases hcon
           · intro c h hcon; cases hcon
           · intro hcon; cases hcon
           · intro c sz gn ow lb kd pu du ly shp hcon; cases hcon)

/-- An ending event in classified form is a context-`0` non-hardware event:
    the free, quarantine and revoke disjuncts are the only ones matching. -/
theorem ends_ctx_zero_of_form {pw : Nat} {e : Ev} {h : Handle}
    (hform : BEventFormBig pw e) (hends : EndsCapForm e h) :
    e.ctx = 0 ∧ e.ofHw = false := by
  rcases hends with ⟨cf, d, shp, rfl⟩ | ⟨cf, rfl⟩ | ⟨cf, rfl⟩
  · rcases hform with ⟨_, _, _, _, _, _, _, hh, _, _, _⟩ | ⟨_, _, _, _, _, hh, _, _⟩ | ⟨_, _, _, _, hh, _⟩
      | ⟨_, hh⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩
      | ⟨_, _, _, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
      | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh
      | hh | hh | hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩
      | ⟨_, hh, _, _⟩ | hh | ⟨_, _, _, _, _, _, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
      <;> cases hh <;> exact ⟨rfl, rfl⟩
  · rcases hform with ⟨_, _, _, _, _, _, _, hh, _, _, _⟩ | ⟨_, _, _, _, _, hh, _, _⟩ | ⟨_, _, _, _, hh, _⟩
      | ⟨_, hh⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩
      | ⟨_, _, _, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
      | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh
      | hh | hh | hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩
      | ⟨_, hh, _, _⟩ | hh | ⟨_, _, _, _, _, _, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
      <;> cases hh <;> exact ⟨rfl, rfl⟩
  · rcases hform with ⟨_, _, _, _, _, _, _, hh, _, _, _⟩ | ⟨_, _, _, _, _, hh, _, _⟩ | ⟨_, _, _, _, hh, _⟩
      | ⟨_, hh⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩
      | ⟨_, _, _, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
      | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh
      | hh | hh | hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩
      | ⟨_, hh, _, _⟩ | hh | ⟨_, _, _, _, _, _, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
      <;> cases hh <;> exact ⟨rfl, rfl⟩
/-- A tick event is allowed. -/
theorem allowed_tick {pw : Nat} {c : Ctx} {d : Nat} {rd : Bool} :
    AllowedBEvBig pw c (.tick c d rd) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))))))))))))))))))))))))))

/-- A touch event is allowed. -/
theorem allowed_touch {pw : Nat} {c : Ctx} {cell w : Nat} :
    AllowedBEvBig pw c (.touch c cell w) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))))))))))))))))

/-- Ending a context is allowed. -/
theorem allowed_endCtx {pw : Nat} {c : Ctx} :
    AllowedBEvBig pw c (.endCtx c) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))

theorem thread_big_stop {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} {dm N : Nat}
    (htail : StopTail x hw c dm t evs) :
    ∀ q ∈ (i, .endCtx c) :: evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq _
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact allowed_endCtx
  · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm⟩))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hm⟩))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hm⟩))))))))))))))))))))))))))))))


/-- The three invariants transfer over a quiet interval to the next event
    when the step in between changes only the owed record (or nothing):
    the generation facts by `genB_transfer`, base distinctness by
    `basesDistB_transfer` and the cap history by `capHistB_transfer`, all
    over the quiet clauses. -/
theorem quiet_case {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {i : Nat} {e0 : Ev} {evs : List (Nat × Ev)} {t t' : TCtl}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t) (hcapB : CapHistB x i t)
    (hcapEq : ∀ K, t'.cap K = t.cap K) (hpcEq : t'.pc = t.pc)
    (hregEq : ∀ r, t'.reg r = t.reg r)
    (hev0 : x.event i = some e0)
    (hev_all : ∀ f e, x.event f = some e →
      ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) → i < f → (f, e) ∈ evs)
    (hmin : ∀ p ∈ evs, nextIndex x evs ≤ p.1)
    (hbform : ∀ f e, f < nextIndex x evs → i < f → x.event f = some e →
      BEventFormBig hw.pageWords e)
    (hnot : ∀ h, ¬ EndsCapForm e0 h) (hcrash : e0 ≠ .crash)
    (halloc0 : ∀ base c sz gn ow lb kd pu du ly shp,
      e0 = .alloc c base sz gn ow lb kd pu du ly shp → False)
    (hi_next : i < nextIndex x evs) :
    GenB x (nextIndex x evs) t'.pc t' ∧ BasesDistB x (nextIndex x evs) t' ∧
      CapHistB x (nextIndex x evs) t' := by
  have hq := quiet_clauses hev0 hev_all hmin hbform hnot hcrash halloc0
  have hE1 : BasesDistB x (nextIndex x evs) t := basesDistB_transfer (Nat.le_of_lt hi_next) hq hE
  refine ⟨genB_transfer hall0 (Nat.le_of_lt hi_next) hgenB hcapEq hpcEq hregEq
    (fun base f e0 hf hf1 hf2 =>
      ⟨(hq base f e0 hf hf1 hf2).1, (hq base f e0 hf hf1 hf2).2.2.2.1,
        (hq base f e0 hf hf1 hf2).2.2.2.2⟩), ?_,
    capHistB_transfer (Nat.le_of_lt hi_next) hcapB hcapEq
      (fun f e0 hf hf1 hf2 h hends => by
        have hc1 := hq h.base f e0 hf hf1 hf2
        rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩
        · exact hc1.1 cf h d shp hcon rfl
        · exact hc1.2.1 cf h hcon rfl
        · exact hc1.2.2.1 cf h hcon rfl)⟩
  intro K J hKJ hK' hJ' hlK hlJ
  rw [hpcEq] at hK' hJ'
  simp only [hregEq] at hK' hJ'
  rw [hcapEq K] at hlK
  rw [hcapEq J] at hlJ
  rw [hcapEq K, hcapEq J]
  exact hE1 K J hKJ hK' hJ' hlK hlJ

end Gabbro.Core.Goal.M1.BigB
