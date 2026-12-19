module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB13b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB6
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Live.LiveB1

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
    · cases hs
    · cases hs
    · cases hs
    · cases hs
    · cases hs
    · cases hs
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
    · cases hs
    · cases hs
    · cases hs
    · cases hs with
      | take m q j msg _ _ _ _ _ =>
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
      | takeNone m q _ =>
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
  · exact basesDistB_succ_1 (evs := evs) F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins hem hev h1
  · by_cases h2 : t.pc < pBigBase + 37
    · exact basesDistB_succ_2 (evs := evs) F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins hem hev
        (by omega) h2
    · by_cases h3 : t.pc < pBigBase + 56
      · exact basesDistB_succ_3 (evs := evs) F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins hem hev
          (by omega) h3
      · by_cases h4 : t.pc < pBigBase + 74
        · exact basesDistB_succ_4 (evs := evs) F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins hem
            hev (by omega) h4
        · by_cases h5 : t.pc < pBigBase + 93
          · exact basesDistB_succ_5 (evs := evs) F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins
              hem hev (by omega) h5
          · by_cases h6 : t.pc < pBigBase + 111
            · exact basesDistB_succ_6 (evs := evs) F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins
                hem hev (by omega) h6
            · by_cases h7 : t.pc < pBigBase + 130
              · exact basesDistB_succ_7 (evs := evs) F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins
                  hem hev (by omega) h7
              · exact basesDistB_succ_8 (evs := evs) F hdisj hwf hfresh rfl hhist hcapB hgenB hE hins
                  hem hev (by omega)

end Gabbro.Core.Goal.M1.BigB
