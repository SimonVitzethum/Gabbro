module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB13
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB1

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A silent step in the last address range keeps the distinctness of active
    live bases. -/
theorem basesDistB_silent_8 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 130 ≤ t.pc) :
    BasesDistB x n t' := by
  rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' := silent_pc_cases hs
  all_goals cases hs
  all_goals intro K J hKJ hK' hJ' hlK hlJ
  all_goals first
    | (rcases hpc' with hpc' | ⟨kk, htpc', hins'⟩
       rcases hins' with hins' | ⟨rr, hins'⟩ <;> cases hins')
    | skip
  all_goals rcases hK' with hK' | ⟨stK, hlinkK, hrK⟩
  all_goals rcases hJ' with hJ' | ⟨stJ, hlinkJ, hrJ⟩
  all_goals first
    | (unfold GenCapRange GenCapRangeB at hK'
       rcases hK' with ⟨rfl, hrK⟩ | ⟨rfl, hrK⟩ | ⟨rfl, hrK⟩ | ⟨rfl, hrK⟩)
    | skip
  all_goals first
    | (unfold GenCapRange GenCapRangeB at hJ'
       rcases hJ' with ⟨rfl, hrJ⟩ | ⟨rfl, hrJ⟩ | ⟨rfl, hrJ⟩ | ⟨rfl, hrJ⟩)
    | skip
  all_goals first
    | (unfold LinkPair LinkPairB at hlinkK
       rcases hlinkK with ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩)
    | skip
  all_goals first
    | (unfold LinkPair LinkPairB at hlinkJ
       rcases hlinkJ with ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩)
    | skip
  all_goals first
    | (refine hE K J hKJ ?_ ?_ ?_ ?_ <;> first
        | exact Or.inl (by unfold GenCapRange GenCapRangeB; omega)
        | exact Or.inr ⟨_, by unfold LinkPair LinkPairB; omega, by assumption⟩
        | exact hlK
        | exact hlJ)
    | (exfalso
       omega)
    | (exfalso
       simp only [TCtl.put, ↓reduceIte] at hrK
       omega)
    | (exfalso
       simp only [TCtl.put, ↓reduceIte] at hrJ
       omega)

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

end Gabbro.Core.Goal.M1.BigB
