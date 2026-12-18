module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB11

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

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
  all_goals have hpc' : t'.pc = t.pc + 1 ∨ t'.pc = t.pc := emit_pc_big F hins hem
  all_goals cases hem
  all_goals intro K J hKJ hK' hJ' hlK hlJ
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
        | exact genB_alive hgenB (Or.inl (by unfold GenCapRange GenCapRangeB; omega))
        | exact genB_alive hgenB
            (Or.inr ⟨_, by unfold LinkPair LinkPairB; omega, by assumption⟩))
    | exact basesDistB_alloc hfresh hcapB hgenB (by simp) (by simp) hev
        (by assumption)
        (Or.inl (by unfold GenCapRange GenCapRangeB; omega)) hlK hlJ
    | exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB (by simp) (by simp) hev
        (by assumption)
        (Or.inl (by unfold GenCapRange GenCapRangeB; omega)) hlJ hlK)
    | (exfalso
       omega)
    | (exfalso
       simp only [TCtl.put, ↓reduceIte] at hrK
       omega)
    | (exfalso
       simp only [TCtl.put, ↓reduceIte] at hrJ
       omega)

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

end Gabbro.Core.Goal.M1.BigB
