module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB4

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. -/
theorem genB_emit_at_else_5a {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig hw.pageWords e0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K)
    (hlo : pBigBase + 74 ≤ t.pc)
    (hhi : t.pc < pBigBase + 84) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    have hpc' := emit_pc_big F hins hem
    have hdisj := hdisjK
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
    all_goals cases hem
    all_goals rcases hpc' with hsucc | hstay
    all_goals first
      | (rw [hsucc] at hK
         rcases hK with hR | ⟨st2, hL, hr2⟩
         all_goals first
           | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
                unfold GenCapRange GenCapRangeB at hR
                rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              rcases hK4 with hK1 | hK1 | hK1 | hK1
              all_goals first
          | (rw [hK1] at hR
             rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ2 hR with h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ3 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ4 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)

            )
           | (rcases linkPairB_succ hL with h1 | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
              all_goals first
                | (rw [hpc] at h1; unfold LinkPair LinkPairB at h1; omega)
                | exact absurd h1 (by simp only [hpc]; omega)
                | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                    intro hcon; cases hcon
                | (simp only [TCtl.put, ↓reduceIte, Nat.zero_mod] at hr2; exact absurd rfl hr2)
                | (rcases hdisj with hneg | hneg <;> first
                     | exact hneg (Or.inr ⟨st2, h1, hr2⟩)
                     | exact (hneg rfl).elim)))
      | (have hccontra : t.pc + 1 = t.pc := hstay; omega)
      | (rcases hdisj with hneg | hneg <;> first
           | exact hneg hK
           | exact (hneg rfl).elim)



/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. -/
theorem genB_emit_at_else_5b {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig hw.pageWords e0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K)
    (hlo : pBigBase + 84 ≤ t.pc)
    (hhi : t.pc < pBigBase + 93) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    have hpc' := emit_pc_big F hins hem
    have hdisj := hdisjK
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
    all_goals cases hem
    all_goals rcases hpc' with hsucc | hstay
    all_goals first
      | (rw [hsucc] at hK
         rcases hK with hR | ⟨st2, hL, hr2⟩
         all_goals first
           | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
                unfold GenCapRange GenCapRangeB at hR
                rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              rcases hK4 with hK1 | hK1 | hK1 | hK1
              all_goals first
          | (rw [hK1] at hR
             rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ2 hR with h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ3 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ4 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)

            )
           | (rcases linkPairB_succ hL with h1 | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
              all_goals first
                | (rw [hpc] at h1; unfold LinkPair LinkPairB at h1; omega)
                | exact absurd h1 (by simp only [hpc]; omega)
                | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                    intro hcon; cases hcon
                | (simp only [TCtl.put, ↓reduceIte, Nat.zero_mod] at hr2; exact absurd rfl hr2)
                | (rcases hdisj with hneg | hneg <;> first
                     | exact hneg (Or.inr ⟨st2, h1, hr2⟩)
                     | exact (hneg rfl).elim)))
      | (have hccontra : t.pc + 1 = t.pc := hstay; omega)
      | (rcases hdisj with hneg | hneg <;> first
           | exact hneg hK
           | exact (hneg rfl).elim)


/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. -/
theorem genB_emit_at_else_6a {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig hw.pageWords e0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K)
    (hlo : pBigBase + 93 ≤ t.pc)
    (hhi : t.pc < pBigBase + 102) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    have hpc' := emit_pc_big F hins hem
    have hdisj := hdisjK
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
    all_goals cases hem
    all_goals rcases hpc' with hsucc | hstay
    all_goals first
      | (rw [hsucc] at hK
         rcases hK with hR | ⟨st2, hL, hr2⟩
         all_goals first
           | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
                unfold GenCapRange GenCapRangeB at hR
                rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              rcases hK4 with hK1 | hK1 | hK1 | hK1
              all_goals first
          | (rw [hK1] at hR
             rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ2 hR with h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ3 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ4 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)

            )
           | (rcases linkPairB_succ hL with h1 | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
              all_goals first
                | (rw [hpc] at h1; unfold LinkPair LinkPairB at h1; omega)
                | exact absurd h1 (by simp only [hpc]; omega)
                | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                    intro hcon; cases hcon
                | (simp only [TCtl.put, ↓reduceIte, Nat.zero_mod] at hr2; exact absurd rfl hr2)
                | (rcases hdisj with hneg | hneg <;> first
                     | exact hneg (Or.inr ⟨st2, h1, hr2⟩)
                     | exact (hneg rfl).elim)))
      | (have hccontra : t.pc + 1 = t.pc := hstay; omega)
      | (rcases hdisj with hneg | hneg <;> first
           | exact hneg hK
           | exact (hneg rfl).elim)



/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. -/
theorem genB_emit_at_else_6b {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig hw.pageWords e0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K)
    (hlo : pBigBase + 102 ≤ t.pc)
    (hhi : t.pc < pBigBase + 111) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    have hpc' := emit_pc_big F hins hem
    have hdisj := hdisjK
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
    all_goals cases hem
    all_goals rcases hpc' with hsucc | hstay
    all_goals first
      | (rw [hsucc] at hK
         rcases hK with hR | ⟨st2, hL, hr2⟩
         all_goals first
           | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
                unfold GenCapRange GenCapRangeB at hR
                rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              rcases hK4 with hK1 | hK1 | hK1 | hK1
              all_goals first
          | (rw [hK1] at hR
             rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ2 hR with h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ3 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)
          | (rw [hK1] at hR
             rcases genCapRangeB_succ4 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                          intro hcon; cases hcon)

            )
           | (rcases linkPairB_succ hL with h1 | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
              all_goals first
                | (rw [hpc] at h1; unfold LinkPair LinkPairB at h1; omega)
                | exact absurd h1 (by simp only [hpc]; omega)
                | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, cellsAt_alloc_succ hev, ?_⟩
                    intro hcon; cases hcon
                | (simp only [TCtl.put, ↓reduceIte, Nat.zero_mod] at hr2; exact absurd rfl hr2)
                | (rcases hdisj with hneg | hneg <;> first
                     | exact hneg (Or.inr ⟨st2, h1, hr2⟩)
                     | exact (hneg rfl).elim)))
      | (have hccontra : t.pc + 1 = t.pc := hstay; omega)
      | (rcases hdisj with hneg | hneg <;> first
           | exact hneg hK
           | exact (hneg rfl).elim)


end Gabbro.Core.Goal.M1.BigB
