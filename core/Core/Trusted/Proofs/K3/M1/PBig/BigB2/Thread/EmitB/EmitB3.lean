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
theorem genB_emit_at_else_4a {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K)
    (hlo : pBigBase + 56 ≤ t.pc)
    (hhi : t.pc < pBigBase + 65) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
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
    all_goals have hpc' : t'.pc = t.pc + 1 ∨ t'.pc = t.pc := emit_pc_big F hins hem
    all_goals cases hem
    all_goals first
      | (rcases hK with hR | ⟨st2, hL, hr2⟩
         all_goals first
           | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
                unfold GenCapRange GenCapRangeB at hR; omega
              rcases hK4 with hK1 | hK1 | hK1 | hK1
              all_goals first
          | (rw [hK1] at hR
             rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))
          | (rw [hK1] at hR
             rcases genCapRangeB_succ2 hR with h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))
          | (rw [hK1] at hR
             rcases genCapRangeB_succ3 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))
          | (rw [hK1] at hR
             rcases genCapRangeB_succ4 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))

            )
           | (rcases linkPairB_succ hL with h1 | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
              all_goals first
                | exact absurd h1 (by simp only [hpc]; omega)
                | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev,
                    by intro hcon; cases hcon⟩
                | (simp only [TCtl.put, ↓reduceIte, Nat.zero_mod] at hr2; exact absurd rfl hr2)
                | (rcases hdisj with hneg | hneg <;> first
                     | exact hneg (Or.inr ⟨st2, h1, hr2⟩)
                     | exact (hneg rfl).elim)))
      | (rcases hdisj with hneg | hneg <;> first
           | exact hneg hK
           | exact (hneg (by
               first
                 | rfl
                 | (by_cases h1 : K = 1 <;> by_cases h2 : K = 2 <;>
                     by_cases h3 : K = 3 <;> by_cases h4 : K = 4 <;>
                     simp only [h1, h2, h3, h4, TCtl.put, ↓reduceIte]))).elim
           | exact hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev,
               by intro hcon; cases hcon⟩
           | (rcases hK with hR | ⟨s2, hL, hr⟩
              · have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
                  unfold GenCapRange GenCapRangeB at hR
                  omega
                rcases hK4 with hK1 | hK1 | hK1 | hK1
                · rw [hK1] at hR
                  rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                    | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
                · rw [hK1] at hR
                  rcases genCapRangeB_succ2 hR with h1 | h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
                · rw [hK1] at hR
                  rcases genCapRangeB_succ3 hR with h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
                · rw [hK1] at hR
                  rcases genCapRangeB_succ4 hR with h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
              · first
                  | (apply hneg
                     exact Or.inr ⟨s2, hL, hr⟩)
                  | (unfold LinkPair LinkPairB at hL
                     rcases hL with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                     all_goals first
                       | (apply hneg
                          exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                       | (try simp only [TCtl.cleared, TCtl.next, TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                          exact absurd h1 (by omega))
                       | (refine hnocr i _ _ _ _ _ _ ⟨?_, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          · exact ⟨_, _, _, _, hev⟩
                          · intro hcon; cases hcon)
                       | (apply hneg
                          exact Or.inr ⟨s2, by unfold LinkPair LinkPairB; omega, hr⟩)
                       | (apply hneg
                          simp only [TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                            ↓reduceIte]))))

/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. -/
theorem genB_emit_at_else_4b {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K)
    (hlo : pBigBase + 65 ≤ t.pc)
    (hhi : t.pc < pBigBase + 74) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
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
    all_goals have hpc' : t'.pc = t.pc + 1 ∨ t'.pc = t.pc := emit_pc_big F hins hem
    all_goals cases hem
    all_goals first
      | (rcases hK with hR | ⟨st2, hL, hr2⟩
         all_goals first
           | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
                unfold GenCapRange GenCapRangeB at hR; omega
              rcases hK4 with hK1 | hK1 | hK1 | hK1
              all_goals first
          | (rw [hK1] at hR
             rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))
          | (rw [hK1] at hR
             rcases genCapRangeB_succ2 hR with h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))
          | (rw [hK1] at hR
             rcases genCapRangeB_succ3 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))
          | (rw [hK1] at hR
             rcases genCapRangeB_succ4 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))

            )
           | (rcases linkPairB_succ hL with h1 | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
              all_goals first
                | exact absurd h1 (by simp only [hpc]; omega)
                | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev,
                    by intro hcon; cases hcon⟩
                | (simp only [TCtl.put, ↓reduceIte, Nat.zero_mod] at hr2; exact absurd rfl hr2)
                | (rcases hdisj with hneg | hneg <;> first
                     | exact hneg (Or.inr ⟨st2, h1, hr2⟩)
                     | exact (hneg rfl).elim)))
      | (rcases hdisj with hneg | hneg <;> first
           | exact hneg hK
           | exact (hneg (by
               first
                 | rfl
                 | (by_cases h1 : K = 1 <;> by_cases h2 : K = 2 <;>
                     by_cases h3 : K = 3 <;> by_cases h4 : K = 4 <;>
                     simp only [h1, h2, h3, h4, TCtl.put, ↓reduceIte]))).elim
           | exact hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev,
               by intro hcon; cases hcon⟩
           | (rcases hK with hR | ⟨s2, hL, hr⟩
              · have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
                  unfold GenCapRange GenCapRangeB at hR
                  omega
                rcases hK4 with hK1 | hK1 | hK1 | hK1
                · rw [hK1] at hR
                  rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                    | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
                · rw [hK1] at hR
                  rcases genCapRangeB_succ2 hR with h1 | h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
                · rw [hK1] at hR
                  rcases genCapRangeB_succ3 hR with h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
                · rw [hK1] at hR
                  rcases genCapRangeB_succ4 hR with h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
              · first
                  | (apply hneg
                     exact Or.inr ⟨s2, hL, hr⟩)
                  | (unfold LinkPair LinkPairB at hL
                     rcases hL with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                     all_goals first
                       | (apply hneg
                          exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                       | (try simp only [TCtl.cleared, TCtl.next, TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                          exact absurd h1 (by omega))
                       | (refine hnocr i _ _ _ _ _ _ ⟨?_, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          · exact ⟨_, _, _, _, hev⟩
                          · intro hcon; cases hcon)
                       | (apply hneg
                          exact Or.inr ⟨s2, by unfold LinkPair LinkPairB; omega, hr⟩)
                       | (apply hneg
                          simp only [TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                            ↓reduceIte]))))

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
    all_goals have hpc' : t'.pc = t.pc + 1 ∨ t'.pc = t.pc := emit_pc_big F hins hem
    all_goals cases hem
    all_goals first
      | (rcases hK with hR | ⟨st2, hL, hr2⟩
         all_goals first
           | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
                unfold GenCapRange GenCapRangeB at hR; omega
              rcases hK4 with hK1 | hK1 | hK1 | hK1
              all_goals first
          | (rw [hK1] at hR
             rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))
          | (rw [hK1] at hR
             rcases genCapRangeB_succ2 hR with h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))
          | (rw [hK1] at hR
             rcases genCapRangeB_succ3 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))
          | (rw [hK1] at hR
             rcases genCapRangeB_succ4 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (rcases hdisj with hneg | hneg <;> first
                    | exact hneg (Or.inl (hK1.symm ▸ h1))
                    | exact (hneg rfl).elim)
               | refine hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          intro hcon; cases hcon
               | (rw [hpc] at h1; unfold GenCapRangeB at h1; omega))

            )
           | (rcases linkPairB_succ hL with h1 | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
              all_goals first
                | exact absurd h1 (by simp only [hpc]; omega)
                | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev,
                    by intro hcon; cases hcon⟩
                | (simp only [TCtl.put, ↓reduceIte, Nat.zero_mod] at hr2; exact absurd rfl hr2)
                | (rcases hdisj with hneg | hneg <;> first
                     | exact hneg (Or.inr ⟨st2, h1, hr2⟩)
                     | exact (hneg rfl).elim)))
      | (rcases hdisj with hneg | hneg <;> first
           | exact hneg hK
           | exact (hneg (by
               first
                 | rfl
                 | (by_cases h1 : K = 1 <;> by_cases h2 : K = 2 <;>
                     by_cases h3 : K = 3 <;> by_cases h4 : K = 4 <;>
                     simp only [h1, h2, h3, h4, TCtl.put, ↓reduceIte]))).elim
           | exact hnocr i _ _ _ _ _ _ ⟨⟨_, _, _, _, hev⟩, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev,
               by intro hcon; cases hcon⟩
           | (rcases hK with hR | ⟨s2, hL, hr⟩
              · have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
                  unfold GenCapRange GenCapRangeB at hR
                  omega
                rcases hK4 with hK1 | hK1 | hK1 | hK1
                · rw [hK1] at hR
                  rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                    | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
                · rw [hK1] at hR
                  rcases genCapRangeB_succ2 hR with h1 | h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
                · rw [hK1] at hR
                  rcases genCapRangeB_succ3 hR with h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
                · rw [hK1] at hR
                  rcases genCapRangeB_succ4 hR with h1 | h1
                  all_goals first
                    | (apply hneg
                       exact Or.inl (hK1.symm ▸ h1))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by omega))
                    | (try simp only [TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                       exact absurd h1 (by unfold GenCapRangeB; omega))
                    | (apply hneg
                       simp only [hK1, TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                         ↓reduceIte])
              · first
                  | (apply hneg
                     exact Or.inr ⟨s2, hL, hr⟩)
                  | (unfold LinkPair LinkPairB at hL
                     rcases hL with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                       | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
                     all_goals first
                       | (apply hneg
                          exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                       | (try simp only [TCtl.cleared, TCtl.next, TCtl.putRel, TCtl.put, TCtl.atJoin] at h1
                          exact absurd h1 (by omega))
                       | (refine hnocr i _ _ _ _ _ _ ⟨?_, @cellsAt_alloc_succ _ i _ _ _ _ _ _ 0 _ _ 0 _ _ _ hev, ?_⟩
                          · exact ⟨_, _, _, _, hev⟩
                          · intro hcon; cases hcon)
                       | (apply hneg
                          exact Or.inr ⟨s2, by unfold LinkPair LinkPairB; omega, hr⟩)
                       | (apply hneg
                          simp only [TCtl.put, TCtl.next, TCtl.putRel, TCtl.cleared,
                            ↓reduceIte]))))

end Gabbro.Core.Goal.M1.BigB
