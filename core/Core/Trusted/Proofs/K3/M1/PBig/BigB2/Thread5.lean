module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread4

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The remaining address eighths of the silent generation maintenance for
  `p_big`, the dispatch over addresses, and the silent step of the thread
  classification.
-/

end Gabbro.Core.Goal.M1.BigB
theorem genB_silent_5 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x n t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') (h1 : pBigBase + 74 ≤ t.pc) (hpcr : t.pc < pBigBase + 93) :
    GenB x n t'.pc t' := by
  rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  have hkB : ∀ k, (ins = .jump k ∨ ∃ r, ins = .branch r k) → pBigBase ≤ k := by
    intro k hk
    rcases hk with hk | ⟨r, hk⟩
    · cases hk; omega
    · cases hk; omega
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' := silent_pc_big F hins hs
  have hpcv : ∀ {m : Nat}, t.pc = pBigBase + m → ∃ n, t'.pc = pBigBase + n := by
    intro m hm
    rcases hpc' with hpre | ⟨k, hpre⟩
    · exact ⟨m + 1, by omega⟩
    · exact ⟨k - pBigBase, by rw [hpre]; dsimp only at hpre; omega⟩
  all_goals cases hs
  all_goals intro K hK lb hl
  all_goals have hatjoin : (t.atJoin (M.code p_big).joinAt).pc = t.pc := rfl
  all_goals have hpcpre := hpc'
  all_goals try unfold TCtl.branched at hpc'
  all_goals try unfold TCtl.next at hpc'
  all_goals try unfold TCtl.put at hpc'
  all_goals try unfold TCtl.putRel at hpc'
  all_goals try unfold takeSucc at hpc'
  all_goals try unfold takeNoneSucc at hpc'
  all_goals try unfold allocSSucc at hpc'
  all_goals try unfold allocPSucc at hpc'
  all_goals try unfold allocSucc at hpc'
  all_goals try unfold TCtl.cleared at hpc'
  all_goals try dsimp only at hpc'
  all_goals obtain ⟨nv, hpcv⟩ := succ_pc_value hs hpc hkB
  all_goals rcases hpc' with hpc' | ⟨k, hpc'⟩
  all_goals first
    | (rw [hpc'] at hK <;> rcases hK with h | ⟨st, hpp, hreg⟩ <;> first
         | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
              unfold GenCapRange at h
              rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            rcases hK4 with rfl | rfl | rfl | rfl <;> first
              | (rcases genCapRangeB_succ1 h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                   | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ2 h with h1 | h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ3 h with h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ4 h with h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega)))
         | (rcases linkPairB_succ hpp with h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
            all_goals first
              | exact absurd h1 (by omega)
              | exact hgenB _ (Or.inr ⟨st, h1, hreg⟩) lb hl))
    | (rcases hK with h | ⟨st, hpp, hreg⟩
       · have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
           unfold GenCapRange at h
           rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
           · exact Or.inl rfl
           · exact Or.inr (Or.inl rfl)
           · exact Or.inr (Or.inr (Or.inl rfl))
           · exact Or.inr (Or.inr (Or.inr rfl))
         rcases hK4 with rfl | rfl | rfl | rfl
         all_goals first
           | (exfalso; try unfold TCtl.branched at h; try unfold TCtl.next at h; try unfold TCtl.put at h; try unfold TCtl.atJoin at h; try dsimp only at h; unfold GenCapRange at h; unfold GenCapRangeB at h; omega)
           | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inl ?_) lb hl
              try unfold GenCapRange
              unfold GenCapRangeB
              rw [hpc]
              omega)
       · first
           | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (exfalso; try unfold TCtl.branched at hpp; try unfold TCtl.next at hpp; try unfold TCtl.put at hpp; try unfold TCtl.atJoin at hpp; try dsimp only at hpp; unfold LinkPair at hpp; unfold LinkPairB at hpp; omega))

theorem genB_silent_6 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x n t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') (h1 : pBigBase + 93 ≤ t.pc) (hpcr : t.pc < pBigBase + 111) :
    GenB x n t'.pc t' := by
  rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  have hkB : ∀ k, (ins = .jump k ∨ ∃ r, ins = .branch r k) → pBigBase ≤ k := by
    intro k hk
    rcases hk with hk | ⟨r, hk⟩
    · cases hk; omega
    · cases hk; omega
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' := silent_pc_big F hins hs
  have hpcv : ∀ {m : Nat}, t.pc = pBigBase + m → ∃ n, t'.pc = pBigBase + n := by
    intro m hm
    rcases hpc' with hpre | ⟨k, hpre⟩
    · exact ⟨m + 1, by omega⟩
    · exact ⟨k - pBigBase, by rw [hpre]; dsimp only at hpre; omega⟩
  all_goals cases hs
  all_goals intro K hK lb hl
  all_goals have hatjoin : (t.atJoin (M.code p_big).joinAt).pc = t.pc := rfl
  all_goals have hpcpre := hpc'
  all_goals try unfold TCtl.branched at hpc'
  all_goals try unfold TCtl.next at hpc'
  all_goals try unfold TCtl.put at hpc'
  all_goals try unfold TCtl.putRel at hpc'
  all_goals try unfold takeSucc at hpc'
  all_goals try unfold takeNoneSucc at hpc'
  all_goals try unfold allocSSucc at hpc'
  all_goals try unfold allocPSucc at hpc'
  all_goals try unfold allocSucc at hpc'
  all_goals try unfold TCtl.cleared at hpc'
  all_goals try dsimp only at hpc'
  all_goals obtain ⟨nv, hpcv⟩ := succ_pc_value hs hpc hkB
  all_goals rcases hpc' with hpc' | ⟨k, hpc'⟩
  all_goals first
    | (rw [hpc'] at hK <;> rcases hK with h | ⟨st, hpp, hreg⟩ <;> first
         | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
              unfold GenCapRange at h
              rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            rcases hK4 with rfl | rfl | rfl | rfl <;> first
              | (rcases genCapRangeB_succ1 h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                   | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ2 h with h1 | h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ3 h with h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ4 h with h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega)))
         | (rcases linkPairB_succ hpp with h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
            all_goals first
              | exact absurd h1 (by omega)
              | exact hgenB _ (Or.inr ⟨st, h1, hreg⟩) lb hl))
    | (rcases hK with h | ⟨st, hpp, hreg⟩
       · have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
           unfold GenCapRange at h
           rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
           · exact Or.inl rfl
           · exact Or.inr (Or.inl rfl)
           · exact Or.inr (Or.inr (Or.inl rfl))
           · exact Or.inr (Or.inr (Or.inr rfl))
         rcases hK4 with rfl | rfl | rfl | rfl
         all_goals first
           | (exfalso; try unfold TCtl.branched at h; try unfold TCtl.next at h; try unfold TCtl.put at h; try unfold TCtl.atJoin at h; try dsimp only at h; unfold GenCapRange at h; unfold GenCapRangeB at h; omega)
           | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inl ?_) lb hl
              try unfold GenCapRange
              unfold GenCapRangeB
              rw [hpc]
              omega)
       · first
           | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (exfalso; try unfold TCtl.branched at hpp; try unfold TCtl.next at hpp; try unfold TCtl.put at hpp; try unfold TCtl.atJoin at hpp; try dsimp only at hpp; unfold LinkPair at hpp; unfold LinkPairB at hpp; omega))

theorem genB_silent_7 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x n t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') (h1 : pBigBase + 111 ≤ t.pc) (hpcr : t.pc < pBigBase + 130) :
    GenB x n t'.pc t' := by
  rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  have hkB : ∀ k, (ins = .jump k ∨ ∃ r, ins = .branch r k) → pBigBase ≤ k := by
    intro k hk
    rcases hk with hk | ⟨r, hk⟩
    · cases hk; omega
    · cases hk; omega
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' := silent_pc_big F hins hs
  have hpcv : ∀ {m : Nat}, t.pc = pBigBase + m → ∃ n, t'.pc = pBigBase + n := by
    intro m hm
    rcases hpc' with hpre | ⟨k, hpre⟩
    · exact ⟨m + 1, by omega⟩
    · exact ⟨k - pBigBase, by rw [hpre]; dsimp only at hpre; omega⟩
  all_goals cases hs
  all_goals intro K hK lb hl
  all_goals have hatjoin : (t.atJoin (M.code p_big).joinAt).pc = t.pc := rfl
  all_goals have hpcpre := hpc'
  all_goals try unfold TCtl.branched at hpc'
  all_goals try unfold TCtl.next at hpc'
  all_goals try unfold TCtl.put at hpc'
  all_goals try unfold TCtl.putRel at hpc'
  all_goals try unfold takeSucc at hpc'
  all_goals try unfold takeNoneSucc at hpc'
  all_goals try unfold allocSSucc at hpc'
  all_goals try unfold allocPSucc at hpc'
  all_goals try unfold allocSucc at hpc'
  all_goals try unfold TCtl.cleared at hpc'
  all_goals try dsimp only at hpc'
  all_goals obtain ⟨nv, hpcv⟩ := succ_pc_value hs hpc hkB
  all_goals rcases hpc' with hpc' | ⟨k, hpc'⟩
  all_goals first
    | (rw [hpc'] at hK <;> rcases hK with h | ⟨st, hpp, hreg⟩ <;> first
         | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
              unfold GenCapRange at h
              rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            rcases hK4 with rfl | rfl | rfl | rfl <;> first
              | (rcases genCapRangeB_succ1 h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                   | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ2 h with h1 | h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ3 h with h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ4 h with h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega)))
         | (rcases linkPairB_succ hpp with h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
            all_goals first
              | exact absurd h1 (by omega)
              | exact hgenB _ (Or.inr ⟨st, h1, hreg⟩) lb hl))
    | (rcases hK with h | ⟨st, hpp, hreg⟩
       · have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
           unfold GenCapRange at h
           rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
           · exact Or.inl rfl
           · exact Or.inr (Or.inl rfl)
           · exact Or.inr (Or.inr (Or.inl rfl))
           · exact Or.inr (Or.inr (Or.inr rfl))
         rcases hK4 with rfl | rfl | rfl | rfl
         all_goals first
           | (exfalso; try unfold TCtl.branched at h; try unfold TCtl.next at h; try unfold TCtl.put at h; try unfold TCtl.atJoin at h; try dsimp only at h; unfold GenCapRange at h; unfold GenCapRangeB at h; omega)
           | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inl ?_) lb hl
              try unfold GenCapRange
              unfold GenCapRangeB
              rw [hpc]
              omega)
       · first
           | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (exfalso; try unfold TCtl.branched at hpp; try unfold TCtl.next at hpp; try unfold TCtl.put at hpp; try unfold TCtl.atJoin at hpp; try dsimp only at hpp; unfold LinkPair at hpp; unfold LinkPairB at hpp; omega))

theorem genB_silent_8 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x n t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') (h1 : pBigBase + 130 ≤ t.pc) :
    GenB x n t'.pc t' := by
  rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  have hkB : ∀ k, (ins = .jump k ∨ ∃ r, ins = .branch r k) → pBigBase ≤ k := by
    intro k hk
    rcases hk with hk | ⟨r, hk⟩
    · cases hk; omega
    · cases hk; omega
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' := silent_pc_big F hins hs
  have hpcv : ∀ {m : Nat}, t.pc = pBigBase + m → ∃ n, t'.pc = pBigBase + n := by
    intro m hm
    rcases hpc' with hpre | ⟨k, hpre⟩
    · exact ⟨m + 1, by omega⟩
    · exact ⟨k - pBigBase, by rw [hpre]; dsimp only at hpre; omega⟩
  all_goals cases hs
  all_goals intro K hK lb hl
  all_goals have hatjoin : (t.atJoin (M.code p_big).joinAt).pc = t.pc := rfl
  all_goals have hpcpre := hpc'
  all_goals try unfold TCtl.branched at hpc'
  all_goals try unfold TCtl.next at hpc'
  all_goals try unfold TCtl.put at hpc'
  all_goals try unfold TCtl.putRel at hpc'
  all_goals try unfold takeSucc at hpc'
  all_goals try unfold takeNoneSucc at hpc'
  all_goals try unfold allocSSucc at hpc'
  all_goals try unfold allocPSucc at hpc'
  all_goals try unfold allocSucc at hpc'
  all_goals try unfold TCtl.cleared at hpc'
  all_goals try dsimp only at hpc'
  all_goals obtain ⟨nv, hpcv⟩ := succ_pc_value hs hpc hkB
  all_goals rcases hpc' with hpc' | ⟨k, hpc'⟩
  all_goals first
    | (rw [hpc'] at hK <;> rcases hK with h | ⟨st, hpp, hreg⟩ <;> first
         | (have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
              unfold GenCapRange at h
              rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            rcases hK4 with rfl | rfl | rfl | rfl <;> first
              | (rcases genCapRangeB_succ1 h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                   | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ2 h with h1 | h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ3 h with h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega))
              | (rcases genCapRangeB_succ4 h with h1 | h1
                 all_goals first
                   | exact hgenB _ (Or.inl h1) lb hl
                   | (exfalso; simp only [hpc] at h1; omega)))
         | (rcases linkPairB_succ hpp with h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
              | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
            all_goals first
              | exact absurd h1 (by omega)
              | exact hgenB _ (Or.inr ⟨st, h1, hreg⟩) lb hl))
    | (rcases hK with h | ⟨st, hpp, hreg⟩
       · have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
           unfold GenCapRange at h
           rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
           · exact Or.inl rfl
           · exact Or.inr (Or.inl rfl)
           · exact Or.inr (Or.inr (Or.inl rfl))
           · exact Or.inr (Or.inr (Or.inr rfl))
         rcases hK4 with rfl | rfl | rfl | rfl
         all_goals first
           | (exfalso; try unfold TCtl.branched at h; try unfold TCtl.next at h; try unfold TCtl.put at h; try unfold TCtl.atJoin at h; try dsimp only at h; unfold GenCapRange at h; unfold GenCapRangeB at h; omega)
           | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inl ?_) lb hl
              try unfold GenCapRange
              unfold GenCapRangeB
              rw [hpc]
              omega)
       · first
           | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
              unfold LinkPair LinkPairB
              rw [hpc]
              decide
              assumption)
           | (exfalso; try unfold TCtl.branched at hpp; try unfold TCtl.next at hpp; try unfold TCtl.put at hpp; try unfold TCtl.atJoin at hpp; try dsimp only at hpp; unfold LinkPair at hpp; unfold LinkPairB at hpp; omega))

theorem genB_silent {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x n t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') :
    GenB x n t'.pc t' := by
  by_cases h1 : t.pc < pBigBase + 19
  · exact genB_silent_1 F hgenB hins hs h1
  · by_cases h2 : t.pc < pBigBase + 37
    · exact genB_silent_2 F hgenB hins hs (by omega) h2
    · by_cases h3 : t.pc < pBigBase + 56
      · exact genB_silent_3 F hgenB hins hs (by omega) h3
      · by_cases h4 : t.pc < pBigBase + 74
        · exact genB_silent_4 F hgenB hins hs (by omega) h4
        · by_cases h5 : t.pc < pBigBase + 93
          · exact genB_silent_5 F hgenB hins hs (by omega) h5
          · by_cases h6 : t.pc < pBigBase + 111
            · exact genB_silent_6 F hgenB hins hs (by omega) h6
            · by_cases h7 : t.pc < pBigBase + 130
              · exact genB_silent_7 F hgenB hins hs (by omega) h7
              · exact genB_silent_8 F hgenB hins hs (by omega)

/-- The silent step of the thread classification for `p_big`. -/
theorem thread_big_silent {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) {N : Nat} (hshape0 : ∀ k, k < N → x.shapeAt k = 0)
    {c : Ctx} {t t' : TCtl} {ins : Instr}
    {evs : List (Nat × Ev)} {dm w : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hgenB : GenB x (nextIndex x evs) t.pc t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c (nextIndex x evs) (t.atJoin (M.code p_big).joinAt) ins t')
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts
      { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } →
      GenB x (nextIndex x evs) { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ }.pc
        { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2) :
    evs.Pairwise (fun p q => p.1 < q.1) →
    ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro hincr q hq hqN
  have hnN : nextIndex x evs < N := by
    cases hev : evs with
    | nil =>
      rw [hev] at hq
      cases hq
    | cons p rest =>
      rw [hev] at hincr hq
      show p.1 < N
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hqN
      · have hlt := (List.pairwise_cons.mp hincr).1 q hq'
        omega
  have hgen' : GenB x (nextIndex x evs) t'.pc t' := genB_silent F hgenB hins hs
  have hobl := (obl_all (dur := fun _ => 0) F hcell0 hrecv0 hpw0 hshape0 t ins
    (nextIndex x evs) (nextIndex x evs) c ht hgenB hins hnN).1
  exact ih hincr (bInv_silent_step hs hobl (t.view ins) (t.touchOf t' ins)
    (hw.timingCell dm) w rfl) hgen' q hq hqN
end Gabbro.Core.Goal.M1.BigB
