module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread2

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The silent step of the thread classification for `p_big` over machine B,
  split by address eighths so each maintenance proof stays within its
  heartbeat budget: a silent step writes no handle register, so the
  generation facts transfer by the successor lemmas.
-/
theorem genB_silent_1 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x n t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') (hpcr : t.pc < pBigBase + 19) :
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
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' := silent_pc_big F hins hs
  all_goals obtain ⟨nv, hpcv, hnv⟩ := succ_pc_value hs hpc (fun k hk => by rcases hk with hk | ⟨r, hk⟩ <;> cases hk <;> omega)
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
           | (exfalso; simp only [hpcv] at h; unfold GenCapRange at h; unfold GenCapRangeB at h
              rcases hnv with hnv | ⟨off, hnv, hj⟩
              · try unfold TCtl.branched at hpcv <;> try dsimp only at hpcv <;> omega
              · rcases hj with hj | ⟨r, hj⟩ <;> cases hj <;> try unfold TCtl.branched at hpcv <;>
                try dsimp only at hpcv <;> omega)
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
           | (exfalso; simp only [hpcv] at hpp; unfold LinkPair at hpp; unfold LinkPairB at hpp
              rcases hnv with hnv | ⟨off, hnv, hj⟩
              · try unfold TCtl.branched at hpcv <;> try dsimp only at hpcv <;> omega
              · rcases hj with hj | ⟨r, hj⟩ <;> cases hj <;> try unfold TCtl.branched at hpcv <;>
                try dsimp only at hpcv <;> omega))

theorem genB_silent_2 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x n t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') (h1 : pBigBase + 19 ≤ t.pc) (hpcr : t.pc < pBigBase + 37) :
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
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' := silent_pc_big F hins hs
  all_goals obtain ⟨nv, hpcv, hnv⟩ := succ_pc_value hs hpc (fun k hk => by rcases hk with hk | ⟨r, hk⟩ <;> cases hk <;> omega)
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
           | (exfalso; simp only [hpcv] at h; unfold GenCapRange at h; unfold GenCapRangeB at h
              rcases hnv with hnv | ⟨off, hnv, hj⟩
              · try unfold TCtl.branched at hpcv <;> try dsimp only at hpcv <;> omega
              · rcases hj with hj | ⟨r, hj⟩ <;> cases hj <;> try unfold TCtl.branched at hpcv <;>
                try dsimp only at hpcv <;> omega)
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
           | (exfalso; simp only [hpcv] at hpp; unfold LinkPair at hpp; unfold LinkPairB at hpp
              rcases hnv with hnv | ⟨off, hnv, hj⟩
              · try unfold TCtl.branched at hpcv <;> try dsimp only at hpcv <;> omega
              · rcases hj with hj | ⟨r, hj⟩ <;> cases hj <;> try unfold TCtl.branched at hpcv <;>
                try dsimp only at hpcv <;> omega))

theorem genB_silent_3 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x n t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') (h1 : pBigBase + 37 ≤ t.pc) (hpcr : t.pc < pBigBase + 56) :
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
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' := silent_pc_big F hins hs
  all_goals obtain ⟨nv, hpcv, hnv⟩ := succ_pc_value hs hpc (fun k hk => by rcases hk with hk | ⟨r, hk⟩ <;> cases hk <;> omega)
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
           | (exfalso; simp only [hpcv] at h; unfold GenCapRange at h; unfold GenCapRangeB at h
              rcases hnv with hnv | ⟨off, hnv, hj⟩
              · try unfold TCtl.branched at hpcv <;> try dsimp only at hpcv <;> omega
              · rcases hj with hj | ⟨r, hj⟩ <;> cases hj <;> try unfold TCtl.branched at hpcv <;>
                try dsimp only at hpcv <;> omega)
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
           | (exfalso; simp only [hpcv] at hpp; unfold LinkPair at hpp; unfold LinkPairB at hpp
              rcases hnv with hnv | ⟨off, hnv, hj⟩
              · try unfold TCtl.branched at hpcv <;> try dsimp only at hpcv <;> omega
              · rcases hj with hj | ⟨r, hj⟩ <;> cases hj <;> try unfold TCtl.branched at hpcv <;>
                try dsimp only at hpcv <;> omega))

theorem genB_silent_4 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x n t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') (h1 : pBigBase + 56 ≤ t.pc) (hpcr : t.pc < pBigBase + 74) :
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
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' := silent_pc_big F hins hs
  all_goals obtain ⟨nv, hpcv, hnv⟩ := succ_pc_value hs hpc (fun k hk => by rcases hk with hk | ⟨r, hk⟩ <;> cases hk <;> omega)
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
           | (exfalso; simp only [hpcv] at h; unfold GenCapRange at h; unfold GenCapRangeB at h
              rcases hnv with hnv | ⟨off, hnv, hj⟩
              · try unfold TCtl.branched at hpcv <;> try dsimp only at hpcv <;> omega
              · rcases hj with hj | ⟨r, hj⟩ <;> cases hj <;> try unfold TCtl.branched at hpcv <;>
                try dsimp only at hpcv <;> omega)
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
           | (exfalso; simp only [hpcv] at hpp; unfold LinkPair at hpp; unfold LinkPairB at hpp
              rcases hnv with hnv | ⟨off, hnv, hj⟩
              · try unfold TCtl.branched at hpcv <;> try dsimp only at hpcv <;> omega
              · rcases hj with hj | ⟨r, hj⟩ <;> cases hj <;> try unfold TCtl.branched at hpcv <;>
                try dsimp only at hpcv <;> omega))

end Gabbro.Core.Goal.M1.BigB
