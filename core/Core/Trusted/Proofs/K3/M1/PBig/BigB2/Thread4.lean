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
  all_goals obtain ⟨nv, hpcv⟩ := succ_pc_value hs hkB hpc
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
  all_goals obtain ⟨nv, hpcv⟩ := succ_pc_value hs hkB hpc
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
  all_goals obtain ⟨nv, hpcv⟩ := succ_pc_value hs hkB hpc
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
  all_goals obtain ⟨nv, hpcv⟩ := succ_pc_value hs hkB hpc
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

end Gabbro.Core.Goal.M1.BigB
