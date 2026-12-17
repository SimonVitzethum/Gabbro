module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Thread classification for `p_big` over machine B with the generation facts
  (`GenB` in `BigB/PcFacts.lean`): a handle used at its success-path addresses
  or just after a successful allocation has a creation labelled `0`, so its
  `CellLabel` in the execution is `0`; the empty handle of a failed allocation
  is never used. The silent and emitting steps of the classification keep
  `GenB`, by `F.instrCases` on the address and the step constructors.
-/

/-- The starting control of `p_big` keeps the generation facts: at the entry
    address no handle register is used and no allocation has just happened. -/
theorem genCapRange_ge {pc K : Nat} (h : GenCapRange pc K) : pBigBase + 1 ≤ pc := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega

theorem linkPair_ge {pc K st : Nat} (h : LinkPair pc K st) : pBigBase + 1 ≤ pc := by
  rcases h with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> omega

theorem genB_init_entry {M : CodeModel} (F : PBigFacts M) {x : Execution} (c : Ctx) :
    GenB x ((M.code p_big).entry c) (TCtl.init (M.code p_big) c) := by
  rw [pBig_entry F.elaborateEq c]
  intro K hK lb _
  exfalso
  have hge : pBigBase + 1 ≤ pBigBase := by
    rcases hK with h | ⟨st, hp, -⟩
    · exact genCapRange_ge h
    · exact linkPair_ge hp
  exact Nat.not_succ_le_self _ hge

theorem genB_init {M : CodeModel} (F : PBigFacts M) {x : Execution} (c : Ctx) :
    GenB x (TCtl.init (M.code p_big) c).pc (TCtl.init (M.code p_big) c) :=
  genB_init_entry F c

theorem genCapRange_succ {pc K : Nat} (h : GenCapRange (pc + 1) K) :
    GenCapRange pc K ∨ (pc + 1 = pBigBase + 8 ∧ K = 1) ∨
    (pc + 1 = pBigBase + 11 ∧ K = 2) ∨ (pc + 1 = pBigBase + 14 ∧ K = 3) ∨
    (pc + 1 = pBigBase + 20 ∧ K = 1) ∨ (pc + 1 = pBigBase + 20 ∧ K = 2) ∨
    (pc + 1 = pBigBase + 26 ∧ K = 1) ∨ (pc + 1 = pBigBase + 33 ∧ K = 1) ∨
    (pc + 1 = pBigBase + 42 ∧ K = 1) ∨ (pc + 1 = pBigBase + 51 ∧ K = 1) ∨
    (pc + 1 = pBigBase + 56 ∧ K = 1) ∨ (pc + 1 = pBigBase + 64 ∧ K = 1) ∨
    (pc + 1 = pBigBase + 73 ∧ K = 1) ∨ (pc + 1 = pBigBase + 82 ∧ K = 1) ∨
    (pc + 1 = pBigBase + 90 ∧ K = 1) ∨ (pc + 1 = pBigBase + 98 ∧ K = 1) ∨
    (pc + 1 = pBigBase + 104 ∧ K = 1) ∨ (pc + 1 = pBigBase + 111 ∧ K = 1) ∨
    (pc + 1 = pBigBase + 114 ∧ K = 4) ∨ (pc + 1 = pBigBase + 122 ∧ K = 1) ∨
    (pc + 1 = pBigBase + 131 ∧ K = 1) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega

theorem linkPair_succ {pc K st : Nat} (h : LinkPair (pc + 1) K st) :
    LinkPair pc K st ∨ (pc + 1 = pBigBase + 6 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = pBigBase + 9 ∧ K = 2 ∧ st = 8) ∨ (pc + 1 = pBigBase + 12 ∧ K = 3 ∧ st = 8) ∨
    (pc + 1 = pBigBase + 24 ∧ K = 1 ∧ st = 8) ∨ (pc + 1 = pBigBase + 31 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = pBigBase + 40 ∧ K = 1 ∧ st = 8) ∨ (pc + 1 = pBigBase + 49 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = pBigBase + 54 ∧ K = 1 ∧ st = 8) ∨ (pc + 1 = pBigBase + 62 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = pBigBase + 71 ∧ K = 1 ∧ st = 8) ∨ (pc + 1 = pBigBase + 80 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = pBigBase + 88 ∧ K = 1 ∧ st = 8) ∨ (pc + 1 = pBigBase + 96 ∧ K = 1 ∧ st = 9) ∨
    (pc + 1 = pBigBase + 102 ∧ K = 1 ∧ st = 9) ∨ (pc + 1 = pBigBase + 109 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = pBigBase + 112 ∧ K = 4 ∧ st = 8) ∨ (pc + 1 = pBigBase + 129 ∧ K = 1 ∧ st = 8) := by
  rcases h with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> omega

/-- The successor address of a silent step of `p_big` advances by one, or jumps to a
    body address (a jump or a taken branch). -/
theorem silent_pc_big {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') :
    t'.pc = t.pc + 1 ∨ ∃ k, t'.pc = k ∧ (ins = .jump k ∨ ∃ r, ins = .branch r k) := by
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
  all_goals cases hs
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, rfl, Or.inl rfl⟩
    | exact Or.inr ⟨_, rfl, Or.inr ⟨_, rfl⟩⟩

/-- A silent step of `p_big` keeps the generation facts (address half a$). -/
theorem genB_silent_a {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') (hpcr : t.pc < pBigBase + 74) :
    GenB x t'.pc t' := by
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
  all_goals cases hs
  all_goals intro K hK lb hl
  all_goals first
    | (rcases hpc' with hpc' | ⟨k, hpc', hk2⟩
       · rw [hpc'] at hK
         rcases hK with h | ⟨st, hpp, hreg⟩
         · rcases genCapRange_succ h with h1 | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
             | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
             | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
             | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
           all_goals first
             | exact hgenB _ (Or.inl h1) lb hl
             | exact absurd h1 (by omega)
         · rcases linkPair_succ hpp with h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
             | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
             | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
             | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
           all_goals first
             | exact absurd h1 (by omega)
             | exact hgenB _ (Or.inr ⟨st, h1, hreg⟩) lb hl)
    | (rcases hpc' with hpc' | ⟨k, hpc', hk2⟩
       · rcases hk2 with hkk | ⟨r, hkk⟩
         · injection hkk with hkk
           subst hkk
           rw [hpc'] at hK
           rcases hK with h | ⟨st, hpp, hreg⟩
           · first
               | exact absurd h (by omega)
               | exact hgenB _ (Or.inl (by unfold GenCapRange; omega)) lb hl
           · exact absurd hpp (by omega)
         · injection hkk with hkk
           subst hkk
           rw [hpc'] at hK
           rcases hK with h | ⟨st, hpp, hreg⟩
           · first
               | exact absurd h (by omega)
               | exact hgenB _ (Or.inl (by unfold GenCapRange; omega)) lb hl
               | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
                  unfold LinkPair
                  omega
                  assumption)
               | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
                  unfold LinkPair
                  omega
                  assumption)
           · exact absurd hpp (by omega))

/-- A silent step of `p_big` keeps the generation facts (address half b$). -/
theorem genB_silent_b {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') (hpcr : pBigBase + 74 ≤ t.pc) :
    GenB x t'.pc t' := by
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
  all_goals cases hs
  all_goals intro K hK lb hl
  all_goals first
    | (rcases hpc' with hpc' | ⟨k, hpc', hk2⟩
       · rw [hpc'] at hK
         rcases hK with h | ⟨st, hpp, hreg⟩
         · rcases genCapRange_succ h with h1 | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
             | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
             | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
             | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
           all_goals first
             | exact hgenB _ (Or.inl h1) lb hl
             | exact absurd h1 (by omega)
         · rcases linkPair_succ hpp with h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
             | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
             | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
             | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
           all_goals first
             | exact absurd h1 (by omega)
             | exact hgenB _ (Or.inr ⟨st, h1, hreg⟩) lb hl)
    | (rcases hpc' with hpc' | ⟨k, hpc', hk2⟩
       · rcases hk2 with hkk | ⟨r, hkk⟩
         · injection hkk with hkk
           subst hkk
           rw [hpc'] at hK
           rcases hK with h | ⟨st, hpp, hreg⟩
           · first
               | exact absurd h (by omega)
               | exact hgenB _ (Or.inl (by unfold GenCapRange; omega)) lb hl
           · exact absurd hpp (by omega)
         · injection hkk with hkk
           subst hkk
           rw [hpc'] at hK
           rcases hK with h | ⟨st, hpp, hreg⟩
           · first
               | exact absurd h (by omega)
               | exact hgenB _ (Or.inl (by unfold GenCapRange; omega)) lb hl
               | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
                  unfold LinkPair
                  omega
                  assumption)
               | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
                  unfold LinkPair
                  omega
                  assumption)
           · exact absurd hpp (by omega))

theorem genB_silent {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') :
    GenB x t'.pc t' := by
  by_cases h : t.pc < pBigBase + 74
  · exact genB_silent_a F hgenB hins hs h
  · exact genB_silent_b F hgenB hins hs (by omega)

/-- An emitting step of `p_big` keeps the generation facts: a successful allocation
    creates its handle at the emitting index (label `0` by `hall0`), a failed one
    leaves the empty handle unused, and every other step writes no handle register. -/
theorem genB_emit {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {dur : Instr → Nat} {c : Ctx} {i : Nat} {e : Ev} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0) :
    GenB x t'.pc t' := by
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
  all_goals have hpc' : t'.pc = t.pc + 1 ∨ t'.pc = t.pc := by
    cases hem
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
  all_goals cases hem
  all_goals intro K hK lb hl
  all_goals first
    | (rcases hpc' with hpc' | hpc'
       · rw [hpc'] at hK
         rcases hK with h | ⟨st, hpp, hreg⟩
         · rcases genCapRange_succ h with h1 | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
             | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
             | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
             | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
           all_goals first
             | exact hgenB _ (Or.inl h1) lb hl
             | exact absurd h1 (by omega)
         · rcases linkPair_succ hpp with h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
             | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
             | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
             | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
           all_goals first
             | exact absurd h1 (by omega)
             | exact hgenB _ (Or.inr ⟨st, h1, hreg⟩) lb hl
             | (rcases hl with ⟨a, size, owner, kind, purpose, hcr⟩ | ⟨hnocr, -⟩
                <;> first
                  | exact hall0 a _ size _ owner lb kind purpose hcr
                  | (exfalso
                     exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev⟩)))
       · exact absurd hpc' (by omega))
    | (rcases hpc' with hpc' | hpc'
       · exact absurd hpc' (by omega)
       · rw [hpc'] at hK
         rcases hK with h | ⟨st, hpp, hreg⟩
         · exact hgenB _ (Or.inl h) lb hl
         · exact hgenB _ (Or.inr ⟨st, hpp, hreg⟩) lb hl)



/-- The silent step of the thread classification for `p_big`. -/
theorem thread_big_silent {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) {N : Nat} (hshape0 : ∀ k, k < N → x.shapeAt k = 0)
    {c : Ctx} {t t' : TCtl} {ins : Instr}
    {evs : List (Nat × Ev)} {dm w : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hgenB : GenB x t.pc t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c (nextIndex x evs) (t.atJoin (M.code p_big).joinAt) ins t')
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts
      { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } →
      GenB x { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ }.pc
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
  have hgen' : GenB x t'.pc t' := genB_silent F hgenB hins hs
  have hobl := (obl_all (dur := fun _ => 0) F hcell0 hrecv0 hpw0 hshape0 t ins
    (nextIndex x evs) (nextIndex x evs) c ht hgenB hins hnN).1
  exact ih hincr (bInv_silent_step hs hobl (t.view ins) (t.touchOf t' ins)
    (hw.timingCell dm) w rfl) hgen' q hq hqN
end Gabbro.Core.Goal.M1.BigB
