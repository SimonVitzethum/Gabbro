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

theorem genB_init {M : CodeModel} (F : PBigFacts M) {x : Execution} (c : Ctx) :
    GenB x (TCtl.init (M.code p_big) c).pc (TCtl.init (M.code p_big) c) := by
  intro K hK lb _
  exfalso
  have hge : pBigBase + 1 ≤ (M.code p_big).entry c := by
    rcases hK with h | ⟨st, hp, -⟩
    · exact genCapRange_ge h
    · exact linkPair_ge hp
  have hentry : (M.code p_big).entry c = pBigBase := pBig_entry F.elaborateEq c
  rw [hentry] at hge
  exact Nat.not_succ_le_self _ hge

/-- The successor address of a silent step of `p_big` advances by one, or jumps to a
    body address (a jump or a taken branch). -/
theorem silent_pc_big {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') :
    t'.pc = t.pc + 1 ∨ ∃ m, t'.pc = pBigBase + m := by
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
  all_goals cases hs with
  | const r v => exact Or.inl rfl
  | arith o r a b => exact Or.inl rfl
  | jump k => exact Or.inr ⟨_, rfl⟩
  | branchTaken r k _ => exact Or.inr ⟨_, rfl⟩
  | branchNext r k _ => exact Or.inl rfl
  | take m q j msg _ _ _ _ _ => exact Or.inl rfl
  | takeNone m q _ => exact Or.inl rfl
  | hash r a b => exact Or.inl rfl
  | msgPresent r m => exact Or.inl rfl
  | msgPayload r m => exact Or.inl rfl
  | pick k i => exact Or.inl rfl
  | flushTiming => exact Or.inl rfl

/-- A silent step of `p_big` keeps the generation facts: the step does not write a
    handle register (there is no `pick` in `p_big`), so a used handle at the successor
    address was used at the current one, or its allocation just succeeded. -/
theorem genB_silent {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x t.pc t) (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') :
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
  all_goals have hpc' := silent_pc_big F hins hs
  all_goals cases hs
  all_goals intro K hK lb hl
  all_goals rcases hpc' with hpc' | ⟨nn, hpc'⟩
  all_goals rcases hK with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨st, hpp, hreg⟩
  all_goals first
    | exact absurd hr (by omega)
    | exact absurd hpp (by omega)
    | (refine hgenB _ (Or.inl ?_) lb hl
       unfold GenCapRange
       omega)
    | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
       unfold LinkPair
       omega
       assumption)
    | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
       unfold LinkPair
       omega
       assumption)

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
  all_goals have hpc' : t'.pc = t.pc + 1 ∨ ∃ n, t'.pc = pBigBase + n := by
    cases hem
    all_goals exact Or.inl rfl
  all_goals cases hem
  all_goals intro K hK lb hl
  all_goals rcases hpc' with hpc' | ⟨nn, hpc'⟩
  all_goals rcases hK with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨st, hpp, hreg⟩
  all_goals first
    | exact absurd hr (by omega)
    | exact absurd hpp (by omega)
    | (refine hgenB _ (Or.inl ?_) lb hl
       unfold GenCapRange
       omega)
    | (refine hgenB _ (Or.inr ⟨8, ?_, ?_⟩) lb hl
       unfold LinkPair
       omega
       assumption)
    | (refine hgenB _ (Or.inr ⟨9, ?_, ?_⟩) lb hl
       unfold LinkPair
       omega
       assumption)
    | (rcases hl with ⟨a, size, owner, kind, purpose, hcr⟩ | ⟨hnocr, -⟩
       <;> first
         | exact hall0 a _ size _ owner lb kind purpose hcr
         | (exfalso
            exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev⟩))
    | exact absurd rfl hreg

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

/-- A tick event is allowed. -/
theorem allowed_tick {pw : Nat} {c : Ctx} {d : Nat} {rd : Bool} :
    AllowedBEvBig pw c (.tick c d rd) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨d, rd, rfl⟩))))))))))))))))))))))))))))

/-- A touch event is allowed. -/
theorem allowed_touch {pw : Nat} {c : Ctx} {cell w : Nat} :
    AllowedBEvBig pw c (.touch c cell w) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))))))))))))))))

/-- Ending a context is allowed. -/
theorem allowed_endCtx {pw : Nat} {c : Ctx} :
    AllowedBEvBig pw c (.endCtx c) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))

/-- The tick step of the thread classification for `p_big`. -/
theorem thread_big_tick {M : CodeModel} {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {pd : Pending} {i : Nat} {evs : List (Nat × Ev)} {N : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hgenB : GenB x t.pc t) (hown : t.owed = some pd)
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts
      { t with owed := some { pd with ticked := true } } →
      GenB x { t with owed := some { pd with ticked := true } }.pc
        { t with owed := some { pd with ticked := true } } →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .tick c (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) :: evs).Pairwise
      (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .tick c (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) :: evs,
      q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  have htick : BInv (M.code p_big) PBigPcFacts
      { t with owed := some { pd with ticked := true } } :=
    bInv_tick ht hown (pcFacts_tick (bInv_facts ht) hown)
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact allowed_tick
  · exact ih (List.pairwise_cons.mp hincr).2 htick hgenB q hq hqN

/-- The touch step of the thread classification for `p_big`. -/
theorem thread_big_touch {M : CodeModel} {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {pd : Pending} {i : Nat} {evs : List (Nat × Ev)} {N : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hgenB : GenB x t.pc t) (hown : t.owed = some pd)
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts { t with owed := none } →
      GenB x { t with owed := none }.pc { t with owed := none } →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .touch c pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: evs).Pairwise
      (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .touch c pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: evs,
      q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  have htoch : BInv (M.code p_big) PBigPcFacts { t with owed := none } :=
    bInv_touch ht hown (pcFacts_touch (bInv_facts ht))
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact allowed_touch
  · exact ih (List.pairwise_cons.mp hincr).2 htoch hgenB q hq hqN

/-- The transient-run step of the thread classification for `p_big`. -/
theorem thread_big_spec {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i pc n w ds : Nat} {sc : List TChoice} {evs : List (Nat × Ev)} {N dm : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hgenB : GenB x t.pc t) (hpcEq : pc = t.pc)
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts t → GenB x t.pc t →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs).Pairwise
      (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs,
      q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · obtain ⟨hlo, hhi⟩ := pBigBInv_pc_range F.elaborateEq ht
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr     (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl, by rw [hpcEq]; exact
    ⟨hlo, hhi⟩⟩))))))))))))))))))))))))))))))))
  · exact ih (List.pairwise_cons.mp hincr).2 ht hgenB q hq hqN

/-- The stop step of the thread classification for `p_big`. -/
theorem thread_big_stop {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} {dm N : Nat}
    (htail : StopTail x hw c dm t evs) :
    ∀ q ∈ (i, .endCtx c) :: evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq _
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))
  · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm⟩))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨_, _, hm⟩))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨_, _, hm⟩)))))))))))))))))))))))))))))

/-- The stop-then-crash step of the thread classification for `p_big`. -/
theorem thread_big_stopCrash {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} {dm N : Nat}
    (htail : StopTail x hw c dm t evs)
    (ih : rest.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts (TCtl.init (M.code p_big) c) →
      GenB x (TCtl.init (M.code p_big) c).pc (TCtl.init (M.code p_big) c) →
      ∀ q ∈ rest, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .endCtx c) :: (evs ++ (k, .crash) :: rest)).Pairwise
      (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .endCtx c) :: (evs ++ (k, .crash) :: rest),
      q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  have hrest : rest.Pairwise (fun p q => p.1 < q.1) :=
    (List.pairwise_cons.mp
      ((List.pairwise_append.mp (List.pairwise_cons.mp hincr).2).2.1)).2
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))
  · rcases List.mem_append.mp hq with hq | hq
    · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm⟩))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨_, _, hm⟩))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨_, _, hm⟩)))))))))))))))))))))))))))))
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
      · exact ih hrest (pBigBInv_init F.elaborateEq c) (genB_init F c) q hq hqN

/-- The answer step of the thread classification for `p_big`. -/
theorem thread_big_answer {M : CodeModel} {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)} {N : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hgenB : GenB x t.pc t)
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts t → GenB x t.pc t →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .recv c m) :: evs).Pairwise (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .recv c m) :: evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))))))))))))))))))))))))))))
  · exact ih (List.pairwise_cons.mp hincr).2 ht hgenB q hq hqN

/-- The crash step of the thread classification for `p_big`. -/
theorem thread_big_crash {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {c : Ctx}
    {i : Nat} {evs : List (Nat × Ev)} {N : Nat}
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts (TCtl.init (M.code p_big) c) →
      GenB x (TCtl.init (M.code p_big) c).pc (TCtl.init (M.code p_big) c) →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .crash) :: evs).Pairwise (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .crash) :: evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
  · exact ih (List.pairwise_cons.mp hincr).2 (pBigBInv_init F.elaborateEq c) (genB_init F c) q hq hqN

/-- Thread classification for `p_big` over machine B: every event below `N`
    of a thread starting from an invariant control is allowed, in an execution
    whose cells and answers have label `0` and whose memory shape is `0`. -/
theorem thread_big_class {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) (hpw0 : hw.pageWords ≠ 0)
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    {N : Nat} (hshape0 : ∀ k, k < N → x.shapeAt k = 0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0) {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code p_big) hw c t evs →
      (∀ i e, (i, e) ∈ evs → x.event i = some e) →
      evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts t → GenB x t.pc t →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro t evs hth
  induction hth with
  | done t =>
    intro _ _ _ _ q hq _
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro hev hincr ht hgenB q hq hqN
    exact thread_big_silent F hcell0 hrecv0 hpw0 hshape0 ht hgenB hins hs
      (fun hincr' ht' hgenB' => ih hev hincr' ht' hgenB') hincr q hq hqN
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro hev hincr ht hgenB q hq hqN
    have hiN : i < N := by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hqN
      · have hlt := (List.pairwise_cons.mp hincr).1 q hq'
        omega
    have hobl := (obl_all (dur := fun ins' => hw.dur ins' w (t.view ins')) F hcell0 hrecv0 hpw0
      hshape0 t ins (nextIndex x evs) i c ht hgenB hins hiN).2
    have hstep := bInv_emit_step hem hobl
    have hgen' : GenB x t'.pc t' :=
      genB_emit F hgenB hins hem (hev i e List.mem_cons_self) hall0
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hstep.1
    · exact ih (fun j e' hj => hev j e' (List.mem_cons_of_mem _ hj))
        (List.pairwise_cons.mp hincr).2
        (hstep.2 (t.view ins) (t.touchOf t' ins) (hw.timingCell dm) w rfl) hgen' q hq hqN
  | @tick t pd i evs hown htk hu _ ih =>
    intro hev hincr ht hgenB q hq hqN
    exact thread_big_tick (x := x) ht hgenB hown
      (fun hincr' ht' hgenB' => ih (fun j e' hj => hev j e' (List.mem_cons_of_mem _ hj))
        hincr' ht' hgenB') hincr q hq hqN
  | @touch t pd i evs hown htk _ ih =>
    intro hev hincr ht hgenB q hq hqN
    exact thread_big_touch (x := x) ht hgenB hown
      (fun hincr' ht' hgenB' => ih (fun j e' hj => hev j e' (List.mem_cons_of_mem _ hj))
        hincr' ht' hgenB') hincr q hq hqN
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro hev hincr ht hgenB q hq hqN
    exact thread_big_spec (x := x) F ht hgenB hpcEq
      (fun hincr' ht' hgenB' => ih (fun j e' hj => hev j e' (List.mem_cons_of_mem _ hj))
        hincr' ht' hgenB') hincr q hq hqN
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _ _ _ q hq hqN
    exact thread_big_stop htail q hq hqN
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro hev hincr _ _ q hq hqN
    exact thread_big_stopCrash F htail
      (fun hincr' ht' hgenB' => ih (fun j e' hj => hev j e'
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hj)))) hincr' ht' hgenB') hincr q hq hqN
  | @answer t i m evs _ ih =>
    intro hev hincr ht hgenB q hq hqN
    exact thread_big_answer (x := x) ht hgenB
      (fun hincr' ht' hgenB' => ih (fun j e' hj => hev j e' (List.mem_cons_of_mem _ hj))
        hincr' ht' hgenB') hincr q hq hqN
  | @crash t i evs _ ih =>
    intro hev hincr _ _ q hq hqN
    exact thread_big_crash (x := x) F
      (fun hincr' ht' hgenB' => ih (fun j e' hj => hev j e' (List.mem_cons_of_mem _ hj))
        hincr' ht' hgenB') hincr q hq hqN
  | @glitch t i r v h evs hg hown _ ih =>
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.BigB
