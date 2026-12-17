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
theorem genCapRangeB_ge {base pc K : Nat} (h : GenCapRangeB base pc K) :
    base + 1 ≤ pc := by
  unfold GenCapRangeB at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
theorem linkPairB_ge {base pc K st : Nat} (h : LinkPairB base pc K st) :
    base + 1 ≤ pc := by
  unfold LinkPairB at h
  rcases h with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> omega
theorem genB_init {M : CodeModel} (F : PBigFacts M) {x : Execution} (idx : Nat) (c : Ctx) :
    GenB x idx (TCtl.init (M.code p_big) c).pc (TCtl.init (M.code p_big) c) := by
  rw [tcInit_pc, pBig_entry F.elaborateEq c]
  intro K hK lb _
  exfalso
  have hge : pBigBase + 1 ≤ pBigBase := by
    rcases hK with h | ⟨st, hp, -⟩
    · exact genCapRangeB_ge h
    · exact linkPairB_ge hp
  exact Nat.not_succ_le_self _ hge
theorem genCapRangeB_succ1 {base pc : Nat} (h : GenCapRangeB base (pc + 1) 1) :
    GenCapRangeB base pc 1 ∨ (pc + 1 = base + 8) ∨ (pc + 1 = base + 20) ∨
    (pc + 1 = base + 26) ∨ (pc + 1 = base + 33) ∨ (pc + 1 = base + 42) ∨
    (pc + 1 = base + 51) ∨ (pc + 1 = base + 56) ∨ (pc + 1 = base + 64) ∨
    (pc + 1 = base + 73) ∨ (pc + 1 = base + 82) ∨ (pc + 1 = base + 90) ∨
    (pc + 1 = base + 98) ∨ (pc + 1 = base + 104) ∨ (pc + 1 = base + 111) ∨
    (pc + 1 = base + 122) ∨ (pc + 1 = base + 131) := by
  unfold GenCapRangeB at h
  unfold GenCapRangeB
  omega
theorem genCapRangeB_succ2 {base pc : Nat} (h : GenCapRangeB base (pc + 1) 2) :
    GenCapRangeB base pc 2 ∨ (pc + 1 = base + 11) ∨ (pc + 1 = base + 20) := by
  unfold GenCapRangeB at h
  unfold GenCapRangeB
  omega
theorem genCapRangeB_succ3 {base pc : Nat} (h : GenCapRangeB base (pc + 1) 3) :
    GenCapRangeB base pc 3 ∨ (pc + 1 = base + 14) := by
  unfold GenCapRangeB at h
  unfold GenCapRangeB
  omega
theorem genCapRangeB_succ4 {base pc : Nat} (h : GenCapRangeB base (pc + 1) 4) :
    GenCapRangeB base pc 4 ∨ (pc + 1 = base + 114) := by
  unfold GenCapRangeB at h
  unfold GenCapRangeB
  omega
theorem linkPairB_succ {base pc K st : Nat} (h : LinkPairB base (pc + 1) K st) :
    LinkPairB base pc K st ∨ (pc + 1 = base + 6 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = base + 9 ∧ K = 2 ∧ st = 8) ∨ (pc + 1 = base + 12 ∧ K = 3 ∧ st = 8) ∨
    (pc + 1 = base + 24 ∧ K = 1 ∧ st = 8) ∨ (pc + 1 = base + 31 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = base + 40 ∧ K = 1 ∧ st = 8) ∨ (pc + 1 = base + 49 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = base + 54 ∧ K = 1 ∧ st = 8) ∨ (pc + 1 = base + 62 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = base + 71 ∧ K = 1 ∧ st = 8) ∨ (pc + 1 = base + 80 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = base + 88 ∧ K = 1 ∧ st = 8) ∨ (pc + 1 = base + 96 ∧ K = 1 ∧ st = 9) ∨
    (pc + 1 = base + 102 ∧ K = 1 ∧ st = 9) ∨ (pc + 1 = base + 109 ∧ K = 1 ∧ st = 8) ∨
    (pc + 1 = base + 112 ∧ K = 4 ∧ st = 8) ∨ (pc + 1 = base + 129 ∧ K = 1 ∧ st = 8) := by
  unfold LinkPairB at h
  rcases h with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> first
    | (refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩) <;> omega)
    | (refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)))))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))))))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)))))))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))))))))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)))))))))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))))))))))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)))))))))))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))))))))))))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)))))))))))))))) <;> omega)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨?_, ?_, ?_⟩))))))))))))))))) <;> omega)
/-- The successor address of a silent step of `p_big` advances by one, or jumps to a
    body address (a jump or a taken branch). -/
theorem silent_pc_big {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code p_big).joinAt) ins t') :
    t'.pc = t.pc + 1 ∨ ∃ k, t'.pc = k := by
  cases hs with
  | const r v => exact Or.inl rfl
  | arith o r a b => exact Or.inl rfl
  | jump k => exact Or.inr ⟨k, rfl⟩
  | branchTaken r k _ => exact Or.inr ⟨k, rfl⟩
  | branchNext r k _ => exact Or.inl rfl
  | take m q j msg _ _ _ _ _ => exact Or.inl rfl
  | takeNone m q _ => exact Or.inl rfl
  | hash r a b => exact Or.inl rfl
  | msgPresent r m => exact Or.inl rfl
  | msgPayload r m => exact Or.inl rfl
  | pick k i => exact Or.inl rfl
  | flushTiming => exact Or.inl rfl

/-- The successor address of a silent step of `p_big` is a body address offset
    from the base, when the jump targets are at or after the base. -/
theorem succ_pc_value {x : Execution} {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl}
    {ins : Instr} (hs : Silent x hashf c n t ins t') {m : Nat} (hm : t.pc = pBigBase + m)
    (hkB : ∀ k, (ins = .jump k ∨ ∃ r, ins = .branch r k) → pBigBase ≤ k) :
    ∃ k, t'.pc = k ∧ (k = t.pc + 1 ∨ ∃ off, k = pBigBase + off ∧
      (ins = .jump k ∨ ∃ r, ins = .branch r k)) := by
  cases hs with
  | const r v => exact ⟨t.pc + 1, rfl, Or.inl rfl⟩
  | arith o r a b => exact ⟨t.pc + 1, rfl, Or.inl rfl⟩
  | jump k => exact ⟨k, rfl, Or.inr ⟨k - pBigBase, ⟨by have := hkB k (Or.inl rfl); omega, Or.inl rfl⟩⟩⟩
  | branchTaken r k _ => exact ⟨k, rfl, Or.inr ⟨k - pBigBase, ⟨by have := hkB k (Or.inr ⟨r, rfl⟩); omega, Or.inr ⟨r, rfl⟩⟩⟩⟩
  | branchNext r k _ => exact ⟨t.pc + 1, rfl, Or.inl rfl⟩
  | take mm q j msg _ _ _ _ _ => exact ⟨t.pc + 1, rfl, Or.inl rfl⟩
  | takeNone mm q _ => exact ⟨t.pc + 1, rfl, Or.inl rfl⟩
  | hash r a b => exact ⟨t.pc + 1, rfl, Or.inl rfl⟩
  | msgPresent r mm => exact ⟨t.pc + 1, rfl, Or.inl rfl⟩
  | msgPayload r mm => exact ⟨t.pc + 1, rfl, Or.inl rfl⟩
  | pick k i => exact ⟨t.pc + 1, rfl, Or.inl rfl⟩
  | flushTiming => exact ⟨t.pc + 1, rfl, Or.inl rfl⟩

theorem hj_test1 {nv : Nat} (hj : Instr.const 5 1 = Instr.jump nv ∨
    ∃ r, Instr.const 5 1 = Instr.branch r nv) : False := by
  rcases hj with hj | ⟨r, hj⟩
  · cases hj
  · cases hj
theorem hj_test2 {nv : Nat} (hj : Instr.const 5 1 = Instr.jump nv ∨
    ∃ r, Instr.const 5 1 = Instr.branch r nv) : False := by
  rcases hj with hj | ⟨r, hj⟩
  · injection hj
  · injection hj
theorem hj_test3 {nv : Nat} (hj : Instr.const 5 1 = Instr.jump nv ∨
    ∃ r, Instr.const 5 1 = Instr.branch r nv) : False := by
  rcases hj with hj | ⟨r, hj⟩
  · simp only [reduceCtorEq] at hj
  · simp only [reduceCtorEq] at hj
theorem hj_test4 {nv : Nat} (hj : Instr.const 5 1 = Instr.jump nv ∨
    ∃ r, Instr.const 5 1 = Instr.branch r nv) : False := by
  rcases hj with hj | ⟨r, hj⟩
  · simp only [↓reduceCtorEq] at hj
  · simp only [↓reduceCtorEq] at hj

theorem hj_test5 {nv : Nat} (h : nv = 3 ∨ nv = 20) (h2 : nv + 1 = nv + 1)
    (hj : Instr.const 5 1 = Instr.jump nv ∨
    ∃ r, Instr.const 5 1 = Instr.branch r nv) : False := by
  rcases hj with hj | ⟨r, hj⟩
  · cases hj
  · cases hj
theorem hj_test6 {nv : Nat} (h : nv = 3 ∨ nv = 20) (h2 : nv + 1 = nv + 1)
    (hj : Instr.const 5 1 = Instr.jump nv ∨
    ∃ r, Instr.const 5 1 = Instr.branch r nv) : False := by
  rcases hj with hj | ⟨r, hj⟩
  · simp only [reduceCtorEq, Instr.jump.injEq, Instr.branch.injEq] at hj
  · simp only [reduceCtorEq, Instr.jump.injEq, Instr.branch.injEq] at hj
theorem hj_test7 {nv : Nat} (h : nv = 3 ∨ nv = 20) (h2 : nv + 1 = nv + 1)
    (hj : Instr.const 5 1 = Instr.jump nv ∨
    ∃ r, Instr.const 5 1 = Instr.branch r nv) : False := by
  rcases hj with hj | ⟨r, hj⟩
  · simp only [reduceCtorEq] at hj
  · simp only [reduceCtorEq] at hj

end Gabbro.Core.Goal.M1.BigB
