module

public import Core.Trusted.Axiomatic.Thread

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The program-counter successor of one instruction step on machine B (`PcNext`): a step
  reaches the following address unless the instruction is a jump (its target), a branch
  to its target (the following address is its target `pc + 1`, read as a branch to that
  address), or the lock wait on a lock instruction (the same address). This is the
  instruction-table level fact behind the spawn-once lemma of `SpawnOnce.lean`: which
  address a step reaches depends only on the instruction stood at, never on registers,
  answers or hardware (a stop has no silent or emitting step at all).
-/

/-- The addresses one silent or emitting step of instruction `i` from `pc` can reach. -/
def PcNext (i : Instr) (pc pc' : Nat) : Prop :=
  (pc' = pc + 1 ∧ (∀ k, i ≠ .jump k) ∧ i ≠ .stop) ∨ (∃ k, i = .jump k ∧ pc' = k) ∨
  (∃ r k, i = .branch r k ∧ pc' = k) ∨ (∃ l rk, i = .lock l rk ∧ pc' = pc)

/-- A silent step reaches the successor address of its instruction. -/
theorem silent_pc {x : Execution} {hashf : Nat → Nat → Nat} {c : Ctx} {n : Nat} {t : TCtl}
    {ins : Instr} {t' : TCtl} (hs : Silent x hashf c n t ins t') :
    PcNext ins t.pc t'.pc := by
  cases hs with
  | const r v =>
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · intro k hk
      cases hk
    · intro h
      cases h
  | jump k =>
    refine Or.inr (Or.inl ?_)
    exact ⟨k, rfl, rfl⟩
  | branchTaken r k _ =>
    refine Or.inr (Or.inr (Or.inl ?_))
    exact ⟨r, k, rfl, rfl⟩
  | branchNext r k _ =>
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · intro k hk
      cases hk
    · intro h
      cases h
  | arith o r a b =>
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · intro k hk
      cases hk
    · intro h
      cases h
  | take m q j msg _ _ _ _ _ =>
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · intro k hk
      cases hk
    · intro h
      cases h
  | takeNone m q _ =>
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · intro k hk
      cases hk
    · intro h
      cases h
  | hash r a b =>
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · intro k hk
      cases hk
    · intro h
      cases h
  | msgPresent r m =>
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · intro k hk
      cases hk
    · intro h
      cases h
  | msgPayload r m =>
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · intro k hk
      cases hk
    · intro h
      cases h
  | pick k i =>
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · intro k hk
      cases hk
    · intro h
      cases h
  | flushTiming =>
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · intro k hk
      cases hk
    · intro h
      cases h

/-- An emitting step reaches the successor address of its instruction. -/
theorem emits_pc {x : Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat}
    {t : TCtl} {ins : Instr} {e : Ev} {t' : TCtl}
    (hs : Emits x hw dur c i t ins e t') :
    PcNext ins t.pc t'.pc := by
  cases hs with
  | alloc k size label kind purpose layout exec base gen owner _ _ _ _ _ _ =>
    refine Or.inl ⟨?_, ?_, ?_⟩ <;> first
      | exact rfl
      | (intro x hx
         simp only [reduceCtorEq] at hx)
  | free k =>
    refine Or.inl ⟨?_, ?_, ?_⟩ <;> first
      | exact rfl
      | (intro x hx
         simp only [reduceCtorEq] at hx)
  | lockWait l rank =>
    refine Or.inr (Or.inr (Or.inr ?_))
    exact ⟨l, rank, rfl, rfl⟩

end Gabbro.Core.Goal.M1
