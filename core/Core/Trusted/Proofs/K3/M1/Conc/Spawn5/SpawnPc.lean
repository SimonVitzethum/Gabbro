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
    simp only [PcNext]
    exact Or.inl ⟨rfl, ⟨fun k hk => by cases hk, fun h => by cases h⟩⟩
  | jump k =>
    simp only [PcNext]
    exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
  | branchTaken r k _ =>
    simp only [PcNext]
    exact Or.inr (Or.inr (Or.inl ⟨r, k, rfl, rfl⟩))
  | branchNext r k _ =>
    simp only [PcNext]
    exact Or.inr (Or.inr (Or.inl ⟨r, k + 1, rfl, rfl⟩))
  | arith o r a b =>
    simp only [PcNext]
    exact Or.inl ⟨rfl, ⟨fun k hk => by cases hk, fun h => by cases h⟩⟩
  | take m q j msg _ _ _ _ _ =>
    simp only [PcNext]
    exact Or.inl ⟨rfl, ⟨fun k hk => by cases hk, fun h => by cases h⟩⟩
  | takeNone m q _ =>
    simp only [PcNext]
    exact Or.inl ⟨rfl, ⟨fun k hk => by cases hk, fun h => by cases h⟩⟩
  | hash r a b =>
    simp only [PcNext]
    exact Or.inl ⟨rfl, ⟨fun k hk => by cases hk, fun h => by cases h⟩⟩
  | msgPresent r m =>
    simp only [PcNext]
    exact Or.inl ⟨rfl, ⟨fun k hk => by cases hk, fun h => by cases h⟩⟩
  | msgPayload r m =>
    simp only [PcNext]
    exact Or.inl ⟨rfl, ⟨fun k hk => by cases hk, fun h => by cases h⟩⟩
  | pick k i =>
    simp only [PcNext]
    exact Or.inl ⟨rfl, ⟨fun k hk => by cases hk, fun h => by cases h⟩⟩
  | flushTiming =>
    simp only [PcNext]
    exact Or.inl ⟨rfl, ⟨fun k hk => by cases hk, fun h => by cases h⟩⟩

/-- An emitting step reaches the successor address of its instruction. -/
theorem emits_pc {x : Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat}
    {t : TCtl} {ins : Instr} {e : Ev} {t' : TCtl}
    (hs : Emits x hw dur c i t ins e t') :
    PcNext ins t.pc t'.pc := by
  cases hs <;> simp only [PcNext] <;> first
    | exact Or.inl ⟨rfl, ⟨fun k hk => by cases hk, fun h => by cases h⟩⟩
    | exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))

end Gabbro.Core.Goal.M1
