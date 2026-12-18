module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Templates
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.StepClass
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.DeclFacts

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The reachable-state invariant of the image of `p_ends` on S (assignment K3-W9): only thread
  `0`, at an address of `endsTemplate`, with the registers the template has written on the way
  (the answer in `rax` at address `3`, saved in `r12` from address `4`, `1` in `rbx` from
  address `5`, the comparison flags at address `6`, and the saved answer `1` throughout the
  sending loop at addresses `9` to `16` unless the thread has exited there).
-/

/-- The reachable-state invariant for runs of the image of `p_ends`. -/
def endsInv (s : S.SState) : Prop :=
  (∀ j, j ≠ 0 → s.threads j = none) ∧ (∃ t, s.threads 0 = some t) ∧
  (∀ t, s.threads 0 = some t →
    t.entry = 0 ∧ t.buf = [] ∧ t.rip ≤ 16 ∧
    (t.blocked = true → t.rip = 2) ∧
    (t.done = true → t.rip = 9) ∧
    (1 ≤ t.rip → t.reg .rdi = 0) ∧
    (t.rip = 2 → t.reg .rax = 0) ∧
    (t.rip = 8 → t.reg .rax = 4) ∧
    (t.rip = 15 → t.reg .rax = 1) ∧
    (4 ≤ t.rip → t.rip ≤ 7 → t.reg .r12 = t.reg .rax) ∧
    (3 ≤ t.rip → t.rip ≤ 7 → t.reg .rax < 2 ^ 64) ∧
    (5 ≤ t.rip → t.reg .rbx = 1) ∧
    (t.rip = 6 → t.flags = S.cmpFlags (t.reg .rax) (t.reg .rbx)) ∧
    (9 ≤ t.rip → t.done = false → t.reg .r12 = 1)) ∧
  s.stopping = []

/-- The start state satisfies the invariant of `p_ends`. -/
theorem endsInv_start (os : S.Os) : endsInv (S.SState.start os) := by
  refine ⟨fun j hj => ?_, ⟨S.Thread.start os.startRegs os.startFlags, rfl⟩, fun t ht => ?_,
    rfl⟩
  · show (if j = 0 then some (S.Thread.start os.startRegs os.startFlags) else none) = none
    rw [if_neg hj]
  · have ht0 : t = S.Thread.start os.startRegs os.startFlags := by
      have h0 : (S.SState.start os).threads 0 =
          some (S.Thread.start os.startRegs os.startFlags) := rfl
      rw [h0] at ht
      cases ht
      rfl
    subst ht0
    have hrip0 : (S.Thread.start os.startRegs os.startFlags).rip = 0 := rfl
    refine ⟨rfl, rfl, Nat.zero_le 16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      cases h
    · intro h
      cases h
    · intro h
      rw [hrip0] at h
      exact absurd h (by omega)
    · intro h
      rw [hrip0] at h
      exact absurd h (by omega)
    · intro h
      rw [hrip0] at h
      exact absurd h (by omega)
    · intro h
      rw [hrip0] at h
      exact absurd h (by omega)
    · intro h _
      rw [hrip0] at h
      exact absurd h (by omega)
    · intro h _
      rw [hrip0] at h
      exact absurd h (by omega)
    · intro h
      rw [hrip0] at h
      exact absurd h (by omega)
    · intro h
      rw [hrip0] at h
      exact absurd h (by omega)
    · intro h _
      rw [hrip0] at h
      exact absurd h (by omega)

/-- Every instruction of `endsTemplate` is a template register instruction. -/
theorem endsTemplate_kind : ∀ i ∈ endsTemplate.map Prod.fst, RegInstr i := by
  intro i hi
  simp only [endsTemplate, List.map_cons, List.map_nil, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact Or.inl ⟨.rdi, 0, lt_two_pow64 0 (by omega), rfl⟩
  · exact Or.inl ⟨.rax, 0, lt_two_pow64 0 (by omega), rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact Or.inr (Or.inl ⟨.r12, .rax, rfl⟩)
  · exact Or.inl ⟨.rbx, 1, lt_two_pow64 1 (by omega), rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨.rax, .rbx, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.e, 9, rfl⟩)))))
  · exact Or.inl ⟨.rax, 4, lt_two_pow64 4 (by omega), rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact Or.inl ⟨.rdi, 0, lt_two_pow64 0 (by omega), rfl⟩
  · exact Or.inl ⟨.rsi, 0, lt_two_pow64 0 (by omega), rfl⟩
  · exact Or.inl ⟨.rdx, 0, lt_two_pow64 0 (by omega), rfl⟩
  · exact Or.inl ⟨.r10, 0, lt_two_pow64 0 (by omega), rfl⟩
  · exact Or.inl ⟨.r8, 0, lt_two_pow64 0 (by omega), rfl⟩
  · exact Or.inl ⟨.rax, 1, lt_two_pow64 1 (by omega), rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨9, rfl⟩))))

/-- The syscall addresses of `endsTemplate` carry call numbers `0`, `4`, `1`. -/
theorem ends_syscall_rax {M : CodeModel}
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    {t : S.Thread} (ht2 : t.rip = 2 → t.reg .rax = 0) (ht8 : t.rip = 8 → t.reg .rax = 4)
    (ht15 : t.rip = 15 → t.reg .rax = 1) (hrip : t.rip ≤ 16) :
    (M.simage p_ends).code t.rip = some .syscall →
      t.reg .rax = 0 ∨ t.reg .rax = 1 ∨ t.reg .rax = 4 := by
  intro hsys
  have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨ t.rip = 5 ∨
      t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨ t.rip = 11 ∨
      t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨ t.rip = 16 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · exact Or.inl (ht2 h)
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · exact Or.inr (Or.inr (ht8 h))
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
  · exact Or.inr (Or.inl (ht15 h))
  · rw [ends_code_table hf ht, h] at hsys
    simp only [↓reduceIte, Option.some.injEq] at hsys
    cases hsys
