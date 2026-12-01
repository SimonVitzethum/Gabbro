module

public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 16 of machine B (`NonVacuous.GuaranteeList`):
  declared jumps. The witness is a single jump with no declaration.
-/


@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for jump independence: one jump with no declaration. -/
def evsJ : List Ev := [.jump 0 3]

/-- The run for jump independence. -/
def xJump : Execution := Execution.ofList evsJ (fun _ => 0) (fun _ => [])

/-- The only event of the jump run is its jump. -/
theorem xJump_cases : ∀ i (e : Ev), xJump.event i = some e → i = 0 ∧ e = .jump 0 3 := by
  intro i e h
  have h' : ([.jump 0 3] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- Membership in the jump list is the jump. -/
theorem xJump_mem_cases : ∀ {e : Ev}, e ∈ evsJ → e = .jump 0 3 := by
  intro e he
  simp only [evsJ, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the jump run lies in its list. -/
theorem xJump_mem_of {l : Nat} {e : Ev} (h : xJump.event l = some e) : e ∈ evsJ :=
  List.mem_of_getElem? h

/-- The jump run has no synchronisation. -/
theorem xJump_noSw : ∀ i j, ¬ Sw xJump i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ | ⟨c, c', m, q, hi, hj⟩
  · have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The jump run is well formed. -/
theorem xJump_wf : xJump.WellFormed := ofList_wellFormed _ _ _ xJump_noSw

/-- The jump run gives away no handle. -/
theorem xJump_noGives : ∀ c h s, ¬ xJump.Gives c h s := by
  intro c h s hg
  simp only [Execution.Gives] at hg
  rcases hg with ⟨size, owner, label, kind, purpose, dur, heq, _⟩ | ⟨d, a, heq⟩ | ⟨h0, heq, _, _, _⟩ <;>
    rcases xJump_mem_cases (xJump_mem_of heq) with h <;> cases h

/-- The jump run ends no cell. -/
theorem xJump_noEnds : ∀ f base gen, ¬ xJump.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
    rcases xJump_mem_cases (xJump_mem_of heq) with h <;> cases h

/-- The jump run is temporally safe. -/
theorem xJump_temporal : Temporal xJump := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xJump_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩
    exact (hu : False).elim
  · intro f g base gen hf hg
    exact (xJump_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, heq⟩ := hca
    have hc := xJump_cases a _ heq
    rcases hc with ⟨_, heq2⟩
    cases heq2

/-- The jump run satisfies every memory, effect and lock guarantee. -/
theorem xJump_memory : Spatial xJump ∧ Disjoint xJump ∧ RaceFree xJump ∧
    Current xJump ∧ NoLeak xJump ∧ Confined xJump ∧ RightsShrink xJump ∧
    LockDiscipline xJump ∧ AskProvenance xJump ∧ DevicePhase xJump ∧ ActiveOnly xJump ∧
    CrashConsistent xJump ∧ ConstTime xJump 0 ∧ BarrierComplete xJump := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h e a d hi
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, heq⟩ := ha
    have hc := xJump_cases a _ heq
    rcases hc with ⟨_, heq2⟩
    cases heq2
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xJump_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c m ch r a hi
      have hc := xJump_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c d h a hi
      have hc := xJump_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c h hi hh
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c d h a hi
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c h r hi
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · constructor
    · intro i c l rank hi
      have hc := xJump_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c l hi
      have hc := xJump_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c m hi
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c dev phase hi
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i e hi hin
    obtain ⟨s, hs, hstat, _⟩ := hin
    rcases hstat with h | ⟨k, h⟩ <;>
      (have hc := xJump_cases s _ h;
       rcases hc with ⟨_, heq⟩
       cases heq)
  · intro i hi w l hw hb
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c a b dur hi
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨fun i c g _ hi => ?_, fun i c g _ hi => ?_⟩
    all_goals
      have hc := xJump_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq

/-- The jump run keeps cryptographic hygiene. -/
theorem xJump_crypto : CryptoHygiene xJump := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    obtain ⟨c, dur, heq⟩ := hc
    have hcases := xJump_cases n _ heq
    rcases hcases with ⟨_, heq2⟩
    cases heq2
  · intro i c key nonce purpose algo d hi
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c key dest hi
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The jump run satisfies every remaining guarantee but its own. -/
theorem xJump_rest : NoDownFlow xJump ∧ Erasure xJump ∧
    TakeBackOrder xJump ∧ BudgetsMet xJump (fun _ => some 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i c m ch r a hi
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c d' hi d hdom n base size gen label kind purpose hcr hlabel hlt
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c h hi n size owner label kind purpose hcr hlabel
    have hc := xJump_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xJump_mem_cases he with rfl
          exact le_rfl)
      (by show (0:ℕ) ≤ 0; omega)

/-- The jump run violates declared jumps: nothing declares its target. -/
theorem xJump_viol : ¬ JumpDeclared xJump := by
  intro h
  obtain ⟨d, c', hd, _⟩ := h 0 0 3 rfl
  have hc := xJump_cases d _ hd
  rcases hc with ⟨_, heq⟩
  cases heq

/-- Declared jumps are independent: the jump run satisfies every other guarantee. -/
theorem jumpDeclared_independent : ∃ x d budget,
    (∀ j, j < guaranteeCount → j ≠ 16 → (GuaranteeList x d budget)[j]!) ∧
    ¬ (GuaranteeList x d budget)[16]! := by
  refine ⟨xJump, 0, fun _ => some 0, ?_, ?_⟩
  · intro j hj hne
    have hj' : j < 22 := hj
    interval_cases j
    · show xJump.WellFormed; exact xJump_wf
    · show Spatial xJump; exact xJump_memory.1
    · show Temporal xJump; exact xJump_temporal
    · show Disjoint xJump; exact xJump_memory.2.1
    · show RaceFree xJump; exact xJump_memory.2.2.1
    · show Current xJump; exact xJump_memory.2.2.2.1
    · show NoLeak xJump; exact xJump_memory.2.2.2.2.1
    · show Confined xJump; exact xJump_memory.2.2.2.2.2.1
    · show RightsShrink xJump; exact xJump_memory.2.2.2.2.2.2.1
    · show LockDiscipline xJump; exact xJump_memory.2.2.2.2.2.2.2.1
    · show AskProvenance xJump; exact xJump_memory.2.2.2.2.2.2.2.2.1
    · show DevicePhase xJump; exact xJump_memory.2.2.2.2.2.2.2.2.2.1
    · show ActiveOnly xJump; exact xJump_memory.2.2.2.2.2.2.2.2.2.2.1
    · show CrashConsistent xJump; exact xJump_memory.2.2.2.2.2.2.2.2.2.2.2.1
    · show ConstTime xJump 0; exact xJump_memory.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show BarrierComplete xJump; exact xJump_memory.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact (hne rfl).elim
    · show NoDownFlow xJump; exact xJump_rest.1
    · show CryptoHygiene xJump; exact xJump_crypto
    · show Erasure xJump; exact xJump_rest.2.1
    · show TakeBackOrder xJump; exact xJump_rest.2.2.1
    · show BudgetsMet xJump (fun _ => some 0); exact xJump_rest.2.2.2
  · show ¬ JumpDeclared xJump; exact xJump_viol

end Gabbro.Core.Axiomatic
