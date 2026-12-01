module

public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 15 of machine B (`NonVacuous.GuaranteeList`):
  barrier completeness. The witness is a single barrier of an empty group.
-/


@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for barrier independence: one barrier of an empty group. -/
def evsB : List Ev := [.barrier 0 7 0]

/-- The run for barrier independence. -/
def xBarrier : Execution := Execution.ofList evsB (fun _ => 0) (fun _ => [])

/-- The only event of the barrier run is its barrier. -/
theorem xBarrier_cases : ∀ i (e : Ev), xBarrier.event i = some e → i = 0 ∧ e = .barrier 0 7 0 := by
  intro i e h
  have h' : ([.barrier 0 7 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- Membership in the barrier list is the barrier. -/
theorem xBarrier_mem_cases : ∀ {e : Ev}, e ∈ evsB → e = .barrier 0 7 0 := by
  intro e he
  simp only [evsB, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the barrier run lies in its list. -/
theorem xBarrier_mem_of {l : Nat} {e : Ev} (h : xBarrier.event l = some e) : e ∈ evsB :=
  List.mem_of_getElem? h

/-- The barrier run has no synchronisation. -/
theorem xBarrier_noSw : ∀ i j, ¬ Sw xBarrier i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ | ⟨c, c', m, q, hi, hj⟩
  · have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The barrier run is well formed. -/
theorem xBarrier_wf : xBarrier.WellFormed := ofList_wellFormed _ _ _ xBarrier_noSw

/-- The barrier run gives away no handle. -/
theorem xBarrier_noGives : ∀ c h s, ¬ xBarrier.Gives c h s := by
  intro c h s hg
  simp only [Execution.Gives] at hg
  rcases hg with ⟨size, owner, label, kind, purpose, dur, heq, _⟩ | ⟨d, a, heq⟩ | ⟨h0, heq, _, _, _⟩ <;>
    rcases xBarrier_mem_cases (xBarrier_mem_of heq) with h <;> cases h

/-- The barrier run ends no cell. -/
theorem xBarrier_noEnds : ∀ f base gen, ¬ xBarrier.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
    rcases xBarrier_mem_cases (xBarrier_mem_of heq) with h <;> cases h

/-- The barrier run is temporally safe. -/
theorem xBarrier_temporal : Temporal xBarrier := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩
    exact (hu : False).elim
  · intro f g base gen hf hg
    exact (xBarrier_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, heq⟩ := hca
    have hc := xBarrier_cases a _ heq
    rcases hc with ⟨_, heq2⟩
    cases heq2

/-- The barrier run satisfies every memory, effect and lock guarantee. -/
theorem xBarrier_memory : Spatial xBarrier ∧ Disjoint xBarrier ∧ RaceFree xBarrier ∧
    Current xBarrier ∧ NoLeak xBarrier ∧ Confined xBarrier ∧ RightsShrink xBarrier ∧
    LockDiscipline xBarrier ∧ AskProvenance xBarrier ∧ DevicePhase xBarrier ∧ ActiveOnly xBarrier ∧
    CrashConsistent xBarrier ∧ ConstTime xBarrier 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h e a d hi
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, heq⟩ := ha
    have hc := xBarrier_cases a _ heq
    rcases hc with ⟨_, heq2⟩
    cases heq2
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xBarrier_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c m ch r a hi
      have hc := xBarrier_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c d h a hi
      have hc := xBarrier_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c h hi hh
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c d h a hi
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c h r hi
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · constructor
    · intro i c l rank hi
      have hc := xBarrier_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c l hi
      have hc := xBarrier_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c m hi
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c dev phase hi
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i e hi hin
    obtain ⟨s, hs, hstat, _⟩ := hin
    rcases hstat with h | ⟨k, h⟩ <;>
      (have hc := xBarrier_cases s _ h;
       rcases hc with ⟨_, heq⟩
       cases heq)
  · intro i hi w l hw hb
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c a b dur hi
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The barrier run keeps cryptographic hygiene. -/
theorem xBarrier_crypto : CryptoHygiene xBarrier := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    obtain ⟨c, dur, heq⟩ := hc
    have hcases := xBarrier_cases n _ heq
    rcases hcases with ⟨_, heq2⟩
    cases heq2
  · intro i c key nonce purpose algo d hi
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c key dest hi
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The barrier run satisfies every remaining guarantee but its own. -/
theorem xBarrier_rest : JumpDeclared xBarrier ∧ NoDownFlow xBarrier ∧
    Erasure xBarrier ∧ TakeBackOrder xBarrier ∧ BudgetsMet xBarrier (fun _ => some 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c s hi
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c m ch r a hi
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c d' hi d hdom n base size gen label kind purpose hcr hlabel hlt
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c h hi n size owner label kind purpose hcr hlabel
    have hc := xBarrier_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xBarrier_mem_cases he with rfl
          exact le_rfl)
      (by show (0:ℕ) ≤ 0; omega)

/-- The barrier run violates barrier completeness: its group is empty. -/
theorem xBarrier_viol : ¬ BarrierComplete xBarrier := by
  intro h
  have hm : (0 : Ctx) ∈ ([] : List Ctx) := (h.1 0 0 7 0 rfl).1
  exact List.not_mem_nil hm

/-- Barrier completeness is independent: the barrier run satisfies every other guarantee. -/
theorem barrierComplete_independent : ∃ x d budget,
    (∀ j, j < guaranteeCount → j ≠ 15 → (GuaranteeList x d budget)[j]!) ∧
    ¬ (GuaranteeList x d budget)[15]! := by
  refine ⟨xBarrier, 0, fun _ => some 0, ?_, ?_⟩
  · intro j hj hne
    have hj' : j < 22 := hj
    interval_cases j
    · show xBarrier.WellFormed; exact xBarrier_wf
    · show Spatial xBarrier; exact xBarrier_memory.1
    · show Temporal xBarrier; exact xBarrier_temporal
    · show Disjoint xBarrier; exact xBarrier_memory.2.1
    · show RaceFree xBarrier; exact xBarrier_memory.2.2.1
    · show Current xBarrier; exact xBarrier_memory.2.2.2.1
    · show NoLeak xBarrier; exact xBarrier_memory.2.2.2.2.1
    · show Confined xBarrier; exact xBarrier_memory.2.2.2.2.2.1
    · show RightsShrink xBarrier; exact xBarrier_memory.2.2.2.2.2.2.1
    · show LockDiscipline xBarrier; exact xBarrier_memory.2.2.2.2.2.2.2.1
    · show AskProvenance xBarrier; exact xBarrier_memory.2.2.2.2.2.2.2.2.1
    · show DevicePhase xBarrier; exact xBarrier_memory.2.2.2.2.2.2.2.2.2.1
    · show ActiveOnly xBarrier; exact xBarrier_memory.2.2.2.2.2.2.2.2.2.2.1
    · show CrashConsistent xBarrier; exact xBarrier_memory.2.2.2.2.2.2.2.2.2.2.2.1
    · show ConstTime xBarrier 0; exact xBarrier_memory.2.2.2.2.2.2.2.2.2.2.2.2
    · exact (hne rfl).elim
    · show JumpDeclared xBarrier; exact xBarrier_rest.1
    · show NoDownFlow xBarrier; exact xBarrier_rest.2.1
    · show CryptoHygiene xBarrier; exact xBarrier_crypto
    · show Erasure xBarrier; exact xBarrier_rest.2.2.1
    · show TakeBackOrder xBarrier; exact xBarrier_rest.2.2.2.1
    · show BudgetsMet xBarrier (fun _ => some 0); exact xBarrier_rest.2.2.2.2
  · show ¬ BarrierComplete xBarrier; exact xBarrier_viol

end Gabbro.Core.Axiomatic
