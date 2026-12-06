module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 14 of machine B (`NonVacuous.GuaranteeList`): constant
  time. The witness is a single mistimed comparison; with no memory event present,
  every other guarantee holds vacuously.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for constant-time independence: one mistimed comparison. -/
def evsT : List Ev := [.ctEq 0 5 7 1]

/-- The run for constant-time independence. -/
def xTime : Execution := Execution.ofList evsT (fun _ => 0)

/-- The only event of the time run is its comparison. -/
theorem xTime_cases : ∀ i (e : Ev), xTime.event i = some e → i = 0 ∧ e = .ctEq 0 5 7 1 := by
  intro i e h
  have h' : ([.ctEq 0 5 7 1] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- Membership in the time list is the comparison. -/
theorem xTime_mem_cases : ∀ {e : Ev}, e ∈ evsT → e = .ctEq 0 5 7 1 := by
  intro e he
  simp only [evsT, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the time run lies in its list. -/
theorem xTime_mem_of {l : Nat} {e : Ev} (h : xTime.event l = some e) : e ∈ evsT :=
  List.mem_of_getElem? h

/-- The time run has no synchronisation. -/
theorem xTime_noSw : ∀ i j, ¬ Sw xTime i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, hi, hj⟩ |
    ⟨c, c', hi, hj⟩
  · have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      have hc := xTime_cases _ _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The time run is well formed. -/
theorem xTime_wf : xTime.WellFormed := ofList_wellFormed _ _ xTime_noSw

/-- The time run gives away no handle. -/
theorem xTime_noGives : ∀ c h s, ¬ xTime.Gives c h s := by
  intro c h s hg
  simp only [Execution.Gives] at hg
  rcases hg with ⟨size, owner, label, kind, purpose, dur, _, heq, _⟩ | ⟨d, a, heq⟩ | ⟨d, heq⟩ | ⟨h0, heq, _, _, _⟩ <;>
    rcases xTime_mem_cases (xTime_mem_of heq) with h <;> cases h

/-- No context holds a handle in the time run. -/
theorem xTime_noHolds : ∀ c h i, ¬ xTime.Holds c h i := by
  intro c h i hh
  obtain ⟨s, _, hg, _⟩ := hh
  exact xTime_noGives _ _ _ hg

/-- The time run ends no cell. -/
theorem xTime_noEnds : ∀ f base gen, ¬ xTime.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
    rcases xTime_mem_cases (xTime_mem_of heq) with h <;> cases h

/-- The time run is temporally safe. -/
theorem xTime_temporal : Temporal xTime := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xTime_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩
    exact (hu : False).elim
  · intro f g base gen hf hg
    exact (xTime_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, _, heq⟩ := hca
    have hc := xTime_cases a _ heq
    rcases hc with ⟨_, heq2⟩
    cases heq2

/-- The time run satisfies every guarantee that needs a memory event. -/
theorem xTime_memory : Spatial xTime ∧ Disjoint xTime ∧ RaceFree xTime ∧
    Current xTime ∧ NoLeak xTime ∧ Confined xTime ∧ RightsShrink xTime := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h e a d hi
    have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, _, heq⟩ := ha
    have hc := xTime_cases a _ heq
    rcases hc with ⟨_, heq2⟩
    cases heq2
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xTime_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c m ch r a hi
      have hc := xTime_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c d h a hi
      have hc := xTime_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c h hi hh
    have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c d h a hi
    have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c h r hi
    have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The time run keeps cryptographic hygiene. -/
theorem xTime_crypto : CryptoHygiene xTime := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    obtain ⟨c, dur, _, heq⟩ := hc
    have hcases := xTime_cases n _ heq
    rcases hcases with ⟨_, heq2⟩
    cases heq2
  · intro i c key nonce purpose algo d hi
    have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c key dest hi
    have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The time run satisfies every control, flow and secret guarantee but time. -/
theorem xTime_rest :
    LockDiscipline xTime ∧ AskProvenance xTime ∧ NoDownFlow xTime ∧ Erasure xTime (fun _ => false) ∧ BudgetsMet xTime (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      have hc := xTime_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c l hi
      have hc := xTime_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro _ _ i c m _ _ hi
    have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c m ch r a hi
    have hc := xTime_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
      have hc := xTime_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · exact ofList_budgetsMet _ 1 8
      (by intro e he
          rcases xTime_mem_cases he with rfl
          exact Nat.zero_le _)
      (by show (1:ℕ) ≤ 8; omega)

/-- The time run violates constant time: its comparison does not take the declared duration. -/
theorem xTime_viol : ¬ ConstTime xTime (some 0) := by
  intro h
  have hdur := h 0 0 5 7 1 0 rfl rfl
  cases hdur

/-- Constant time is independent: the time run satisfies every other guarantee. -/
theorem constTime_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 11 → (GuaranteeList xTime (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xTime (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[11]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 20 := hj
    interval_cases j
    · show xTime.WellFormed; exact xTime_wf
    · show Spatial xTime; exact xTime_memory.1
    · show Temporal xTime; exact xTime_temporal
    · show Disjoint xTime; exact xTime_memory.2.1
    · show RaceFree xTime; exact xTime_memory.2.2.1
    · show Current xTime; exact xTime_memory.2.2.2.1
    · show NoLeak xTime; exact xTime_memory.2.2.2.2.1
    · show Confined xTime; exact xTime_memory.2.2.2.2.2.1
    · show RightsShrink xTime; exact xTime_memory.2.2.2.2.2.2
    · show LockDiscipline xTime; exact xTime_rest.1
    · show AskProvenance xTime; exact xTime_rest.2.1
    · exact (hne rfl).elim
    · show NoDownFlow xTime; exact xTime_rest.2.2.1
    · show CryptoHygiene xTime; exact xTime_crypto
    · show Erasure xTime (fun _ => false); exact xTime_rest.2.2.2.1
    · show BudgetsMet xTime (fun _ => some 8); exact xTime_rest.2.2.2.2
    · show Required xTime; exact required_ofList _ _ rfl
    · show CrashConsistent xTime (fun _ => true); exact crash_ofList _ _ rfl
    · show LockExclusive xTime; exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xTime; exact readsFromReal_ofList _ _ rfl
  · show ¬ ConstTime xTime (some 0); exact xTime_viol

theorem constTime_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 11 → (GuaranteeList x d budget recover outside)[j]!) ∧
    ¬ (GuaranteeList x d budget recover outside)[11]! :=
  ⟨xTime, some 0, fun _ => some 8, fun _ => true, fun _ => false, constTime_independent_core⟩

end Gabbro.Core.Axiomatic
