module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/-
  Independence of guarantee 16 of machine B (`NonVacuous.GuaranteeList`): order
  obligations. The witness is a single requirement of a point nobody marked; with no memory event
  present, every other guarantee holds vacuously.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for order-obligation independence: one unmet requirement. -/
def evsR : List Ev := [.require 0 5]

/-- The run for order-obligation independence. -/
def xReq : Execution := Execution.ofList evsR (fun _ => 0)

/-- The only event of the requirement run is its requirement. -/
theorem xReq_cases : ∀ i (e : Ev), xReq.event i = some e → i = 0 ∧ e = .require 0 5 := by
  intro i e h
  have h' : ([.require 0 5] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- Membership in the requirement list is the requirement. -/
theorem xReq_mem_cases : ∀ {e : Ev}, e ∈ evsR → e = .require 0 5 := by
  intro e he
  simp only [evsR, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the requirement run lies in its list. -/
theorem xReq_mem_of {l : Nat} {e : Ev} (h : xReq.event l = some e) : e ∈ evsR :=
  List.mem_of_getElem? h

/-- The requirement run has no synchronisation. -/
theorem xReq_noSw : ∀ i j, ¬ Sw xReq i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals (try rcases hi with hi | hi) <;> have hc := xReq_cases _ _ hi <;> rcases hc with ⟨_, heq⟩ <;> cases heq
  · have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xReq_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xReq_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xReq_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xReq_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xReq_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xReq_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xReq_cases i _ hp.1
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩ <;> cases heq
  · have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩ <;> cases heq

/-- The requirement run is well formed. -/
theorem xReq_wf : xReq.WellFormed := ofList_wellFormed _ _ xReq_noSw

/-- The requirement run gives away no handle. -/
theorem xReq_noGives : ∀ c h s, ¬ xReq.Gives c h s := by
  intro c h s hg
  simp only [Execution.Gives] at hg
  rcases hg with ⟨size, owner, label, kind, purpose, dur, _, _, heq, _⟩ |
    ⟨size, owner, label, kind, purpose, dur, _, _, _, heq, _⟩ | ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨h0, _, heq, _, _⟩ | ⟨_, _, _, heq, _⟩ <;>
    rcases xReq_mem_cases (xReq_mem_of heq) with h <;> cases h

/-- No context holds a handle in the requirement run. -/
theorem xReq_noHolds : ∀ c h i, ¬ xReq.Holds c h i := by
  intro c h i hh
  obtain ⟨s, _, hg, _⟩ := hh
  exact xReq_noGives _ _ _ hg

/-- The requirement run ends no cell. -/
theorem xReq_noEnds : ∀ f base gen, ¬ xReq.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
    rcases xReq_mem_cases (xReq_mem_of heq) with h <;> cases h

/-- The requirement run is temporally safe. -/
theorem xReq_temporal : Temporal xReq := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hi hu
    have hc := xReq_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩
    exact (hu : False).elim
  · intro i c key dest hev
    rcases xReq_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xReq_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact (xReq_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xReq_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ <;> cases heq2

  · intro i l w h e hi _
    obtain ⟨rfl, heq⟩ := xReq_cases i _ hi
    cases heq
  · intro i l hi
    obtain ⟨rfl, heq⟩ := xReq_cases i _ hi
    cases heq
  · intro i h e v hi
    obtain ⟨rfl, heq⟩ := xReq_cases i _ hi
    cases heq
  · intro i h e v w hi _
    obtain ⟨rfl, heq⟩ := xReq_cases i _ hi
    cases heq

/-- The requirement run satisfies every guarantee that needs a memory event. -/

theorem xReq_memory : Spatial xReq ∧ Disjoint xReq ∧ RaceFree xReq ∧
    Current xReq ∧ NoLeak xReq ∧ Confined xReq := by
  have hsize : ∀ a b s g o l k p, xReq.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xReq_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ <;> cases heq2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
    intro i h e a d hi
    have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
    · intro i h e hi
      have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xReq_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ <;> cases heq2
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      have hc := xReq_cases j _ hdrain
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      have hc := xReq_cases i _ hdrain
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i j h e a d h' e' v w _ hj _ _ _
      have hc := xReq_cases j _ hj
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i j h' e' v w h e a d hi _ _ _ _
      have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c m ch r a hi
      have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c d h a shp hi
      have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi hh
      have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xReq_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
      · intro w hw hwi
        have hc := xReq_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
    · intro i c d h shp hi hh
      have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xReq_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
      · intro w hw hwi
        have hc := xReq_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xReq_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
      · intro w hw hwi
        have hc := xReq_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
  · intro i c d h a shp hi
    have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
/-- The requirement run keeps cryptographic hygiene. -/
theorem xReq_crypto : CryptoHygiene xReq := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases hc with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hcases := xReq_cases n _ heq <;> rcases hcases with ⟨_, heq2⟩ <;> cases heq2
  · intro i c key nonce purpose algo d nf hi
    have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c key dest hi
    have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · have hc := xReq_cases i _ hct
      rcases hc with ⟨_, heq⟩
      cases heq
    · have hc := xReq_cases i _ hct
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c key dest hi
    have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

  · intro i hi
    have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

  · intro i hi
    have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The requirement run satisfies every control, flow and secret guarantee but time. -/
theorem xReq_rest :
    LockDiscipline xReq ∧ AskProvenance xReq ∧ NoDownFlow xReq (fun ch => ch) ∧ Erasure xReq (fun _ => false) ∧ BudgetsMet xReq (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c l hi
      have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro _ _ i c m _ _ hi
    have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c m ch r a hi
    have hc := xReq_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
    · have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · have hc := xReq_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
      all_goals
        have hc := xReq_cases i _ he
        rcases hc with ⟨_, heq⟩
        cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
      all_goals
        have hc := xReq_cases i _ he
        rcases hc with ⟨_, heq⟩
        cases heq
  · exact ofList_budgetsMet _ 1 8
      (by intro e he
          rcases xReq_mem_cases he with rfl
          exact Nat.zero_le _)
      (by show (1:ℕ) ≤ 8; omega)

/-- The requirement run violates constant time: its requirement does not take the declared duration. -/
theorem xReq_const : ConstTime xReq (some 0) := by
  intro i c a b dur fa fb told n hi hn
  cases hn
  have hc := xReq_cases i _ hi
  rcases hc with ⟨_, heq⟩
  cases heq

/-- The requirement run violates the order obligations: nobody marked the point. -/
theorem xReq_viol : ¬ Required xReq := by
  intro h
  obtain ⟨j, c, hj, _⟩ := h 0 0 5 rfl
  have hc := xReq_cases j _ hj
  rcases hc with ⟨_, heq⟩
  cases heq

/-- Order obligations are independent: the requirement run satisfies every other guarantee. -/
theorem required_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 15 → (GuaranteeList xReq (fun ch => ch) (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList xReq (fun ch => ch) (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false) true)[15]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xReq.WellFormed; exact xReq_wf
    · show Spatial xReq; exact xReq_memory.1
    · show Temporal xReq; exact xReq_temporal
    · show Disjoint xReq; exact xReq_memory.2.1
    · show RaceFree xReq; exact xReq_memory.2.2.1
    · show Current xReq; exact xReq_memory.2.2.2.1
    · show NoLeak xReq; exact xReq_memory.2.2.2.2.1
    · show Confined xReq; exact xReq_memory.2.2.2.2.2
    · show LockDiscipline xReq; exact xReq_rest.1
    · show AskProvenance xReq; exact xReq_rest.2.1
    · show ConstTime xReq (some 0); exact xReq_const
    · show NoDownFlow xReq (fun ch => ch); exact xReq_rest.2.2.1
    · show CryptoHygiene xReq; exact xReq_crypto
    · show Erasure xReq (fun _ => false); exact xReq_rest.2.2.2.1
    · show BudgetsMet xReq (fun _ => some 8); exact xReq_rest.2.2.2.2
    · exact (hne rfl).elim
    · show CrashConsistent xReq (fun _ => true) true; exact crash_ofList _ _ rfl
    · show LockExclusive xReq; exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xReq; exact readsFromReal_ofList _ _ rfl
  · show ¬ Required xReq; exact xReq_viol

theorem required_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 15 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
    ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[15]! :=
  ⟨xReq, some 0, fun _ => some 8, fun _ => true, fun _ => false, required_independent_core⟩

end Gabbro.Core.Axiomatic
