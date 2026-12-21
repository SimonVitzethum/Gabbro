module
public import Core.Trusted.Proofs.Axiomatic.Extra.Lock
public import Core.Trusted.Proofs.Axiomatic.Extra.New.PreemptSilent
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
public import Core.Trusted.Proofs.Axiomatic.Extra.New.WitEx
import Mathlib.Tactic.IntervalCases
/-
  Two contexts wait for one lock; the first acquires it, a mark of it is required by the second, which then
  acquires the lock still unreleased. Waits and acquisitions are ordered (the first acquisition happens-before
  the second through the mark), so `LockFifo` holds over B while `LockExclusive` fails.
-/
@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The exclusion run satisfies every guarantee that needs a memory event. -/
theorem xEx2_memory : Spatial xEx2 ∧ Disjoint xEx2 ∧ RaceFree xEx2 ∧
    Current xEx2 ∧ NoLeak xEx2 ∧ Confined xEx2 := by
  have hsize : ∀ a b s g o l k p, xEx2.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xEx2_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
    intro i h e a d hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e hi
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xEx2_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      have hc := xEx2_cases j _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      have hc := xEx2_cases i _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w _ hdrain _ _
      have hc := xEx2_cases j _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hdrain _ _ _
      have hc := xEx2_cases i _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c m ch r a hi
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi hh
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi hh
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The exclusion run keeps cryptographic hygiene. -/
theorem xEx2_crypto : CryptoHygiene xEx2 := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases hc with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hcases := xEx2_cases n _ heq <;> rcases hcases with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  · intro i c key nonce purpose algo d nf hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb hct
    constructor <;> intro n size owner label purpose hc
    · have hc := xEx2_cases i _ hct
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · have hc := xEx2_cases i _ hct
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

  · intro i hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

  · intro i hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The exclusion run satisfies every control, flow and secret guarantee but time. -/
theorem xEx2_rest :
    LockDiscipline xEx2 ∧ AskProvenance xEx2 ∧ NoDownFlow xEx2 ∧ Erasure xEx2 (fun _ => false) ∧ BudgetsMet xEx2 (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact xEx2_lockDiscipline
  · intro _ _ i c m _ _ hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hi => ?_,
      fun i h hi => ?_⟩
    · rcases xEx2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xEx2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (rcases xEx2_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (rcases xEx2_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · exact ofList_budgetsMet _ 1 8
      (by intro e he
          rcases xEx2_mem_cases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
      (by show (6:ℕ) ≤ 8; omega)

/-- The exclusion run keeps constant time: it has no comparison. -/
theorem xEx2_const : ConstTime xEx2 (some 0) := by
  intro i c a b dur fa fb n hi hn
  cases hn
  have hc := xEx2_cases i _ hi
  rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xEx2_required : Required xEx2 := by
  intro i c p hi
  rcases xEx2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
    exact ⟨2, 0, rfl, xEx2_hb23, xEx2_noCrash 2 3⟩
  · cases heq
  · cases heq

/-- The exclusion run violates mutual exclusion: neither acquisition is released. -/
theorem xEx2_viol : ¬ LockExclusive xEx2 := by
  intro h
  rcases h 1 5 0 1 7 1 1 rfl rfl (by decide) with ⟨t, ht, _⟩ | ⟨t, ht, _⟩ | hcb | hcb
  · rcases xEx2_cases t _ ht with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xEx2_cases t _ ht with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact noCrashBetween_ofList rfl hcb
  · exact noCrashBetween_ofList rfl hcb

/-- Mutual exclusion is independent: the exclusion run satisfies every other guarantee. -/
theorem xEx2_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 17 → (GuaranteeList xEx2 (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList xEx2 (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false) true)[17]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xEx2.WellFormed; exact xEx2_wf
    · show Spatial xEx2; exact xEx2_memory.1
    · show Temporal xEx2; exact xEx2_temporal
    · show Disjoint xEx2; exact xEx2_memory.2.1
    · show RaceFree xEx2; exact xEx2_memory.2.2.1
    · show Current xEx2; exact xEx2_memory.2.2.2.1
    · show NoLeak xEx2; exact xEx2_memory.2.2.2.2.1
    · show Confined xEx2; exact xEx2_memory.2.2.2.2.2
    · show LockDiscipline xEx2; exact xEx2_rest.1
    · show AskProvenance xEx2; exact xEx2_rest.2.1
    · show ConstTime xEx2 (some 0); exact xEx2_const
    · show NoDownFlow xEx2; exact xEx2_rest.2.2.1
    · show CryptoHygiene xEx2; exact xEx2_crypto
    · show Erasure xEx2 (fun _ => false); exact xEx2_rest.2.2.2.1
    · show BudgetsMet xEx2 (fun _ => some 8); exact xEx2_rest.2.2.2.2
    · show Required xEx2; exact xEx2_required
    · show CrashConsistent xEx2 (fun _ => true) true; exact crash_ofList _ _ rfl
    · exact (hne rfl).elim
    · show ReadsFromReal xEx2; exact readsFromReal_ofList _ _ rfl
  · show ¬ LockExclusive xEx2; exact xEx2_viol

/-- The exclusion run keeps every further leg under the neutral parameters. -/
theorem extra_xEx2 : ∀ j, j < 20 →
    (bExtraList xEx2 (BParams.neutral (some 0) (fun _ => some 8) (fun _ => true))).getD j True := by
  exact extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl)
    (typed_of rfl) (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl)
    (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _) (faithfulB_of rfl) (joinEnded_of rfl) xEx2_lockFifo
    (preemptSilent_of_noPreempt xEx2_wf rfl)

end Gabbro.Core.Axiomatic
