module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.Required
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 17 of machine B (`NonVacuous.GuaranteeList`): mutual exclusion. The
  witness lets two contexts acquire one lock without a release; each acquisition keeps the lock discipline
  of its own context, and with no memory event present every other guarantee holds vacuously.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for mutual-exclusion independence: two acquisitions of one lock. -/
def evsX : List Ev := [.lockAcquire 0 7 1, .lockAcquire 1 7 1]

/-- The run for mutual-exclusion independence. -/
def xEx : Execution := Execution.ofList evsX (fun _ => 0)

/-- The only event of the exclusion run is its acquisitions. -/
theorem xEx_cases : ∀ i (e : Ev), xEx.event i = some e →
    (i = 0 ∧ e = .lockAcquire 0 7 1) ∨ (i = 1 ∧ e = .lockAcquire 1 7 1) := by
  intro i e h
  have h' : ([.lockAcquire 0 7 1, .lockAcquire 1 7 1] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the exclusion list is one of its acquisitions. -/
theorem xEx_mem_cases : ∀ {e : Ev}, e ∈ evsX → e = .lockAcquire 0 7 1 ∨ e = .lockAcquire 1 7 1 := by
  intro e he
  simp only [evsX, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the exclusion run lies in its list. -/
theorem xEx_mem_of {l : Nat} {e : Ev} (h : xEx.event l = some e) : e ∈ evsX :=
  List.mem_of_getElem? h

/-- The exclusion run has no synchronisation. -/
theorem xEx_noSw : ∀ i j, ¬ Sw xEx i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _, _, _⟩
  · have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      have hc := xEx_cases _ _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The exclusion run is well formed. -/
theorem xEx_wf : xEx.WellFormed := ofList_wellFormed _ _ xEx_noSw

/-- The exclusion run gives away no handle. -/
theorem xEx_noGives : ∀ c h s, ¬ xEx.Gives c h s := by
  intro c h s hg
  simp only [Execution.Gives] at hg
  rcases hg with ⟨size, owner, label, kind, purpose, dur, _, _, heq, _⟩ | ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨h0, heq, _, _, _⟩ | ⟨_, _, heq, _⟩ <;>
    rcases xEx_mem_cases (xEx_mem_of heq) with h | h <;> cases h

/-- No context holds a handle in the exclusion run. -/
theorem xEx_noHolds : ∀ c h i, ¬ xEx.Holds c h i := by
  intro c h i hh
  obtain ⟨s, _, hg, _⟩ := hh
  exact xEx_noGives _ _ _ hg

/-- The exclusion run ends no cell. -/
theorem xEx_noEnds : ∀ f base gen, ¬ xEx.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
    rcases xEx_mem_cases (xEx_mem_of heq) with h | h <;> cases h

/-- The exclusion run is temporally safe. -/
theorem xEx_temporal : Temporal xEx := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xEx_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hu : False).elim
  · intro i c key dest hev
    rcases xEx_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xEx_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact (xEx_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, _, _, heq⟩ := hca
    have hc := xEx_cases a _ heq
    rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2

/-- Program order relates no two events of the exclusion run: they belong to different contexts. -/
theorem xEx_noPo : ∀ s i, ¬ xEx.po s i := by
  intro s i hpo
  obtain ⟨hlt, a, b, ha, hb, hab⟩ := hpo
  rcases xEx_cases s a ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases xEx_cases i b hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | omega | exact absurd hab (by decide)

/-- The exclusion run satisfies every guarantee that needs a memory event. -/
theorem xEx_memory : Spatial xEx ∧ Disjoint xEx ∧ RaceFree xEx ∧
    Current xEx ∧ NoLeak xEx ∧ Confined xEx := by
  have hsize : ∀ a b s g o l k p, xEx.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    obtain ⟨c, dur, _, _, heq⟩ := ha
    have hc := xEx_cases a _ heq
    rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, spatialCompare_ofList _ _ rfl⟩
    intro i h e a d hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, _, _, heq⟩ := ha
    have hc := xEx_cases a _ heq
    rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xEx_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c m ch r a hi
      have hc := xEx_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      have hc := xEx_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h hi hh
      have hc := xEx_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xEx_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xEx_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h hi hh
      have hc := xEx_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xEx_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xEx_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xEx_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xEx_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The exclusion run keeps cryptographic hygiene. -/
theorem xEx_crypto : CryptoHygiene xEx := by
  have hnw : ∀ i c key dest, xEx.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb hct
    constructor <;> intro n size owner label purpose hc
    · have hc := xEx_cases i _ hct
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · have hc := xEx_cases i _ hct
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The exclusion run satisfies every control, flow and secret guarantee but time. -/
theorem xEx_rest :
    LockDiscipline xEx ∧ AskProvenance xEx ∧ NoDownFlow xEx ∧ Erasure xEx (fun _ => false) ∧ BudgetsMet xEx (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i c l rank _ => ⟨fun ⟨s, _, hpo, _⟩ => xEx_noPo s i hpo,
      fun s _ _ hpo _ _ => (xEx_noPo s i hpo).elim⟩, ?_⟩
    · intro i c l hi
      have hc := xEx_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
      have hc := xEx_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 1 8
      (by intro e he
          rcases xEx_mem_cases he with rfl | rfl <;> exact Nat.zero_le _)
      (by show (2:ℕ) ≤ 8; omega)

/-- The exclusion run keeps constant time: it has no comparison. -/
theorem xEx_const : ConstTime xEx (some 0) := by
  intro i c a b dur fa fb n hi hn
  cases hn
  have hc := xEx_cases i _ hi
  rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The exclusion run violates mutual exclusion: neither acquisition is released. -/
theorem xEx_viol : ¬ LockExclusive xEx := by
  intro h
  rcases h 0 1 0 1 7 1 1 rfl rfl (by decide) with ⟨t, ht, _⟩ | ⟨t, ht, _⟩ | hcb | hcb
  · rcases xEx_cases t _ ht with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xEx_cases t _ ht with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact noCrashBetween_ofList rfl hcb
  · exact noCrashBetween_ofList rfl hcb

/-- Mutual exclusion is independent: the exclusion run satisfies every other guarantee. -/
theorem lockExclusive_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 17 → (GuaranteeList xEx (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xEx (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[17]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xEx.WellFormed; exact xEx_wf
    · show Spatial xEx; exact xEx_memory.1
    · show Temporal xEx; exact xEx_temporal
    · show Disjoint xEx; exact xEx_memory.2.1
    · show RaceFree xEx; exact xEx_memory.2.2.1
    · show Current xEx; exact xEx_memory.2.2.2.1
    · show NoLeak xEx; exact xEx_memory.2.2.2.2.1
    · show Confined xEx; exact xEx_memory.2.2.2.2.2
    · show LockDiscipline xEx; exact xEx_rest.1
    · show AskProvenance xEx; exact xEx_rest.2.1
    · show ConstTime xEx (some 0); exact xEx_const
    · show NoDownFlow xEx; exact xEx_rest.2.2.1
    · show CryptoHygiene xEx; exact xEx_crypto
    · show Erasure xEx (fun _ => false); exact xEx_rest.2.2.2.1
    · show BudgetsMet xEx (fun _ => some 8); exact xEx_rest.2.2.2.2
    · show Required xEx; exact required_ofList _ _ rfl
    · show CrashConsistent xEx (fun _ => true); exact crash_ofList _ _ rfl
    · exact (hne rfl).elim
    · show ReadsFromReal xEx; exact readsFromReal_ofList _ _ rfl
  · show ¬ LockExclusive xEx; exact xEx_viol
  refine ⟨?_, ?_, ?_, ?_, (CryptoHygiene.wrapClauses_of_noWrap hnw).1, (CryptoHygiene.wrapClauses_of_noWrap hnw).2.1, ⟨(CryptoHygiene.wrapClauses_of_noWrap hnw).2.2, ?_⟩⟩
  · intro i h e a d hi n size owner label purpose hc
    obtain ⟨c, dur, _, _, heq⟩ := hc
    have hcases := xEx_cases n _ heq
    rcases hcases with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  · intro i c key nonce purpose algo d nf hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb hct
    constructor <;> intro n size owner label purpose hc
    · have hc := xEx_cases i _ hct
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · have hc := xEx_cases i _ hct
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The exclusion run satisfies every control, flow and secret guarantee but time. -/
theorem xEx_rest :
    LockDiscipline xEx ∧ AskProvenance xEx ∧ NoDownFlow xEx ∧ Erasure xEx (fun _ => false) ∧ BudgetsMet xEx (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i c l rank _ => ⟨fun ⟨s, _, hpo, _⟩ => xEx_noPo s i hpo,
      fun s _ _ hpo _ _ => (xEx_noPo s i hpo).elim⟩, ?_⟩
    · intro i c l hi
      have hc := xEx_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xEx_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
      have hc := xEx_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 1 8
      (by intro e he
          rcases xEx_mem_cases he with rfl | rfl <;> exact Nat.zero_le _)
      (by show (2:ℕ) ≤ 8; omega)

/-- The exclusion run keeps constant time: it has no comparison. -/
theorem xEx_const : ConstTime xEx (some 0) := by
  intro i c a b dur fa fb n hi hn
  cases hn
  have hc := xEx_cases i _ hi
  rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The exclusion run violates mutual exclusion: neither acquisition is released. -/
theorem xEx_viol : ¬ LockExclusive xEx := by
  intro h
  rcases h 0 1 0 1 7 1 1 rfl rfl (by decide) with ⟨t, ht, _⟩ | ⟨t, ht, _⟩ | hcb | hcb
  · rcases xEx_cases t _ ht with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xEx_cases t _ ht with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact noCrashBetween_ofList rfl hcb
  · exact noCrashBetween_ofList rfl hcb

/-- Mutual exclusion is independent: the exclusion run satisfies every other guarantee. -/
theorem lockExclusive_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 17 → (GuaranteeList xEx (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xEx (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[17]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xEx.WellFormed; exact xEx_wf
    · show Spatial xEx; exact xEx_memory.1
    · show Temporal xEx; exact xEx_temporal
    · show Disjoint xEx; exact xEx_memory.2.1
    · show RaceFree xEx; exact xEx_memory.2.2.1
    · show Current xEx; exact xEx_memory.2.2.2.1
    · show NoLeak xEx; exact xEx_memory.2.2.2.2.1
    · show Confined xEx; exact xEx_memory.2.2.2.2.2
    · show LockDiscipline xEx; exact xEx_rest.1
    · show AskProvenance xEx; exact xEx_rest.2.1
    · show ConstTime xEx (some 0); exact xEx_const
    · show NoDownFlow xEx; exact xEx_rest.2.2.1
    · show CryptoHygiene xEx; exact xEx_crypto
    · show Erasure xEx (fun _ => false); exact xEx_rest.2.2.2.1
    · show BudgetsMet xEx (fun _ => some 8); exact xEx_rest.2.2.2.2
    · show Required xEx; exact required_ofList _ _ rfl
    · show CrashConsistent xEx (fun _ => true); exact crash_ofList _ _ rfl
    · exact (hne rfl).elim
    · show ReadsFromReal xEx; exact readsFromReal_ofList _ _ rfl
  · show ¬ LockExclusive xEx; exact xEx_viol

theorem lockExclusive_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 17 → (GuaranteeList x d budget recover outside)[j]!) ∧
    ¬ (GuaranteeList x d budget recover outside)[17]! :=
  ⟨xEx, some 0, fun _ => some 8, fun _ => true, fun _ => false, lockExclusive_independent_core⟩

end Gabbro.Core.Axiomatic
