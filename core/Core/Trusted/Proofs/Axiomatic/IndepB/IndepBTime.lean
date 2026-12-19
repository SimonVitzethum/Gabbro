module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 14 of machine B (`NonVacuous.GuaranteeList`): constant
  time. The witness allocates a cell and compares it with itself at the wrong duration; the
  comparison uses a held handle of a live cell, and every other guarantee holds.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle of the compared cell. -/
def hT : Handle := ⟨5, 0, true⟩

/-- The event list for constant-time independence: a cell and one mistimed comparison of it. -/
def evsT : List Ev := [.alloc 0 5 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .ctEq 0 hT hT 1 none none]

/-- The run for constant-time independence. -/
def xTime : Execution := Execution.ofList evsT (fun _ => 0)

/-- The events of the time run are its allocation and its comparison. -/
theorem xTime_cases : ∀ i (e : Ev), xTime.event i = some e →
    (i = 0 ∧ e = .alloc 0 5 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨ (i = 1 ∧ e = .ctEq 0 hT hT 1 none none) := by
  intro i e h
  have h' : evsT[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr ⟨rfl, (Option.some.inj h').symm⟩

/-- Membership in the time list is the allocation or the comparison. -/
theorem xTime_mem_cases : ∀ {e : Ev}, e ∈ evsT →
    e = .alloc 0 5 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0 ∨ e = .ctEq 0 hT hT 1 none none := by
  intro e he
  simp only [evsT, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the time run lies in its list. -/
theorem xTime_mem_of {l : Nat} {e : Ev} (h : xTime.event l = some e) : e ∈ evsT :=
  List.mem_of_getElem? h

/-- The time run has no synchronisation. -/
theorem xTime_noSw : ∀ i j, ¬ Sw xTime i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _, _, _⟩
  · rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      rcases xTime_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xTime_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xTime_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xTime_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xTime_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xTime_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xTime_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The time run is well formed. -/
theorem xTime_wf : xTime.WellFormed := ofList_wellFormed _ _ xTime_noSw

/-- Happens-before of the time run goes forward in the index. -/
theorem xTime_fwd : ∀ i j, Hb xTime i j → i < j :=
  fun _ _ h => hb_forward_of (fun a b (hh : xTime.po a b) => hh.1) (fun i j hs => (xTime_noSw i j hs).elim) h

theorem xTime_hb01 : Hb xTime 0 1 := Hb.po (ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl)

/-- The time run ends no cell. -/
theorem xTime_noEnds : ∀ f base gen, ¬ xTime.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
    rcases xTime_mem_cases (xTime_mem_of heq) with h | h <;> cases h

/-- The comparison uses a held handle of a live cell. -/
theorem xTime_holds : xTime.Holds 0 hT 1 := by
  have hg : Execution.Gives xTime 0 hT 0 := gives_alloc_of (rfl : xTime.event 0 = _) rfl
  refine ⟨0, xTime_hb01, hg, ?_⟩
  intro l h1l h2l
  have l1 := xTime_fwd _ _ h1l
  have l2 := xTime_fwd _ _ h2l
  omega

theorem xTime_live : xTime.LiveAt 1 hT.base hT.gen :=
  ⟨0, 1, 0, 0, CellKind.data, 0, created_of (rfl : xTime.event 0 = _), xTime_hb01, noCrashBetween_ofList rfl,
    fun f hf => (xTime_noEnds f _ _ hf).elim⟩

/-- The time run is temporally safe. -/
theorem xTime_temporal : Temporal xTime := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hi hu
    rcases xTime_cases i _ hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hu : False).elim
    · obtain ⟨rfl, hh⟩ := hu
      have hh' : h = hT := by rcases hh with hh | hh <;> exact hh
      subst hh'
      exact ⟨xTime_holds, xTime_live⟩
  · intro i c key dest hev
    rcases xTime_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xTime_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact (xTime_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, _, _, heq⟩ := hca
    obtain ⟨c', dur', _, _, heq'⟩ := hcb
    rcases xTime_cases a _ heq with ⟨rfl, _⟩ | ⟨_, heq2⟩
    · rcases xTime_cases b _ heq' with ⟨rfl, _⟩ | ⟨_, heq3⟩
      · rfl
      · cases heq3
    · cases heq2

/-- The time run satisfies every guarantee that needs a memory event. -/
theorem xTime_memory : Spatial xTime ∧ Disjoint xTime ∧ RaceFree xTime ∧
    Current xTime ∧ NoLeak xTime ∧ Confined xTime := by
  have hsize : ∀ a b s g o l k p, xTime.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    obtain ⟨c, dur, _, _, heq⟩ := ha
    rcases xTime_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩
    · cases heq2
      exact ⟨by omega, by omega⟩
    · cases heq2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun i c a b dur fa fb hi h hh => ?_⟩
    · intro i h e a d hi
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
        rcases hh with rfl | rfl <;> exact ⟨0, 1, 0, 0, .data, 0, ⟨0, 0, _, _, rfl⟩, by omega, by omega⟩
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, _, _, heq⟩ := ha
    obtain ⟨c', dur', _, _, heq'⟩ := hb
    rcases xTime_cases a _ heq with ⟨rfl, _⟩ | ⟨_, heq2⟩
    · rcases xTime_cases b _ heq' with ⟨rfl, _⟩ | ⟨_, heq3⟩
      · exact absurd rfl hne
      · cases heq3
    · cases heq2
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c m ch r a hi
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h hi hh
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h hi hh
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The time run keeps cryptographic hygiene. -/
theorem xTime_crypto : CryptoHygiene xTime := by
  have hnw : ∀ i c key dest, xTime.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb hct
    constructor <;> intro n size owner label purpose hc
    · rcases xTime_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
      · cases heq
        obtain ⟨c, dur, _, _, ha⟩ := hc
        rcases xTime_cases n _ ha with ⟨_, heq2⟩ | ⟨_, heq2⟩
        · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
        · cases heq2
    · rcases xTime_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
      · cases heq
        obtain ⟨c, dur, _, _, ha⟩ := hc
        rcases xTime_cases n _ ha with ⟨_, heq2⟩ | ⟨_, heq2⟩
        · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
        · cases heq2
  · intro i c key dest hi
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The time run satisfies every control, flow and secret guarantee but time. -/
theorem xTime_rest :
    LockDiscipline xTime ∧ AskProvenance xTime ∧ NoDownFlow xTime ∧ Erasure xTime (fun _ => false) ∧ BudgetsMet xTime (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 1 8
      (by intro e he
          rcases xTime_mem_cases he with rfl | rfl <;> first | exact Nat.zero_le _ | exact Nat.le_refl _)
      (by show 2 * 1 ≤ 8; omega)

/-- The time run violates constant time: its comparison does not take the declared duration. -/
theorem xTime_viol : ¬ ConstTime xTime (some 0) := by
  intro h
  have hdur := h 1 0 hT hT 1 none none 0 rfl rfl
  cases hdur

/-- Constant time is independent: the time run satisfies every other guarantee. -/
theorem constTime_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 10 → (GuaranteeList xTime (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xTime (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[10]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xTime.WellFormed; exact xTime_wf
    · show Spatial xTime; exact xTime_memory.1
    · show Temporal xTime; exact xTime_temporal
    · show Disjoint xTime; exact xTime_memory.2.1
    · show RaceFree xTime; exact xTime_memory.2.2.1
    · show Current xTime; exact xTime_memory.2.2.2.1
    · show NoLeak xTime; exact xTime_memory.2.2.2.2.1
    · show Confined xTime; exact xTime_memory.2.2.2.2.2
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
  refine ⟨?_, ?_, ?_, ?_, (CryptoHygiene.wrapClauses_of_noWrap hnw).1, (CryptoHygiene.wrapClauses_of_noWrap hnw).2.1, ⟨(CryptoHygiene.wrapClauses_of_noWrap hnw).2.2, ?_⟩⟩
  · intro i h e a d hi n size owner label purpose hc
    obtain ⟨c, dur, _, _, heq⟩ := hc
    rcases xTime_cases i _ hi with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  · intro i c key nonce purpose algo d nf hi
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb hct
    constructor <;> intro n size owner label purpose hc
    · rcases xTime_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
      · cases heq
        obtain ⟨c, dur, _, _, ha⟩ := hc
        rcases xTime_cases n _ ha with ⟨_, heq2⟩ | ⟨_, heq2⟩
        · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
        · cases heq2
    · rcases xTime_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
      · cases heq
        obtain ⟨c, dur, _, _, ha⟩ := hc
        rcases xTime_cases n _ ha with ⟨_, heq2⟩ | ⟨_, heq2⟩
        · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
        · cases heq2
  · intro i c key dest hi
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The time run satisfies every control, flow and secret guarantee but time. -/
theorem xTime_rest :
    LockDiscipline xTime ∧ AskProvenance xTime ∧ NoDownFlow xTime ∧ Erasure xTime (fun _ => false) ∧ BudgetsMet xTime (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
      rcases xTime_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 1 8
      (by intro e he
          rcases xTime_mem_cases he with rfl | rfl <;> first | exact Nat.zero_le _ | exact Nat.le_refl _)
      (by show 2 * 1 ≤ 8; omega)

/-- The time run violates constant time: its comparison does not take the declared duration. -/
theorem xTime_viol : ¬ ConstTime xTime (some 0) := by
  intro h
  have hdur := h 1 0 hT hT 1 none none 0 rfl rfl
  cases hdur

/-- Constant time is independent: the time run satisfies every other guarantee. -/
theorem constTime_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 10 → (GuaranteeList xTime (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xTime (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[10]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xTime.WellFormed; exact xTime_wf
    · show Spatial xTime; exact xTime_memory.1
    · show Temporal xTime; exact xTime_temporal
    · show Disjoint xTime; exact xTime_memory.2.1
    · show RaceFree xTime; exact xTime_memory.2.2.1
    · show Current xTime; exact xTime_memory.2.2.2.1
    · show NoLeak xTime; exact xTime_memory.2.2.2.2.1
    · show Confined xTime; exact xTime_memory.2.2.2.2.2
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
    (∀ j, j < guaranteeCount → j ≠ 10 → (GuaranteeList x d budget recover outside)[j]!) ∧
    ¬ (GuaranteeList x d budget recover outside)[10]! :=
  ⟨xTime, some 0, fun _ => some 8, fun _ => true, fun _ => false, constTime_independent_core⟩

end Gabbro.Core.Axiomatic
