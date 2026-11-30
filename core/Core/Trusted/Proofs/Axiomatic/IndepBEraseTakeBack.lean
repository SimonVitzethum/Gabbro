module

public import Core.Trusted.Proofs.Axiomatic.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of the guarantees 19 and 20 of machine B (`NonVacuous.GuaranteeList`):
  erasure on domain switch and take-back order. Both witnesses allocate a secret cell and
  then switch or take back without erasing it; with no access present, every memory
  guarantee holds, and the take-back keeps temporal safety through its held handle.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for erasure independence: a secret allocation, then a domain switch. -/
def evsE : List Ev := [.alloc 0 0 1 0 0 1 .data 0 0, .switchDomain 0 5]

/-- The run for erasure independence. -/
def xErase : Execution := Execution.ofList evsE (fun _ => 0) (fun _ => [])

/-- Every event of the erasure run is one of its two list entries. -/
theorem xErase_cases : ∀ i (e : Ev), xErase.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 1 .data 0 0) ∨ (i = 1 ∧ e = .switchDomain 0 5) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 1 .data 0 0, .switchDomain 0 5] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the erasure list is one of the two entries. -/
theorem xErase_mem_cases : ∀ {e : Ev}, e ∈ evsE →
    e = .alloc 0 0 1 0 0 1 .data 0 0 ∨ e = .switchDomain 0 5 := by
  intro e he
  simp only [evsE, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the erasure run lies in its list. -/
theorem xErase_mem_of {l : Nat} {e : Ev} (h : xErase.event l = some e) : e ∈ evsE :=
  List.mem_of_getElem? h

/-- The erasure run has no synchronisation. -/
theorem xErase_noSw : ∀ i j, ¬ Sw xErase i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ | ⟨c, c', m, q, hi, hj⟩
  · have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Happens-before of the erasure run goes forward. -/
theorem xErase_hb : ∀ a b, Hb xErase a b → a < b := ofList_hb_lt xErase_noSw

/-- The erasure run is well formed. -/
theorem xErase_wf : xErase.WellFormed := ofList_wellFormed _ _ _ xErase_noSw

/-- Program order of the erasure run links allocation to the switch. -/
theorem xErase_po01 : xErase.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl⟩

/-- The erasure run gives away no handle and ends no cell. -/
theorem xErase_noGivesEnds : (∀ c h s, ¬ xErase.Gives c h s) ∧
    (∀ f base gen, ¬ xErase.Ends f base gen) := by
  constructor
  · intro c h s hg
    simp only [Execution.Gives] at hg
    rcases hg with ⟨size, owner, label, kind, purpose, dur, heq, _⟩ | ⟨d, a, heq⟩ | ⟨h0, heq, _, _, _⟩ <;>
      rcases xErase_mem_cases (xErase_mem_of heq) with h | h <;> cases h
  · intro f base gen hE
    simp only [Execution.Ends] at hE
    rcases hE with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
      rcases xErase_mem_cases (xErase_mem_of heq) with h | h <;> cases h

/-- The erasure run is temporally safe. -/
theorem xErase_temporal : Temporal xErase := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xErase_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hu : False).elim
  · intro f g base gen hf hg
    exact (xErase_noGivesEnds.2 f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, heq⟩ := hca
    obtain ⟨c', dur', heq'⟩ := hcb
    have ha0 : a = 0 := by
      have hc := xErase_cases a _ heq
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    have hb0 : b = 0 := by
      have hc := xErase_cases b _ heq'
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    exact ha0.trans hb0.symm

/-- The erasure run satisfies every memory, effect, lock and control guarantee. -/
theorem xErase_memory : Spatial xErase ∧ Disjoint xErase ∧ RaceFree xErase ∧
    Current xErase ∧ NoLeak xErase ∧ Confined xErase ∧ RightsShrink xErase ∧
    LockDiscipline xErase ∧ AskProvenance xErase ∧ DevicePhase xErase ∧ ActiveOnly xErase ∧
    CrashConsistent xErase ∧ ConstTime xErase 0 ∧ BarrierComplete xErase ∧ JumpDeclared xErase ∧
    NoDownFlow xErase ∧ CryptoHygiene xErase ∧ TakeBackOrder xErase ∧
    BudgetsMet xErase (fun _ => some 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h e a d hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, heq⟩ := ha
    obtain ⟨c', dur', heq'⟩ := hb
    have ha0 : a = 0 := by
      have hc := xErase_cases a _ heq
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    have hb0 : b = 0 := by
      have hc := xErase_cases b _ heq'
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    exact absurd (ha0.trans hb0.symm) hne
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
    · intro i c m ch r a hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi hh
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h r hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · constructor
    · intro i c l rank hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c dev phase hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i e hi hin
    obtain ⟨s, hs, hstat, _⟩ := hin
    rcases hstat with h | ⟨k, h⟩ <;>
      (have hc := xErase_cases s _ h;
       rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · intro i hi w l hw hb
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c g hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c s hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      obtain ⟨c, dur, heq⟩ := hc
      have hcases := xErase_cases n _ heq
      rcases hcases with ⟨_, heq2⟩ | ⟨_, heq2⟩
      · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
    · intro i c key nonce purpose algo d hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi n size owner label kind purpose hcr hlabel
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xErase_mem_cases he with rfl | rfl <;> exact le_rfl)
      (by omega)

/-- The erasure run violates erasure: the secret cell is not zero at the switch. -/
theorem xErase_viol : ¬ Erasure xErase := by
  intro h
  have hsw := h 1 0 5 rfl
  have hno : ∀ s d', xErase.po s 1 → xErase.event s ≠ some (.switchDomain 0 d') := by
    intro s d' hs heq
    have hlt := xErase_hb _ _ (Hb.po hs)
    have hc := xErase_cases s _ heq
    rcases hc with ⟨_, heq2⟩ | ⟨hs1, _⟩
    · cases heq2
    · exact absurd hs1 (by omega)
  have hdom : xErase.DomainAt 0 1 0 := Or.inr ⟨hno, rfl⟩
  have hz := hsw 0 hdom 0 0 1 0 1 .data 0 ⟨0, 0, rfl⟩ (by omega) (Hb.po xErase_po01)
  obtain ⟨e, c, hh, heq, _, _, _, _⟩ := hz
  have hc := xErase_cases e _ heq
  rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2

/-- Erasure is independent: the erasure run satisfies every other guarantee. -/
theorem erasure_independent : ∃ x d budget,
    (∀ j, j < guaranteeCount → j ≠ 19 → (GuaranteeList x d budget)[j]!) ∧
    ¬ (GuaranteeList x d budget)[19]! := by
  refine ⟨xErase, 0, fun _ => some 0, ?_, ?_⟩
  · intro j hj hne
    have hj' : j < 22 := hj
    interval_cases j
    · show xErase.WellFormed; exact xErase_wf
    · show Spatial xErase; exact xErase_memory.1
    · show Temporal xErase; exact xErase_temporal
    · show Disjoint xErase; exact xErase_memory.2.1
    · show RaceFree xErase; exact xErase_memory.2.2.1
    · show Current xErase; exact xErase_memory.2.2.2.1
    · show NoLeak xErase; exact xErase_memory.2.2.2.2.1
    · show Confined xErase; exact xErase_memory.2.2.2.2.2.1
    · show RightsShrink xErase; exact xErase_memory.2.2.2.2.2.2.1
    · show LockDiscipline xErase; exact xErase_memory.2.2.2.2.2.2.2.1
    · show AskProvenance xErase; exact xErase_memory.2.2.2.2.2.2.2.2.1
    · show DevicePhase xErase; exact xErase_memory.2.2.2.2.2.2.2.2.2.1
    · show ActiveOnly xErase; exact xErase_memory.2.2.2.2.2.2.2.2.2.2.1
    · show CrashConsistent xErase; exact xErase_memory.2.2.2.2.2.2.2.2.2.2.2.1
    · show ConstTime xErase 0; exact xErase_memory.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show BarrierComplete xErase; exact xErase_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show JumpDeclared xErase; exact xErase_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show NoDownFlow xErase; exact xErase_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show CryptoHygiene xErase; exact xErase_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact (hne rfl).elim
    · show TakeBackOrder xErase; exact xErase_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show BudgetsMet xErase (fun _ => some 0); exact xErase_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · show ¬ Erasure xErase; exact xErase_viol

/-- The handle used by the take-back run. -/
def hTb : Handle := ⟨0, 0, true, 0⟩

/-- The event list for take-back independence: a secret allocation, then its take-back. -/
def evsTb : List Ev := [.alloc 0 0 1 0 0 1 .data 0 0, .takeBack 0 hTb]

/-- The run for take-back independence. -/
def xTake : Execution := Execution.ofList evsTb (fun _ => 0) (fun _ => [])

/-- Every event of the take-back run is one of its two list entries. -/
theorem xTake_cases : ∀ i (e : Ev), xTake.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 1 .data 0 0) ∨ (i = 1 ∧ e = .takeBack 0 hTb) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 1 .data 0 0, .takeBack 0 hTb] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the take-back list is one of the two entries. -/
theorem xTake_mem_cases : ∀ {e : Ev}, e ∈ evsTb →
    e = .alloc 0 0 1 0 0 1 .data 0 0 ∨ e = .takeBack 0 hTb := by
  intro e he
  simp only [evsTb, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the take-back run lies in its list. -/
theorem xTake_mem_of {l : Nat} {e : Ev} (h : xTake.event l = some e) : e ∈ evsTb :=
  List.mem_of_getElem? h

/-- The take-back run has no synchronisation. -/
theorem xTake_noSw : ∀ i j, ¬ Sw xTake i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ | ⟨c, c', m, q, hi, hj⟩
  · have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Happens-before of the take-back run goes forward. -/
theorem xTake_hb : ∀ a b, Hb xTake a b → a < b := ofList_hb_lt xTake_noSw

/-- The take-back run is well formed. -/
theorem xTake_wf : xTake.WellFormed := ofList_wellFormed _ _ _ xTake_noSw

/-- Program order of the take-back run links allocation to the take-back. -/
theorem xTake_po01 : xTake.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl⟩

/-- The take-back run is spatially safe. -/
theorem xTake_spatial : Spatial xTake := by
  intro i h e a d hi
  have hc := xTake_cases i _ hi
  rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The take-back run is temporally safe: the taken-back handle is held and live. -/
theorem xTake_temporal : Temporal xTake := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xTake_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, he⟩
    · exact (hu : False).elim
    · cases he
      have hu' : c = 0 ∧ h = hTb := hu
      obtain ⟨hctx, hHh⟩ := hu'
      subst hHh
      subst hctx
      refine ⟨?_, ?_⟩
      · exact ⟨0, Hb.po xTake_po01, Or.inl ⟨1, 0, 1, .data, 0, 0, rfl, rfl⟩, fun l hl1 hl2 => by
          have g1 := xTake_hb _ _ hl1
          have g2 := xTake_hb _ _ hl2
          have hcon : False := by omega
          exact hcon.elim⟩
      · exact ⟨0, 1, 0, 1, .data, 0, ⟨0, 0, rfl⟩, Hb.po xTake_po01, fun f hf => by
          simp only [Execution.Ends] at hf
          rcases hf with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩
          · have hc := xTake_cases f _ heq
            rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
          · have hc := xTake_cases f _ heq
            rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
          · have hc := xTake_cases f _ heq
            rcases hc with ⟨_, heq2⟩ | ⟨hf1, _⟩
            · cases heq2
            · exact Or.inl hf1⟩
  · intro f g base gen hf hg
    have hf1 : f = 1 := by
      simp only [Execution.Ends] at hf
      rcases hf with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩
      · have hc := xTake_cases f _ heq
        rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
      · have hc := xTake_cases f _ heq
        rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
      · have hc := xTake_cases f _ heq
        rcases hc with ⟨_, heq2⟩ | ⟨hf1, _⟩
        · cases heq2
        · exact hf1
    have hg1 : g = 1 := by
      simp only [Execution.Ends] at hg
      rcases hg with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩
      · have hc := xTake_cases g _ heq
        rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
      · have hc := xTake_cases g _ heq
        rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
      · have hc := xTake_cases g _ heq
        rcases hc with ⟨_, heq2⟩ | ⟨hg1, _⟩
        · cases heq2
        · exact hg1
    exact hf1.trans hg1.symm
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, heq⟩ := hca
    obtain ⟨c', dur', heq'⟩ := hcb
    have ha0 : a = 0 := by
      have hc := xTake_cases a _ heq
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    have hb0 : b = 0 := by
      have hc := xTake_cases b _ heq'
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    exact ha0.trans hb0.symm

/-- The take-back run satisfies every other memory, effect and lock guarantee. -/
theorem xTake_memory : Disjoint xTake ∧ RaceFree xTake ∧
    Current xTake ∧ NoLeak xTake ∧ Confined xTake ∧ RightsShrink xTake ∧
    LockDiscipline xTake ∧ AskProvenance xTake ∧ DevicePhase xTake ∧ ActiveOnly xTake ∧
    CrashConsistent xTake ∧ ConstTime xTake 0 ∧ BarrierComplete xTake ∧ JumpDeclared xTake ∧
    NoDownFlow xTake ∧ CryptoHygiene xTake ∧ Erasure xTake ∧
    BudgetsMet xTake (fun _ => some 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, heq⟩ := ha
    obtain ⟨c', dur', heq'⟩ := hb
    have ha0 : a = 0 := by
      have hc := xTake_cases a _ heq
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    have hb0 : b = 0 := by
      have hc := xTake_cases b _ heq'
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    exact absurd (ha0.trans hb0.symm) hne
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xTake_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
    · intro i c m ch r a hi
      have hc := xTake_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a hi
      have hc := xTake_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi hh
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a hi
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h r hi
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · constructor
    · intro i c l rank hi
      have hc := xTake_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      have hc := xTake_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m hi
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c dev phase hi
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i e hi hin
    obtain ⟨s, hs, hstat, _⟩ := hin
    rcases hstat with h | ⟨k, h⟩ <;>
      (have hc := xTake_cases s _ h;
       rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · intro i hi w l hw hb
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur hi
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c g hi
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c s hi
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      obtain ⟨c, dur, heq⟩ := hc
      have hcases := xTake_cases n _ heq
      rcases hcases with ⟨_, heq2⟩ | ⟨_, heq2⟩
      · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
    · intro i c key nonce purpose algo d hi
      have hc := xTake_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xTake_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d' hi d hdom n base size gen label kind purpose hcr hlabel hlt
    have hc := xTake_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xTake_mem_cases he with rfl | rfl <;> exact le_rfl)
      (by omega)

/-- The take-back run violates take-back order: the secret cell is not zero at take-back. -/
theorem xTake_viol : ¬ TakeBackOrder xTake := by
  intro h
  have hz := h 1 0 hTb rfl 0 1 0 1 .data 0 ⟨0, 0, rfl⟩ (by omega)
  obtain ⟨e, c, hh, heq, _, _, _, _⟩ := hz
  have hc := xTake_cases e _ heq
  rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2

/-- Take-back order is independent: the take-back run satisfies every other guarantee. -/
theorem takeBackOrder_independent : ∃ x d budget,
    (∀ j, j < guaranteeCount → j ≠ 20 → (GuaranteeList x d budget)[j]!) ∧
    ¬ (GuaranteeList x d budget)[20]! := by
  refine ⟨xTake, 0, fun _ => some 0, ?_, ?_⟩
  · intro j hj hne
    have hj' : j < 22 := hj
    interval_cases j
    · show xTake.WellFormed; exact xTake_wf
    · show Spatial xTake; exact xTake_spatial
    · show Temporal xTake; exact xTake_temporal
    · show Disjoint xTake; exact xTake_memory.1
    · show RaceFree xTake; exact xTake_memory.2.1
    · show Current xTake; exact xTake_memory.2.2.1
    · show NoLeak xTake; exact xTake_memory.2.2.2.1
    · show Confined xTake; exact xTake_memory.2.2.2.2.1
    · show RightsShrink xTake; exact xTake_memory.2.2.2.2.2.1
    · show LockDiscipline xTake; exact xTake_memory.2.2.2.2.2.2.1
    · show AskProvenance xTake; exact xTake_memory.2.2.2.2.2.2.2.1
    · show DevicePhase xTake; exact xTake_memory.2.2.2.2.2.2.2.2.1
    · show ActiveOnly xTake; exact xTake_memory.2.2.2.2.2.2.2.2.2.1
    · show CrashConsistent xTake; exact xTake_memory.2.2.2.2.2.2.2.2.2.2.1
    · show ConstTime xTake 0; exact xTake_memory.2.2.2.2.2.2.2.2.2.2.2.1
    · show BarrierComplete xTake; exact xTake_memory.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show JumpDeclared xTake; exact xTake_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show NoDownFlow xTake; exact xTake_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show CryptoHygiene xTake; exact xTake_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show Erasure xTake; exact xTake_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact (hne rfl).elim
    · show BudgetsMet xTake (fun _ => some 0); exact xTake_memory.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · show ¬ TakeBackOrder xTake; exact xTake_viol

end Gabbro.Core.Axiomatic
