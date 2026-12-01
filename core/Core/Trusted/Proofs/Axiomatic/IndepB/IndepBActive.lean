module

public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 12 of machine B (`NonVacuous.GuaranteeList`): active
  contexts. The witness suspends and then performs a constant-time comparison, which
  is an effect of an inactive context while its own guarantee (the declared duration)
  holds.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for active-context independence: a suspension, then an effect. -/
def evsA : List Ev := [.suspend 0, .ctEq 0 5 7 1]

/-- The run for active-context independence. -/
def xActive : Execution := Execution.ofList evsA (fun _ => 0) (fun _ => [])

/-- Every event of the active run is one of its two list entries. -/
theorem xActive_cases : ∀ i (e : Ev), xActive.event i = some e →
    (i = 0 ∧ e = .suspend 0) ∨ (i = 1 ∧ e = .ctEq 0 5 7 1) := by
  intro i e h
  have h' : ([.suspend 0, .ctEq 0 5 7 1] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the active list is one of the two entries. -/
theorem xActive_mem_cases : ∀ {e : Ev}, e ∈ evsA →
    e = .suspend 0 ∨ e = .ctEq 0 5 7 1 := by
  intro e he
  simp only [evsA, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the active run lies in its list. -/
theorem xActive_mem_of {l : Nat} {e : Ev} (h : xActive.event l = some e) : e ∈ evsA :=
  List.mem_of_getElem? h

/-- The active run has no synchronisation. -/
theorem xActive_noSw : ∀ i j, ¬ Sw xActive i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ | ⟨c, c', m, q, hi, hj⟩
  · have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Happens-before of the active run goes forward. -/
theorem xActive_hb : ∀ a b, Hb xActive a b → a < b := ofList_hb_lt xActive_noSw

/-- The active run is well formed. -/
theorem xActive_wf : xActive.WellFormed := ofList_wellFormed _ _ _ xActive_noSw

/-- Program order of the active run links its two events. -/
theorem xActive_po01 : xActive.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl⟩

/-- The active run gives away no handle. -/
theorem xActive_noGives : ∀ c h s, ¬ xActive.Gives c h s := by
  intro c h s hg
  simp only [Execution.Gives] at hg
  rcases hg with ⟨size, owner, label, kind, purpose, dur, heq, _⟩ | ⟨d, a, heq⟩ | ⟨h0, heq, _, _, _⟩ <;>
    rcases xActive_mem_cases (xActive_mem_of heq) with h | h <;> cases h

/-- No context holds a handle in the active run. -/
theorem xActive_noHolds : ∀ c h i, ¬ xActive.Holds c h i := by
  intro c h i hh
  obtain ⟨s, _, hg, _⟩ := hh
  exact xActive_noGives _ _ _ hg

/-- The active run ends no cell. -/
theorem xActive_noEnds : ∀ f base gen, ¬ xActive.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
    rcases xActive_mem_cases (xActive_mem_of heq) with h | h <;> cases h

/-- The active run is temporally safe. -/
theorem xActive_temporal : Temporal xActive := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xActive_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hu : False).elim
  · intro f g base gen hf hg
    exact (xActive_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, heq⟩ := hca
    have hc := xActive_cases a _ heq
    rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2

/-- The active run is spatially safe, disjoint and race free. -/
theorem xActive_spatialDisjoint : Spatial xActive ∧ Disjoint xActive ∧ RaceFree xActive := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hi
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, heq⟩ := ha
    have hc := xActive_cases a _ heq
    rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The active run has no pending effects, leaks, grants or shrunk rights. -/
theorem xActive_noEffectLeak : Current xActive ∧ NoLeak xActive ∧ Confined xActive ∧ RightsShrink xActive := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xActive_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c m ch r a hi
      have hc := xActive_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a hi
      have hc := xActive_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi hh
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a hi
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h r hi
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The active run keeps lock discipline, provenance, phases, crash consistency and time. -/
theorem xActive_control : LockDiscipline xActive ∧ AskProvenance xActive ∧ DevicePhase xActive ∧
    CrashConsistent xActive ∧ ConstTime xActive 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      have hc := xActive_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      have hc := xActive_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m hi
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c dev phase hi
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi w l hw hb
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur hi
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · rw [Ev.ctEq.injEq] at heq
      exact heq.2.2.2

/-- The active run passes barriers, declares nothing, sends nothing and keeps hygiene. -/
theorem xActive_rest : BarrierComplete xActive ∧ JumpDeclared xActive ∧ NoDownFlow xActive ∧
    CryptoHygiene xActive ∧ Erasure xActive ∧ TakeBackOrder xActive := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i c g _ hi => ?_, fun i c g _ hi => ?_⟩
    all_goals
      have hc := xActive_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c s hi
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      have hcases := xActive_cases i _ hi
      rcases hcases with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key nonce purpose algo d hi
      have hc := xActive_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xActive_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d' hi d hdom n base size gen label kind purpose hcr hlabel hlt
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi n size owner label kind purpose hcr hlabel
    have hc := xActive_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The active run meets its budgets. -/
theorem xActive_budgets : BudgetsMet xActive (fun _ => some 8) :=
  ofList_budgetsMet _ 1 8
    (by intro e he
        rcases xActive_mem_cases he with rfl | rfl
        · exact Nat.zero_le 1
        · exact le_rfl)
    (by show (2:ℕ) ≤ 8; omega)

/-- The active run violates active-context safety: the comparison after the suspension is an
    effect of an inactive context. -/
theorem xActive_viol : ¬ ActiveOnly xActive := by
  intro h
  have hin : xActive.Inactive 0 1 :=
    ⟨0, xActive_po01, Or.inl rfl, fun t ht1 ht2 _ _ => by
      have g1 := xActive_hb _ _ (Hb.po ht1)
      have g2 := xActive_hb _ _ (Hb.po ht2)
      have h01 : t = 0 := Nat.lt_one_iff.mp g2
      subst h01
      exact absurd g1 (lt_irrefl 0)⟩
  have hd := h 1 (.ctEq 0 5 7 1) rfl hin
  rcases hd with ⟨c, he⟩ | ⟨c, k, he⟩ | ⟨c, k, he⟩ | he <;> cases he

/-- Active-context safety is independent: the active run satisfies every other guarantee. -/
theorem activeOnly_independent : ∃ x d budget,
    (∀ j, j < guaranteeCount → j ≠ 12 → (GuaranteeList x d budget)[j]!) ∧
    ¬ (GuaranteeList x d budget)[12]! := by
  refine ⟨xActive, 1, fun _ => some 8, ?_, ?_⟩
  · intro j hj hne
    have hj' : j < 22 := hj
    interval_cases j
    · show xActive.WellFormed; exact xActive_wf
    · show Spatial xActive; exact xActive_spatialDisjoint.1
    · show Temporal xActive; exact xActive_temporal
    · show Disjoint xActive; exact xActive_spatialDisjoint.2.1
    · show RaceFree xActive; exact xActive_spatialDisjoint.2.2
    · show Current xActive; exact xActive_noEffectLeak.1
    · show NoLeak xActive; exact xActive_noEffectLeak.2.1
    · show Confined xActive; exact xActive_noEffectLeak.2.2.1
    · show RightsShrink xActive; exact xActive_noEffectLeak.2.2.2
    · show LockDiscipline xActive; exact xActive_control.1
    · show AskProvenance xActive; exact xActive_control.2.1
    · show DevicePhase xActive; exact xActive_control.2.2.1
    · exact (hne rfl).elim
    · show CrashConsistent xActive; exact xActive_control.2.2.2.1
    · show ConstTime xActive 1; exact xActive_control.2.2.2.2
    · show BarrierComplete xActive; exact xActive_rest.1
    · show JumpDeclared xActive; exact xActive_rest.2.1
    · show NoDownFlow xActive; exact xActive_rest.2.2.1
    · show CryptoHygiene xActive; exact xActive_rest.2.2.2.1
    · show Erasure xActive; exact xActive_rest.2.2.2.2.1
    · show TakeBackOrder xActive; exact xActive_rest.2.2.2.2.2
    · show BudgetsMet xActive (fun _ => some 8); exact xActive_budgets
  · show ¬ ActiveOnly xActive; exact xActive_viol

end Gabbro.Core.Axiomatic
