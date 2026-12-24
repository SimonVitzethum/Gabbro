module

public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ref

theorem refLockDisciplineViolated : ∃ init steps, ¬ LockDiscipline init steps := by
  let step : Step := .lockAcquire 0 1 0
  let init : State := { State.empty (fun _ => 0) with locks := fun _ => some (0, 5) }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [lockDisciplineAt] at h
  rcases h with ⟨hrank, _⟩
  have hbad := hrank 1 5 rfl
  cases hbad

theorem refAskProvenanceViolated : ∃ init steps, ¬ AskProvenance init steps := by
  refine ⟨{ State.empty (fun _ => 0) with askedBy := [(0, 3)] }, [.ask 0 3], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  have h1 : (1 : Nat) ≤ 0 := h
  omega

theorem refConstTimeViolated : ∃ d init steps, ¬ ConstTime d init steps := by
  let step : Step := .ctEq 0 ⟨1, 0, false⟩ ⟨2, 0, false⟩ 9 none
  let init : State := State.empty (fun _ => 0)
  refine ⟨some 5, init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [ctEqDurAt] at h
  cases h 5 rfl

theorem refRequiredViolated : ∃ init steps, ¬ Required init steps := by
  refine ⟨State.empty (fun _ => 0), [.require 0 5], ?_⟩
  exact fun h => notAllSteps_of_notAt _ _ (fun h' => by cases h') h.1

theorem refCrashConsistentViolated : ∃ decl init steps, ¬ CrashConsistent decl init steps true := by
  refine ⟨{ trivialDecl with recover := fun _ => false }, State.empty (fun _ => 0), [.crash], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  have h1 := h (State.empty (fun _ => 0)).durable (fun _ => Or.inl rfl)
  cases h1

/-- One non-empty run satisfies every original and every new guarantee together. -/
theorem refSatisfyingRunAll :
    ∃ decl dom dur steps, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
      (∃ r ∈ steps, r.isAccess = true ∨ r.allocExtent.isSome = true) ∧ (∀ img, decl.recover img = decide (img 0 = 0)) ∧
      decl.memLimit = (fun _ => some 64) ∧ decl.holdLimit = (fun _ => some 1000) ∧ (∃ k : Nat, steps[k]? = some Step.crash) ∧
      (∃ i j : Nat, ∃ c l r, steps[i]? = some (Step.lockAcquire c l r) ∧ steps[j]? = some (Step.lockRelease c l) ∧ i < j) ∧
      MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
      ToctouFree (State.empty dom dur) steps ∧
      LeakFree (State.empty dom dur) steps ∧ NoDownFlow (fun ch => ch) (State.empty dom dur) steps ∧
      CryptoHygienic (State.empty dom dur) steps ∧ Erasure (fun _ => false) (State.empty dom dur) steps ∧
      Confinement (State.empty dom dur) steps ∧ LockDiscipline (State.empty dom dur) steps ∧
      AskProvenance (State.empty dom dur) steps ∧ ConstTime (some 7) (State.empty dom dur) steps ∧
      Required (State.empty dom dur) steps ∧
      CrashConsistent decl (State.empty dom dur) steps false ∧
      ClausesHold (State.empty dom dur) steps ∧ BoundsMet decl (State.empty dom dur) steps ∧
      Faithful (State.empty dom dur) steps := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .write, loc := 1, order := .na, value := 5, rf := none, width := 1, ty := 0 }
  let allocStep : Step := .alloc 0 1 1 0 .data 0 0 (fun off => if off < 1 then some (0, 1) else none) false 0
  let accessStep : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  let steps : Run := [allocStep, accessStep, .lockWait 0 1, .lockAcquire 0 1 0, .lockRelease 0 1, .crash]
  let dataCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  refine ⟨pinnedDecl, fun _ => 0, none, steps, ?_, ?_, ?_, fun _ => rfl, rfl, rfl, ⟨5, rfl⟩, ⟨3, 4, 0, 1, 0, rfl, rfl, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change [allocStep, accessStep, Step.lockWait 0 1, Step.lockAcquire 0 1 0, Step.lockRelease 0 1, Step.crash] = [] at h
    cases h
  · exact ⟨allocStep, List.mem_cons_self, Option.some_ne_none _⟩
  · exact ⟨allocStep, List.mem_cons_self, Or.inr rfl⟩
  · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_)))))
    · refine ⟨?_, ?_, fun h => (by cases h), by omega, by show (1 : Nat) + 1 ≤ 2 ^ 64; omega, ?_, fun _ _ hd => (by cases hd)⟩
      · intro b cell hmem hlive
        change none = some cell at hmem
        cases hmem
      · intro cell hmem
        change none = some cell at hmem
        cases hmem
      · intro off ty w hoff hl
        simp only [hoff, ite_true] at hl
        injection hl with hp
        cases hp
        omega
    · refine ⟨?_, ?_, dataCell, rfl, Nat.le_refl 1, Nat.lt_succ_self 1, ?_, rfl, ?_, ?_, ?_⟩
      · refine ⟨?_, dataCell, rfl, rfl, rfl⟩
        · change cap ∈ [cap]
          exact List.mem_cons_self
      · change (1 : Nat) < 2 ^ 64
        omega
      · intro hwrite
        rfl
      · intro hwrite
        rfl
      · exact Nat.le_refl 1
      · exact ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · exact True.intro
  · exact raceFree_of_cells (Nat.le_of_ble_eq_true rfl)
  · exact allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro)))))
  · exact leakFree_of_all
      (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro))))))
  · exact allSteps_cons_of True.intro (allSteps_cons_of (by first | exact True.intro | exact noDownFlowAt_access rfl) (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro)))))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_)))))
      · exact True.intro
      · intro cell hc
        change some dataCell = some cell at hc
        cases hc
        intro h
        cases h
      · exact True.intro
      · exact True.intro
      · exact True.intro
      · exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 6 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [steps, allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
    · intro i j _ _ dest _ a b _ _ hi
      have hlt : i < 6 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [steps, allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 6 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [steps, allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
  · exact allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro)))))
  · exact allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro)))))
  · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_)))))
    · exact True.intro
    · exact True.intro
    · rfl
    · refine ⟨?_, rfl, ?_, rfl⟩
      · intro l' r' hl
        change (none : Option (Ctx × Nat)) = some (0, r') at hl
        cases hl
      · intro r hr
        change (none : Option Nat) = some r at hr
        cases hr
    · exact ⟨0, rfl⟩
    · exact True.intro
  · exact allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro)))))
  · exact allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro)))))
  · refine ⟨?_, requiredOrdered_of_all rfl⟩
    exact allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro)))))
  · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_)))))
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · intro img himg
      change decide (img 0 = 0) = true
      change (∀ l, TornOf (fun a => a = (accessStep.apply (allocStep.apply init)).durable l ∨
        (l, a) ∈ (accessStep.apply (allocStep.apply init)).dirty) (img l)) at himg
      have hdurable : (accessStep.apply (allocStep.apply init)).durable 0 = 0 := rfl
      have hdirty : (accessStep.apply (allocStep.apply init)).dirty = [(1, 5)] := rfl
      apply decide_eq_true
      apply eq_zero_of_forall_byte_zero
      intro i
      obtain ⟨a, ha, hbe⟩ := himg 0 i
      have ha0 : a = 0 := by
        rcases ha with h | h
        · rw [h, hdurable]
        · rw [hdirty] at h
          simp only [List.mem_singleton] at h
          have hfst := congrArg Prod.fst h
          cases hfst
      rw [ha0, Nat.zero_div, Nat.mod_eq_of_lt (Nat.zero_lt_succ 255)] at hbe
      exact hbe
  · exact allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro)))))
  · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_)))))
    · apply boundsMetAt_pinned
      · apply liveWithin64_of_le_one
        · intro b hb
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          exact hb1
        · intro b hb cell hc
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          subst hb1
          change some dataCell = some cell at hc
          cases hc
          exact Nat.le_refl 1
      · intro l c rank hl
        change (none : Option (Ctx × Nat)) = some (c, rank) at hl
        cases hl
      · intro c d shp h
        simp only [allocStep] at h
        cases h
    · apply boundsMetAt_pinned
      · apply liveWithin64_of_le_one
        · intro b hb
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          exact hb1
        · intro b hb cell hc
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          subst hb1
          change some dataCell = some cell at hc
          cases hc
          exact Nat.le_refl 1
      · intro l c rank hl
        change (none : Option (Ctx × Nat)) = some (c, rank) at hl
        cases hl
      · intro c d shp h
        simp only [accessStep] at h
        cases h
    · apply boundsMetAt_pinned
      · apply liveWithin64_of_le_one
        · intro b hb
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          exact hb1
        · intro b hb cell hc
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          subst hb1
          change some dataCell = some cell at hc
          cases hc
          exact Nat.le_refl 1
      · intro l c rank hl
        change (none : Option (Ctx × Nat)) = some (c, rank) at hl
        cases hl
      · intro c d shp h
        cases h
    · apply boundsMetAt_pinned
      · apply liveWithin64_of_le_one
        · intro b hb
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          exact hb1
        · intro b hb cell hc
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          subst hb1
          change some dataCell = some cell at hc
          cases hc
          exact Nat.le_refl 1
      · intro l c rank hl
        by_cases hl1 : l = 1
        · subst hl1
          change some (0, 0) = some (c, rank) at hl
          injection hl with hcr
          cases hcr
          exact ⟨Nat.zero_le 1000, Nat.zero_le 1000⟩
        · simp only [Step.apply, upd, hl1] at hl
          cases hl
      · intro c d shp h
        cases h
    · apply boundsMetAt_pinned
      · apply liveWithin64_of_le_one
        · intro b hb
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          exact hb1
        · intro b hb cell hc
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          subst hb1
          change some dataCell = some cell at hc
          cases hc
          exact Nat.le_refl 1
      · intro l c rank hl
        by_cases hl1 : l = 1
        · subst hl1
          change (none : Option (Ctx × Nat)) = some (c, rank) at hl
          cases hl
        · simp only [Step.apply, upd, hl1] at hl
          cases hl
      · intro c d shp h
        cases h
    · apply boundsMetAt_pinned
      · apply liveWithin64_of_le_one
        · intro b hb
          have hb1 : b ∈ ([] : List Nat) := hb
          cases hb1
        · intro b hb cell hc
          have hb1 : b ∈ ([] : List Nat) := hb
          cases hb1
      · intro l c rank hl
        change (none : Option (Ctx × Nat)) = some (c, rank) at hl
        cases hl
      · intro c d shp h
        cases h
  · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_)))))
    · exact True.intro
    · refine ⟨rfl, ?_, ?_, fun _ => rfl⟩
      · intro i hi
        cases hi
      · intro _ hk
        cases hk
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · exact True.intro


theorem refNonEmpty2 : RefNonEmptyStatement2 := by
  refine ⟨refLockDisciplineViolated, refAskProvenanceViolated, refConstTimeViolated,
    refRequiredViolated, refCrashConsistentViolated, refClausesHoldViolated, refBoundsMetViolated, ?_⟩
  exact refSatisfyingRunAll

end Gabbro.Core.Ref
