module

public import Core.Trusted.Proofs.AB.Sim.FreshFree
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAlloc
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAccess
public import Core.Trusted.Proofs.AB.Sim.FreshFreeRestB

/-
  Appended crash and fresh-generation steps of the fresh-free transport, split out of
  `FreshFreeRestC` for size.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic



variable {ua : Nat → Nat}

/-- Appended-step case of `freshFree_iff`: warm restart. Split out for its heartbeat budget. -/
theorem freshFree_append_crashWarm {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur (ua0 := ua)).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : ((State.empty dom dur).after run).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur ua (readRun (State.empty dom dur) [] run ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.crashWarm)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)]) domB dur (ua0 := ua)).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.crashWarm)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)])[a]? =
        (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)]) domB dur (ua0 := ua)).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)) := by
    show ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm))
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append_other (fun _ _ _ _ h => by cases h) herase, pending_append]
  constructor
  · simp only [Step.apply, ih1, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
      Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq,
      and_true, true_and, or_false]
    constructor
    · intro hold
      exact absurd hold List.not_mem_nil
    · rintro (⟨-, -, hcw, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -, -⟩)
      · exact (hcw rfl).elim
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
  · simp only [Step.apply, PendingAt, readStep, hevlen, reduceCtorEq, hpt]
    constructor
    · intro h
      obtain ⟨w', hw', hh', ee', hev', hw3, hl3, hclearx⟩ := ih2.mp h
      refine Or.inl ⟨w', hh', ee', by omega, ?_, hw3, hl3, ?_, ?_, ?_, ?_, ?_⟩
      · exact hev'
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
        refine ⟨h1, h2, h3, h4⟩
      · intro h; cases h
      · intro h; cases h
      · intro d h; cases h
      · intro h' e' v'
        exact Or.inl (fun hh => by cases hh)
    · rintro (⟨w', hh', ee', hw', hev', hw3, hl3, hclearx, -, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3, fun k hk1 hk2 => by
          obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
          exact ⟨fun h => h1 h, fun h => h2 h, fun d h => h3 d h, h4⟩⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq


/-- The reading of an appended step is fresh-generation clean: a restore step's reading
    is no allocation, and otherwise it is the reading of the whole run. Split out of
    `freshFree_iff` for its heartbeat budget. -/
theorem freshGen_append {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {r : Step}
    (hresrun : ∀ snap : Snap, .restore snap ∉ run) :
    FreshGen (Execution.ofList (readRun (State.empty dom dur) [] run ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur (ua0 := ua)) := by
  by_cases hr : ∃ snap : Snap, r = .restore snap
  · obtain ⟨snap, rfl⟩ := hr
    intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ content₁ content₂ hne ha hb
    by_cases haL : a = (readRun (State.empty dom dur) [] run).length
    · subst haL
      simp only [Execution.ofList] at ha
      rw [List.getElem?_append_right (Nat.le_refl _)] at ha
      simp only [readStep, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq, or_false, false_or] at ha
    by_cases hbL : b = (readRun (State.empty dom dur) [] run).length
    · subst hbL
      simp only [Execution.ofList] at hb
      rw [List.getElem?_append_right (Nat.le_refl _)] at hb
      simp only [readStep, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq, or_false, false_or] at hb
    · have ha' : (readRun (State.empty dom dur) [] run)[a]? =
          some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) ∨
          (readRun (State.empty dom dur) [] run)[a]? =
          some (.allocFresh c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁ content₁) := by
        have hlt : a < (readRun (State.empty dom dur) [] run).length := by
          have hbound : a < (readRun (State.empty dom dur) [] run).length + 1 := by
            simp only [Execution.ofList] at ha
            rcases ha with ha | ha
            · have h2 := List.getElem?_eq_some_iff.mp ha
              simp only [List.length_append, List.length_singleton] at h2
              exact h2.1
            · have h2 := List.getElem?_eq_some_iff.mp ha
              simp only [List.length_append, List.length_singleton] at h2
              exact h2.1
          omega
        simp only [Execution.ofList] at ha
        rw [List.getElem?_append_left hlt] at ha
        exact ha
      have hb' : (readRun (State.empty dom dur) [] run)[b]? =
          some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) ∨
          (readRun (State.empty dom dur) [] run)[b]? =
          some (.allocFresh c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂ content₂) := by
        have hlt : b < (readRun (State.empty dom dur) [] run).length := by
          have hbound : b < (readRun (State.empty dom dur) [] run).length + 1 := by
            simp only [Execution.ofList] at hb
            rcases hb with hb | hb
            · have h2 := List.getElem?_eq_some_iff.mp hb
              simp only [List.length_append, List.length_singleton] at h2
              exact h2.1
            · have h2 := List.getElem?_eq_some_iff.mp hb
              simp only [List.length_append, List.length_singleton] at h2
              exact h2.1
          omega
        simp only [Execution.ofList] at hb
        rw [List.getElem?_append_left hlt] at hb
        exact hb
      exact reading_freshGenG (ua := ua) (dR := dur) (State.empty dom dur) run dom hresrun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ content₁ content₂ hne ha' hb'
  · have hres' : ∀ snap : Snap, .restore snap ∉ run ++ [r] := by
      intro snap hmem
      rcases List.mem_append.mp hmem with hm | hm
      · exact hresrun snap hm
      · simp only [List.mem_singleton] at hm
        exact hr ⟨snap, hm.symm⟩
    have h := reading_freshGen (ua := ua) (dR := dur) (State.empty dom dur) (run ++ [r]) dom hres'
    rwa [readRun_snoc] at h

end Gabbro.Core.AB
