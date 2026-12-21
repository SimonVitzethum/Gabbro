module

public import Core.Trusted.Proofs.AB.Sim.FreshFree
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAlloc
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAccess
public import Core.Trusted.Proofs.AB.Sim.FreshFreeRestB

/-!
  Appended-step cases of the fresh-content/pending agreement (`freshFree_iff`), split
  one step constructor per lemma so each proof stays within its heartbeat budget.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


/-- Appended-step case of `freshFree_iff`: warm restart. Split out for its heartbeat budget. -/
theorem freshFree_append_crashWarm {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : ((State.empty dom dur).after run).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur (readRun (State.empty dom dur) [] run ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.crashWarm)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)]) domB dur).FreshIn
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
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)) := by
    show ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crashWarm))
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append herase, pending_append]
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
      obtain ⟨w', hw', hdev, hclearx⟩ := ih2.mp h
      refine Or.inl ⟨⟨w', by omega, ?_, ?_⟩, ?_, ?_, ?_⟩
      · obtain ⟨hh', ee', hev', hw3, hl3⟩ := hdev
        exact ⟨hh', ee', hev', hw3, hl3⟩
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
        refine ⟨h1, h2, h3⟩
      · intro h; cases h
      · intro h; cases h
      · intro d h; cases h
    · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3⟩, fun k hk1 hk2 => by
          obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
          exact ⟨fun h => h1 h, fun h => h2 h, fun d h => h3 d h⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

local macro "fresh_other" ih1:ident ih2:ident herase:ident hevlen:ident hpt:ident hmsr:ident : tactic =>
  `(tactic|
    rw [freshIn_append $herase, pending_append]
    constructor
    · simp only [Step.apply, State.charge, $ih1, readStep, Execution.Updates, Execution.WritesAt,
        Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt, Execution.Faults, $hevlen,
        reduceCtorEq, and_true, true_and, or_false]
      constructor
      · intro hold
        refine Or.inl ⟨hold, fun h => by simp only [readStep, reduceCtorEq] at h,
          fun h => by simp only [readStep, reduceCtorEq] at h, ?_, ?_, ?_⟩
        · intro _ hU
          rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ |
            ⟨l', vv, hev', -⟩) |
            (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
             ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · first
            | exact hmsr
            | exact absurd (hevlen.symm.trans hev')
                (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content',
              hev', -, -, -⟩ := hF
            exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
            exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen.symm.trans hfv)
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq,
            -, -⟩
          cases heq
        · intro l' heq' _
          cases heq'
      · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly',
          shp', content', heq, -, -, -⟩)
        · exact holdF
        · cases heq
    · simp only [Step.apply, PendingAt, readStep, $hevlen, reduceCtorEq, $hpt]
      constructor
      · intro h
        obtain ⟨w', hw', hdev, hclearx⟩ := $ih2.mp h
        refine Or.inl ⟨⟨w', by omega, ?_, ?_⟩, ?_, ?_, ?_⟩
        · obtain ⟨hh', ee', hev', hw3, hl3⟩ := hdev
          exact ⟨hh', ee', hev', hw3, hl3⟩
        · intro k hk1 hk2
          obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
          refine ⟨h1, h2, h3⟩
        · intro h; cases h
        · intro h; cases h
        · intro d h; cases h
      · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
        · exact $ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3⟩,
            fun k hk1 hk2 => by
              obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
              exact ⟨fun h => h1 h, fun h => h2 h, fun d h => h3 d h⟩⟩
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    )

/-- Appended-step case of `freshFree_iff` for every remaining step kind: the generic
    argument (the step neither zeroes fresh content nor queues or drains a pending write
    the lemmas above do not name). Split out for its heartbeat budget. -/
theorem freshFree_append_other {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {r : Step} {l : Loc}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : ((State.empty dom dur).after run).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (hmsr : memorySafeAt ((State.empty dom dur).after run) r)
    (herase : EraseCreatedBound dur (readRun (State.empty dom dur) [] run ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) r).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) r).devPending.find?
        (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])[a]? =
        (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r) := by
    show ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r)
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  cases r <;> fresh_other ih1 ih2 herase hevlen hpt hmsr

/-- Fresh content and pending device writes agree on A and on the reading, by induction on the
    run from the empty start. -/
theorem freshFree_iff {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat} (run : Run)
    (hs : MemorySafe (State.empty dom dur) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) (l : Loc) :
    (l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l) ∧
    (((State.empty dom dur).after run).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l) := by
  induction run using List.reverseRecOn with
  | nil =>
    constructor
    · constructor
      · intro h
        exact absurd h (by simp only [State.after, State.empty, List.foldl_nil, List.not_mem_nil, not_false_eq_true])
      · intro h
        obtain ⟨u, -, hu, -⟩ := h
        rw [show (readRun (State.empty dom dur) [] []).length = 0 from rfl] at hu
        omega
    · constructor
      · intro h
        rw [show ((State.empty dom dur).after []).devPending = [] from rfl] at h
        exact absurd h (by simp only [List.find?_nil, ne_eq, eq_self_iff_true, not_not])
      · intro h
        obtain ⟨w', hw', -⟩ := h
        rw [show (readRun (State.empty dom dur) [] []).length = 0 from rfl] at hw'
        omega
  | append_singleton run r ih =>
    obtain ⟨hsrun, hmsr⟩ := memorySafe_snoc hs
    have hresrun : ∀ snap : Snap, .restore snap ∉ run :=
      fun snap hmem => hres snap (List.mem_append.mpr (Or.inl hmem))
    obtain ⟨ih1, ih2⟩ := ih hsrun hresrun
    have hstate : (State.empty dom dur).after (run ++ [r]) =
        Step.apply ((State.empty dom dur).after run) r := by
      show List.foldl Step.apply (State.empty dom dur) (run ++ [r]) =
        Step.apply (List.foldl Step.apply (State.empty dom dur) run) r
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
    have hread : readRun (State.empty dom dur) [] (run ++ [r]) =
        readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r] :=
      readRun_snoc _ _ _ _
    have hvis : VisInv ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) := by
      have h := (vis_run dom run hsrun hresrun
        (not_mem_undWrite_of_memorySafe hsrun) run.length le_rfl).1
      simpa only [List.take_of_length_le le_rfl] using h
    have hcov : CovInv (readRun (State.empty dom dur) [] run) := by
      have h := (vis_run dom run hsrun hresrun
        (not_mem_undWrite_of_memorySafe hsrun) run.length le_rfl).2
      simpa only [List.take_of_length_le le_rfl] using h
    have hdurS : ((State.empty dom dur).after run).durRegion = dur := by
      rw [after_durRegion _ _ hresrun]
      rfl
    have hfres : FreshGen (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur) := by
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
          exact reading_freshGenG (dR := dur) (State.empty dom dur) run dom hresrun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ content₁ content₂ hne ha' hb'
      · have hres' : ∀ snap : Snap, .restore snap ∉ run ++ [r] := by
          intro snap hmem
          rcases List.mem_append.mp hmem with hm | hm
          · exact hresrun snap hm
          · simp only [List.mem_singleton] at hm
            exact hr ⟨snap, hm.symm⟩
        have h := reading_freshGen (dR := dur) (State.empty dom dur) (run ++ [r]) dom hres'
        rwa [readRun_snoc] at h
    have herase : EraseCreatedBound dur (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB
      (readRun (State.empty dom dur) [] run).length := eraseCreatedBound_append hs hfres hresrun
    have hevlen : (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
        some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r) := by
      show (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])[(readRun (State.empty dom dur) [] run).length]? =
        some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r)
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem?_singleton, if_true]
    rw [hstate, hread]
    have hlen2 : (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]).length =
        (readRun (State.empty dom dur) [] run).length + 1 := by simp only [List.length_append, List.length_singleton]
    rw [hlen2]
    have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
        (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])[a]? =
        (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
      rw [List.getElem?_append_left ha]
    cases r with
    | alloc c base size label kind purpose dstep layout exec shp =>
      exact freshFree_append_alloc ih1 ih2 hvis hcov hdurS herase
    | allocFresh c base size label kind purpose dstep layout exec shp content =>
      exact freshFree_append_allocFresh ih1 ih2 hvis hcov hdurS herase
    | access c via ev authBy dstep =>
      exact freshFree_append_access ih1 ih2 hvis hcov hdurS herase
    | devWrite c via ev => exact freshFree_append_devWrite ih1 ih2 hmsr herase
    | drainDev l0 => exact freshFree_append_drainDev ih1 ih2 herase
    | erase c via => exact freshFree_append_erase ih1 ih2 hfres hresrun hmsr herase
    | fault l0 v => exact freshFree_append_fault ih1 ih2 herase
    | crash => exact freshFree_append_crash ih1 ih2 herase
    | crashWarm => exact freshFree_append_crashWarm ih1 ih2 herase
    | resetDev d => exact freshFree_append_resetDev ih1 ih2 hvis herase
    | _ => exact freshFree_append_other ih1 ih2 hmsr herase

end Gabbro.Core.AB
