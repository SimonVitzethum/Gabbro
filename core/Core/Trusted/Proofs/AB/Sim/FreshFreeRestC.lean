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
      refine Or.inl ⟨⟨w', by omega, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · obtain ⟨hh', ee', hev', hw3, hl3⟩ := hdev
        exact ⟨hh', ee', hev', hw3, hl3⟩
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
        refine ⟨h1, h2, h3, h4⟩
      · intro h; cases h
      · intro h; cases h
      · intro d h; cases h
      · intro h' e' v'
        exact Or.inl (fun hh => by simp at hh)
    · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3⟩, fun k hk1 hk2 => by
          obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
          exact ⟨fun h => h1 h, fun h => h2 h, fun d h => h3 d h, h4⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq


/-- The reading of an appended step is fresh-generation clean: a restore step's reading
    is no allocation, and otherwise it is the reading of the whole run. Split out of
    `freshFree_iff` for its heartbeat budget. -/
theorem freshGen_append {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {r : Step}
    (hresrun : ∀ snap : Snap, .restore snap ∉ run) :
    FreshGen (Execution.ofList (readRun (State.empty dom dur) [] run ++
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


/-- Appended-step case of `freshFree_iff`: drainDevTo. The landed drain empties the queue at
    `ev.loc` and removes that word from `freshFree`; the named entry is queued (memory safety of
    the step), so the reading's `Updates` at the appended index holds exactly there. -/
theorem freshFree_append_drainDevTo {dom : Ctx → Domain} {dur : Option (Nat × Nat)}
    {domB : Ctx → Nat} {run : List Step} {l : Loc} {c : Ctx} {via : Cap} {ev : Event} {v : Nat}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l))
        ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
        (.drainDevTo c via ev v)]) domB (readRun (State.empty dom dur) [] run).length)
    (hseg : ∀ entry, entry ∈ ((State.empty dom dur).after run).devPending →
      ∃ w, (readRun (State.empty dom dur) [] run)[w]? =
          some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
        entry.2.2.kind.writes = true ∧
        ∀ k, w < k → k < (readRun (State.empty dom dur) [] run).length →
          (readRun (State.empty dom dur) [] run)[k]? ≠ some (.drainDev entry.2.2.loc) ∧
          (readRun (State.empty dom dur) [] run)[k]? ≠ some .crash ∧
          (∀ d, (readRun (State.empty dom dur) [] run)[k]? ≠ some (.resetDev d)) ∧
          ∀ h' e' v, (readRun (State.empty dom dur) [] run)[k]? ≠
            some (.drainDevTo h' e' v) ∨ e'.loc ≠ entry.2.2.loc)
    (hmem : (c, via, ev) ∈ ((State.empty dom dur).after run).devPending) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.drainDevTo c via ev v)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.drainDevTo c via ev v)).devPending.find?
        (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])[a]? = (readRun (State.empty dom dur) [] run)[a]? :=
    fun a ha => by rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur).event
      (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
        (.drainDevTo c via ev v)) := by
    show ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
        (.drainDevTo c via ev v))
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  obtain ⟨w0, hw0, hw0w, hseg0⟩ := hseg (c, via, ev) hmem
  have hw0lt : w0 < (readRun (State.empty dom dur) [] run).length :=
    (List.getElem?_eq_some_iff.mp hw0).1
  have hpendNamed : pendingDevWriteAt (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur).event ev.loc w0
      (readRun (State.empty dom dur) [] run).length (toHandle via) ev := by
    refine ⟨?_, hw0w, rfl, hw0lt, fun k hk1 hk2 => ⟨?_, ?_, ?_, ?_⟩⟩
    · show ((readRun (State.empty dom dur) [] run) ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.drainDevTo c via ev v)])[w0]? = some (.devWrite (toHandle via) ev)
      rw [hpt w0 hw0lt]
      exact hw0
    · show ((readRun (State.empty dom dur) [] run) ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.drainDevTo c via ev v)])[k]? ≠ some (.drainDev ev.loc)
      rw [hpt k (by omega)]
      exact (hseg0 k hk1 hk2).1
    · show ((readRun (State.empty dom dur) [] run) ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.drainDevTo c via ev v)])[k]? ≠ some .crash
      rw [hpt k (by omega)]
      exact (hseg0 k hk1 hk2).2.1
    · intro d
      show ((readRun (State.empty dom dur) [] run) ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.drainDevTo c via ev v)])[k]? ≠ some (.resetDev d)
      rw [hpt k (by omega)]
      exact (hseg0 k hk1 hk2).2.2.1 d
    · intro h' e' v' hev
      have hev' : (readRun (State.empty dom dur) [] run)[k]? =
          some (.drainDevTo h' e' v') := by
        rw [← hpt k (by omega)]
        exact hev
      rcases (hseg0 k hk1 hk2).2.2.2 h' e' v' with hne | hne
      · exact absurd hev' hne
      · exact hne
  have hupd : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur).Updates
      (readRun (State.empty dom dur) [] run).length ev.loc :=
    Or.inl (Or.inr (Or.inr (Or.inl ⟨toHandle via, ev, v, w0, hevlen, rfl, hpendNamed⟩)))
  rw [freshIn_append herase, pending_append]
  constructor
  · by_cases hl : ev.loc = l
    · constructor
      · intro hold
        simp only [Step.apply, List.mem_filter, decide_eq_true_eq] at hold
        exact (hold.2 hl.symm).elim
      · intro hF
        rcases hF with ⟨-, -, -, h4, -, -⟩ |
          ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq,
            -, -, -⟩
        · exact (h4 (fun l' hl' => by
            simp only [readStep, Option.some.injEq, reduceCtorEq] at hl')
            (by rw [← hl]; exact hupd)).elim
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    · constructor
      · intro hold
        have hold' : l ∈ ((State.empty dom dur).after run).freshFree ∧ l ≠ ev.loc := by
          simpa only [Step.apply, List.mem_filter, decide_eq_true_eq] using hold
        refine Or.inl ⟨ih1.mp hold'.1, fun h => by
          simp only [readStep, Option.some.injEq, reduceCtorEq] at h,
          fun h => by simp only [readStep, Option.some.injEq, reduceCtorEq] at h, ?_, ?_, ?_⟩
        · intro _ hU
          simp only [Execution.Updates, Execution.WritesAt, Execution.Zeroes, Execution.FreshAt,
            Execution.ResetsAt, Execution.Faults] at hU
          rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ |
            ⟨hh, ee, vv, ww, hev', hll, -⟩ | ⟨l', vv, hev', -⟩) |
            (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
             ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · have h2 := hevlen.symm.trans hev'
            simp only [readStep, Option.some.injEq, Ev.drainDevTo.injEq] at h2
            obtain ⟨-, h2ee, -⟩ := h2
            rw [← h2ee] at hll
            exact hl hll
          · exact absurd (hevlen.symm.trans hev')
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
        · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content',
            heq, -, -⟩
          simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
        · intro l' heq' _
          simp only [readStep, Option.some.injEq, reduceCtorEq] at heq'
      · rintro (⟨holdF, -, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
          d', ly', shp', content', heq, -, -, -⟩)
        · simp only [Step.apply, List.mem_filter, decide_eq_true_eq]
          exact ⟨ih1.mpr holdF, fun h => hl h.symm⟩
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
  · by_cases hl : ev.loc = l
    · simp only [Step.apply, List.find?_eq_none, List.mem_filter, PendingAt, readStep, hevlen,
        ih2, reduceCtorEq, hl]
      constructor
      · intro h
        exact absurd h (by
          intro hh
          apply hh
          simp only [List.find?_eq_none, List.mem_filter, decide_eq_true_eq]
          intro p hp
          exact hp.2)
      · rintro (⟨⟨w', hw', -, hclearx⟩, -, -, -, h5⟩ | ⟨hh, ee, heq, -, -⟩)
        · rcases h5 (toHandle via) ev v with hne | hloc
          · exact absurd rfl hne
          · exact (hloc hl).elim
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    · have hfind_eq : ∀ xs : List (Nat × Cap × Event),
          (xs.filter (fun p => decide (p.2.2.loc ≠ ev.loc))).find? (fun p => p.2.2.loc = l) ≠ none ↔
          xs.find? (fun p => p.2.2.loc = l) ≠ none := by
        intro xs
        simp only [ne_eq, List.find?_eq_none]
        push_neg
        constructor
        · rintro ⟨x, hx1, hx2⟩
          simp only [List.mem_filter] at hx1
          exact ⟨x, hx1.1, hx2⟩
        · rintro ⟨x, hx1, hx2⟩
          refine ⟨x, List.mem_filter.mpr ⟨hx1, ?_⟩, hx2⟩
          rw [decide_eq_true_iff]
          intro hxx
          exact hl ((decide_eq_true_iff.mp hx2).symm.trans hxx).symm
      simp only [Step.apply, List.mem_filter, PendingAt, readStep, hevlen, reduceCtorEq, hl]
      constructor
      · intro h
        obtain ⟨w', hw', hdev, hclearx⟩ := ih2.mp ((hfind_eq _).mp h)
        refine Or.inl ⟨⟨w', by omega, hdev, fun k hk1 hk2 => by
          obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
          exact ⟨fun h => h1 h, fun h => h2 h, fun d h => h3 d h, h4⟩⟩, ?_, ?_, ?_, ?_⟩
        · intro h; cases h
        · intro h; cases h
        · intro d h; cases h
        · intro h' e' v'
          by_cases hh : h' = toHandle via ∧ e' = ev ∧ v' = v
          · obtain ⟨rfl, rfl, rfl⟩ := hh
            exact Or.inr hl
          · exact Or.inl (fun hEq => hh ⟨(Ev.drainDevTo.inj hEq).1.symm,
              (Ev.drainDevTo.inj hEq).2.1.symm, (Ev.drainDevTo.inj hEq).2.2.symm⟩)
      · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
        · exact (hfind_eq _).mpr (ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3⟩,
            fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h, fun d h => h3 d h, h4⟩⟩)
        · cases heq

/-- Appended-step case of `freshFree_iff` for a step that changes neither `freshFree` nor
    `devPending`, whose reading is no crash, drain, reset, device write or fresh creation
    covering `l`, and which updates no word `l`: the generic argument, split out of
    `freshFree_iff` for its heartbeat budget. -/
theorem freshFree_append_idle {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {r : Step} {l : Loc}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : ((State.empty dom dur).after run).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur (readRun (State.empty dom dur) [] run ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB
      (readRun (State.empty dom dur) [] run).length)
    (hff : (Step.apply ((State.empty dom dur).after run) r).freshFree =
      ((State.empty dom dur).after run).freshFree)
    (hdp : (Step.apply ((State.empty dom dur).after run) r).devPending =
      ((State.empty dom dur).after run).devPending)
    (hcrash : readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r ≠ .crash ∧
      readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r ≠ .crashWarm)
    (hdrain : ∀ l', readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r =
      .drainDev l' → l' ≠ l)
    (hupd : ¬ (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur).Updates
        (readRun (State.empty dom dur) [] run).length l)
    (hfresh : ¬ ∃ c base size gen owner label kind purpose d ly shp content,
      readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r =
        .allocFresh c base size gen owner label kind purpose d ly shp content ∧ base ≤ l ∧ l < base + size)
    (hpend1 : readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r ≠ .drainDev l)
    (hpend3 : ∀ d, readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r ≠
      .resetDev d)
    (hpend4 : ∀ h' e' v, readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r ≠
      .drainDevTo h' e' v ∨ e'.loc ≠ l)
    (hnotdev : ∀ hh ee, readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r ≠
      .devWrite hh ee) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) r).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) r).devPending.find?
        (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  rw [freshIn_append herase, pending_append]
  constructor
  · constructor
    · intro hold
      refine Or.inl ⟨ih1.mp (hff ▸ hold), hcrash.1, hcrash.2, fun _ => hupd, hfresh, ?_⟩
      intro l' hd hl'
      exact (hdrain l' hd hl').elim
    · rintro (⟨holdF, -, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d',
        ly', shp', content', heq, hle, hlt, -⟩)
      · rw [hff]
        exact ih1.mpr holdF
      · exact (hfresh ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content',
          heq, hle, hlt⟩).elim
  · rw [hdp]
    constructor
    · intro h
      exact Or.inl ⟨ih2.mp h, hpend1, hcrash.1, hpend3, hpend4⟩
    · rintro (⟨hpend, -, -, -, -⟩ | ⟨hh, ee, heq, -, -⟩)
      · exact ih2.mpr hpend
      · exact (hnotdev hh ee heq).elim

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
    have hseg : ∀ entry, entry ∈ ((State.empty dom dur).after run).devPending →
        ∃ w, (readRun (State.empty dom dur) [] run)[w]? =
          some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
          entry.2.2.kind.writes = true ∧
          ∀ k, w < k → k < (readRun (State.empty dom dur) [] run).length →
            (readRun (State.empty dom dur) [] run)[k]? ≠ some (.drainDev entry.2.2.loc) ∧
            (readRun (State.empty dom dur) [] run)[k]? ≠ some .crash ∧
            (∀ d, (readRun (State.empty dom dur) [] run)[k]? ≠ some (.resetDev d)) ∧
            ∀ h' e' v, (readRun (State.empty dom dur) [] run)[k]? ≠
              some (.drainDevTo h' e' v) ∨ e'.loc ≠ entry.2.2.loc := by
      have h := (vis_run dom run hsrun hresrun
        (not_mem_undWrite_of_memorySafe hsrun) run.length le_rfl).2.2
      simpa only [List.take_of_length_le le_rfl] using h
    have hcov : CovInv (readRun (State.empty dom dur) [] run) := by
      have h := (vis_run dom run hsrun hresrun
        (not_mem_undWrite_of_memorySafe hsrun) run.length le_rfl).2.1
      simpa only [List.take_of_length_le le_rfl] using h
    have hdurS : ((State.empty dom dur).after run).durRegion = dur := by
      rw [after_durRegion _ _ hresrun]
      rfl
    have hfres : FreshGen (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur) :=
      freshGen_append hresrun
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
    have hrr : ∀ snap : Snap, r ≠ .restore snap := fun snap hm =>
      hres snap (by rw [← hm]; exact List.mem_append.mpr (Or.inr List.mem_cons_self))
    cases r with
    | alloc c base size label kind purpose dstep layout exec shp =>
      exact freshFree_append_alloc ih1 ih2 hvis hcov hdurS herase
    | allocFresh c base size label kind purpose dstep layout exec shp content =>
      exact freshFree_append_allocFresh ih1 ih2 hvis hcov hdurS herase
    | access c via ev authBy dstep =>
      exact freshFree_append_access ih1 ih2 hvis hcov hdurS herase
    | devWrite c via ev => exact freshFree_append_devWrite ih1 ih2 hmsr herase
    | drainDev l0 => exact freshFree_append_drainDev ih1 ih2 herase
    | drainDevTo c via ev v => exact freshFree_append_drainDevTo ih1 ih2 herase hseg hmsr.1
    | erase c via => exact freshFree_append_erase ih1 ih2 hfres hresrun hmsr herase
    | fault l0 v => exact freshFree_append_fault ih1 ih2 herase
    | crash => exact freshFree_append_crash ih1 ih2 herase
    | crashWarm => exact freshFree_append_crashWarm ih1 ih2 herase
    | resetDev d => exact freshFree_append_resetDev ih1 ih2 hvis herase
    | restore snap => exact (hrr snap rfl).elim
    | undRead l => exact (hmsr : False).elim
    | undWrite l v => exact (hmsr : False).elim
    | undReg c pc r v cap npc => exact (hmsr : False).elim
    | copyOut l => exact (hmsr : False).elim
    | physObs l => exact (hmsr : False).elim
    | undRegRead c r v => exact (hmsr : False).elim
    | aliasPage virt phys size => exact (hmsr : False).elim
    | physObsCF c pc nxt => exact (hmsr : False).elim
    | _ =>
      exact freshFree_append_idle ih1 ih2 herase rfl rfl
        (by constructor <;> intro h <;> simp only [readStep, reduceCtorEq] at h)
        (by intro l' h; simp only [readStep, reduceCtorEq] at h)
        (by intro hU
            simp only [Execution.Updates, Execution.WritesAt, Execution.Zeroes,
              Execution.FreshAt, Execution.ResetsAt, Execution.Faults] at hU
            rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ |
              ⟨hh, ee, vv, ww, hev', -⟩ | ⟨l', vv, hev', -⟩) |
              (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
               ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
            · exact absurd (hevlen.symm.trans hev')
                (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev')
                (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev')
                (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev')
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
                (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true]))
        (by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, heq, -, -⟩
            simp only [readStep, reduceCtorEq] at heq)
        (by intro h; simp only [readStep, reduceCtorEq] at h)
        (by intro d h; simp only [readStep, reduceCtorEq] at h)
        (by intro h' e' v'
            exact Or.inl (fun h => by simp only [readStep, reduceCtorEq] at h))
        (by intro hh ee h; simp only [readStep, reduceCtorEq] at h)

end Gabbro.Core.AB
