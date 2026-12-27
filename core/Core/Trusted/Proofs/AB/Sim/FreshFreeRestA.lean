module

public import Core.Trusted.Proofs.AB.Sim.FreshFree
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAlloc
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAccess

/-!
  Appended-step cases of the fresh-content/pending agreement (`freshFree_iff`), split
  one step constructor per lemma so each proof stays within its heartbeat budget.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {ua : Nat → Nat}

/-- Appended-step case of `freshFree_iff`: erase. -/
theorem freshFree_append_erase {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {c : Ctx} {via : Cap}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur (ua0 := ua)).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (hfres : FreshGen (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)]) domB dur (ua0 := ua)))
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (hmsr : memorySafeAt ((State.empty dom dur).after run) (.erase c via))
    (herase : EraseCreatedBound dur ua ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.erase c via)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)]) domB dur (ua0 := ua)).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.erase c via)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)]) domB dur (ua0 := ua)).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via))
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append_other (fun _ _ _ _ h => by cases h) herase, pending_append]
  constructor
  ·
    have hmsr' : memorySafeAt ((State.empty dom dur).after run) (.erase c via) := hmsr
    obtain ⟨cell, hcell, hgen⟩ := erasable_cell hmsr'.1
    have hsize : (((State.empty dom dur).after run).cells via.loc).elim 1 (fun cell => cell.size) = cell.size := by
      rw [hcell]
      rfl
    have hcov : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.erase c via)]) domB dur (ua0 := ua)).Covers (toHandle via) l ↔ via.loc ≤ l ∧ l < via.loc + cell.size := by
      have hcells : (Execution.ofList (readRun (State.empty dom dur) [] run ++
            [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
              (.erase c via)]) domB dur (ua0 := ua)).cellsAt (readRun (State.empty dom dur) [] run).length via.loc =
          some (cell.size, via.gen, cell.state) := by
        rw [cellsAt_congr _ hpt]
        rw [cellsAt_after dom domB run hres (readRun (State.empty dom dur) [] run).length (by
          rw [readRun_length]; simp only [List.length_nil, Nat.zero_add]; exact Nat.le_refl _) via.loc]
        simp only [readRun_length, List.length_nil, Nat.zero_add, List.take_of_length_le (Nat.le_refl _), hcell, Option.map_some, hgen]
      obtain ⟨a0, c₀, o₀, l₀, k₀, p₀, du₀, ly₀, shp₀, ha0, -, hev0⟩ :=
        cellsAt_some_creation (readRun (State.empty dom dur) [] run).length via.loc cell.size via.gen cell.state hcells
      constructor
      · rintro ⟨n, size, owner, label, kind, purpose, hcr, hb1, hb2⟩
        have hna : n = a0 := by
          by_contra hne2
          rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev2⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev2⟩ <;>
            rcases hev0 with hev0 | ⟨cv0, hev0⟩
          · exact hfres n a0 c₂ c₀ via.loc size cell.size via.gen owner o₀ label l₀ kind k₀ purpose p₀
              du₂ du₀ ly₂ ly₀ shp₂ shp₀ (fun _ => 0) (fun _ => 0) hne2 (Or.inl hev2) (Or.inl hev0)
          · exact hfres n a0 c₂ c₀ via.loc size cell.size via.gen owner o₀ label l₀ kind k₀ purpose p₀
              du₂ du₀ ly₂ ly₀ shp₂ shp₀ (fun _ => 0) cv0 hne2 (Or.inl hev2) (Or.inr hev0)
          · exact hfres n a0 c₂ c₀ via.loc size cell.size via.gen owner o₀ label l₀ kind k₀ purpose p₀
              du₂ du₀ ly₂ ly₀ shp₂ shp₀ cv₂ (fun _ => 0) hne2 (Or.inr hev2) (Or.inl hev0)
          · exact hfres n a0 c₂ c₀ via.loc size cell.size via.gen owner o₀ label l₀ kind k₀ purpose p₀
              du₂ du₀ ly₂ ly₀ shp₂ shp₀ cv₂ cv0 hne2 (Or.inr hev2) (Or.inr hev0)
        subst hna
        constructor
        · exact hb1
        · have hsizeeq : size = cell.size := by
            rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev2⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev2⟩ <;>
              rcases hev0 with hev0 | ⟨cv0, hev0⟩
            · have hev2' : ((readRun (State.empty dom dur) [] run) ++
                  [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)])[n]? =
                  some (.alloc c₂ via.loc size via.gen owner label kind purpose du₂ ly₂ shp₂) := hev2
              have h2 := Option.some.inj (hev2'.symm.trans hev0)
              injection h2 with _ _ hsz
            · have hev2' : ((readRun (State.empty dom dur) [] run) ++
                  [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)])[n]? =
                  some (.alloc c₂ via.loc size via.gen owner label kind purpose du₂ ly₂ shp₂) := hev2
              injection (Option.some.inj (hev2'.symm.trans hev0))
            · have hev2' : ((readRun (State.empty dom dur) [] run) ++
                  [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)])[n]? =
                  some (.allocFresh c₂ via.loc size via.gen owner label kind purpose du₂ ly₂ shp₂ cv₂) := hev2
              injection (Option.some.inj (hev2'.symm.trans hev0))
            · have hev2' : ((readRun (State.empty dom dur) [] run) ++
                  [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)])[n]? =
                  some (.allocFresh c₂ via.loc size via.gen owner label kind purpose du₂ ly₂ shp₂ cv₂) := hev2
              have h2 := Option.some.inj (hev2'.symm.trans hev0)
              injection h2 with _ _ hsz
          exact hsizeeq ▸ hb2
      · rintro ⟨hb1, hb2⟩
        refine ⟨a0, cell.size, o₀, l₀, k₀, p₀, ?_, hb1, hb2⟩
        rcases hev0 with hev0 | ⟨cv0, hev0⟩
        · exact Or.inl ⟨c₀, du₀, ly₀, shp₀, hev0⟩
        · exact Or.inr ⟨c₀, du₀, ly₀, shp₀, cv0, hev0⟩
    simp only [Step.apply, hsize, ih1, List.mem_filter, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
      Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq, hcov]
    constructor
    · intro hold
      obtain ⟨hold1, hold2⟩ := hold
      refine Or.inl ⟨hold1, fun h => by simp only [reduceCtorEq] at h, fun h => by simp only [reduceCtorEq] at h, ?_, ?_, ?_⟩
      · intro _ hU
        rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ | ⟨hh, ee, vv, ww, hev', -⟩ | ⟨l', vv, hev', -⟩) |
          (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
           ⟨cc, hh2, hev', hcov'⟩) | hF | hR | ⟨v, hfv⟩
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · have h2 := hevlen.symm.trans hev'
          simp only [readStep, Option.some.injEq, Ev.erase.injEq] at h2
          obtain ⟨-, h2⟩ := h2
          subst h2
          have hrng := hcov.mp hcov'
          rw [decide_eq_true hrng] at hold2
          simp only [Bool.not_true, Bool.false_eq_true] at hold2
        · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', -, -, -⟩ := hF
          exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
          exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hfv) (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
      · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
        cases heq
      · intro l' heq' _
        cases heq'
    · rintro (⟨holdF, -, -, hcl1, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
        d', ly', shp', content', heq, -, -, -⟩)
      · refine ⟨holdF, ?_⟩
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hrng
        exact hcl1 (fun l' hl' => by simp only [hevlen, readStep, Option.some.injEq, reduceCtorEq] at hl')
          (Or.inr (Or.inl (Or.inr ⟨c, toHandle via, hevlen, hcov.mpr hrng⟩)))
      · cases heq
  ·
    simp only [Step.apply, PendingAt, readStep, hevlen, reduceCtorEq, hpt]
    constructor
    · intro h
      obtain ⟨w', hw', hh', ee', hev', hw3, hl3, hclearx⟩ := ih2.mp h
      refine Or.inl ⟨w', hh', ee', by omega, ?_, hw3, hl3, ?_, ?_, ?_, ?_, ?_⟩
      · exact hev'
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact h1
        · exact h2
        · intro d
          have := h3 d
          exact this
        · exact h4
      · intro h; cases h
      · intro h; cases h
      · intro d h; cases h
      · intro h' e' v'
        exact Or.inl (fun hh => by cases hh)
    · rintro (⟨w', hh', ee', hw', hev', hw3, hl3, hclearx, -, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3,
          fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h,
              fun d h => h3 d h, h4⟩⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

/-- Appended-step case of `freshFree_iff`: fault. -/
theorem freshFree_append_fault {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {l0 : Loc} {v : Nat}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur (ua0 := ua)).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur ua ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.fault l0 v)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)]) domB dur (ua0 := ua)).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.fault l0 v)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)]) domB dur (ua0 := ua)).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v))
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append_other (fun _ _ _ _ h => by cases h) herase, pending_append]
  constructor
  ·
    simp only [Step.apply, ih1, List.mem_filter, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
      Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq,
      and_true, true_and, or_false]
    constructor
    · intro hold
      obtain ⟨hold1, hold2⟩ := hold
      refine Or.inl ⟨hold1, fun h => by simp only [reduceCtorEq] at h, fun h => by simp only [reduceCtorEq] at h, ?_, ?_, ?_⟩
      · intro _ hU
        rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ | ⟨hh, ee, vv, ww, hev', -⟩ | ⟨l', vv, hev', -⟩) |
          (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
           ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', -, -, -⟩ := hF
          exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
          exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · have h2 := hevlen.symm.trans hfv
          simp only [readStep, Option.some.injEq, Ev.fault.injEq] at h2
          obtain ⟨h2, -⟩ := h2
          exact (decide_eq_true_iff.mp hold2) h2.symm
      · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
        cases heq
      · intro l' heq' _
        cases heq'
    · rintro (⟨holdF, -, -, hcl1, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
        d', ly', shp', content', heq, -, -, -⟩)
      · refine ⟨holdF, ?_⟩
        apply decide_eq_true
        intro hll
        exact hcl1 (fun l' hl' => by simp only [hevlen, readStep, Option.some.injEq, reduceCtorEq] at hl')
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, by rw [hll]; exact hevlen⟩))))
      · cases heq
  ·
    simp only [Step.apply, PendingAt, readStep, hevlen, reduceCtorEq, hpt]
    constructor
    · intro h
      obtain ⟨w', hw', hh', ee', hev', hw3, hl3, hclearx⟩ := ih2.mp h
      refine Or.inl ⟨w', hh', ee', by omega, ?_, hw3, hl3, ?_, ?_, ?_, ?_, ?_⟩
      · exact hev'
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact h1
        · exact h2
        · intro d
          have := h3 d
          exact this
        · exact h4
      · intro h; cases h
      · intro h; cases h
      · intro d h; cases h
      · intro h' e' v'
        exact Or.inl (fun hh => by cases hh)
    · rintro (⟨w', hh', ee', hw', hev', hw3, hl3, hclearx, -, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3,
          fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h,
              fun d h => h3 d h, h4⟩⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

end Gabbro.Core.AB
