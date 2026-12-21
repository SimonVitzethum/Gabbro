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

/-- Appended-step case of `freshFree_iff`: erase. -/
theorem freshFree_append_erase {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {c : Ctx} {via : Cap}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (hfres : FreshGen (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)]) domB dur))
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (hmsr : memorySafeAt ((State.empty dom dur).after run) (.erase c via))
    (herase : EraseCreatedBound dur ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.erase c via)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.erase c via)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.erase c via))
    rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append herase, pending_append]
  constructor
  ·
    have hmsr' : memorySafeAt ((State.empty dom dur).after run) (.erase c via) := hmsr
    obtain ⟨⟨-, cell, hcell, -, hgen⟩, -⟩ := hmsr'
    have hsize : (((State.empty dom dur).after run).cells via.loc).elim 1 (fun cell => cell.size) = cell.size := by
      rw [hcell]
      rfl
    have hcov : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.erase c via)]) domB dur).Covers (toHandle via) l ↔ via.loc ≤ l ∧ l < via.loc + cell.size := by
      have hcells : (Execution.ofList (readRun (State.empty dom dur) [] run ++
            [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
              (.erase c via)]) domB dur).cellsAt (readRun (State.empty dom dur) [] run).length via.loc =
          some (cell.size, via.gen, cell.state) := by
        rw [cellsAt_congr _ hpt]
        rw [cellsAt_after dom domB run hres (readRun (State.empty dom dur) [] run).length (by
          rw [readRun_length]; omega) via.loc]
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
        rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ | ⟨l', vv, hev', -⟩) |
          (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
           ⟨cc, hh2, hev', hcov'⟩) | hF | hR | ⟨v, hfv⟩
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
      obtain ⟨w', hw', hdev, hclearx⟩ := ih2.mp h
      refine Or.inl ⟨⟨w', by omega, ?_, ?_⟩, ?_, ?_, ?_⟩
      · obtain ⟨hh', ee', hev', hw3, hl3⟩ := hdev
        exact ⟨hh', ee', hev', hw3, hl3⟩
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
        refine ⟨?_, ?_, ?_⟩
        · exact h1
        · exact h2
        · intro d
          have := h3 d
          exact this
      · intro h; cases h
      · intro h; cases h
      · intro d h; cases h
    · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3⟩,
          fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h,
              fun d h => h3 d h⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

/-- Appended-step case of `freshFree_iff`: fault. -/
theorem freshFree_append_fault {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {l0 : Loc} {v : Nat}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.fault l0 v)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.fault l0 v)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.fault l0 v))
    rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append herase, pending_append]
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
        rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ | ⟨l', vv, hev', -⟩) |
          (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
           ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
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
      obtain ⟨w', hw', hdev, hclearx⟩ := ih2.mp h
      refine Or.inl ⟨⟨w', by omega, ?_, ?_⟩, ?_, ?_, ?_⟩
      · obtain ⟨hh', ee', hev', hw3, hl3⟩ := hdev
        exact ⟨hh', ee', hev', hw3, hl3⟩
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
        refine ⟨?_, ?_, ?_⟩
        · exact h1
        · exact h2
        · intro d
          have := h3 d
          exact this
      · intro h; cases h
      · intro h; cases h
      · intro d h; cases h
    · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3⟩,
          fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h,
              fun d h => h3 d h⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

/-- Appended-step case of `freshFree_iff`: crash. -/
theorem freshFree_append_crash {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.crash)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.crash)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash))
    rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append herase, pending_append]
  constructor
  ·
    simp only [Step.apply, ih1, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
      Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq]
    constructor
    · intro hold
      simp only [List.not_mem_nil] at hold
    · rintro (⟨-, hne, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩)
      · exact (hne rfl).elim
      · cases heq
  ·
    simp only [Step.apply, ih2, PendingAt, readStep, hevlen, reduceCtorEq]
    constructor
    · intro h
      exact (h rfl).elim
    · rintro (⟨-, -, hne, -⟩ | ⟨hh, ee, heq, -, -⟩)
      · exact absurd rfl hne
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

/-- Appended-step case of `freshFree_iff`: resetDev. -/
theorem freshFree_append_resetDev {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {d : Ctx}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (hvis : VisInv ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run))
    (herase : EraseCreatedBound dur ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.resetDev d)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.resetDev d)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d))
    rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append herase, pending_append]
  constructor
  ·
    have hupd : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.resetDev d)]) domB dur).Updates (readRun (State.empty dom dur) [] run).length l ↔
        resetZeroes (readRun (State.empty dom dur) [] run) d l (readRun (State.empty dom dur) [] run).length = true := by
      unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults
      constructor
      · intro hU
        rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ | ⟨l', vv, hev', -⟩) |
          (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
           ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', -, -, -⟩ := hF
          exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact resetsAt_append.mp hR
        · exact absurd (hevlen.symm.trans hfv) (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
      · intro hr
        exact Or.inr (Or.inr (Or.inr (Or.inl (resetsAt_append.mpr hr))))
    simp only [Step.apply, ih1, List.mem_filter, readStep, hevlen, reduceCtorEq]
    constructor
    · intro hold
      obtain ⟨hold1, hold2⟩ := hold
      refine Or.inl ⟨hold1, fun h => by simp only [reduceCtorEq] at h, fun h => by simp only [reduceCtorEq] at h, ?_, ?_, ?_⟩
      · intro _ hU
        obtain ⟨b, cell, hb1, hcellb, hcre, hb2⟩ := (resetZeroes_iff_devCell hvis).mp (hupd.mp hU)
        have htrue : (List.range (l + 1)).any (fun b => match ((State.empty dom dur).after run).cells b with
            | some cell => decide (((State.empty dom dur).after run).creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) = true :=
          List.any_eq_true.mpr ⟨b, List.mem_range.mpr (by omega), by rw [hcellb]; exact decide_eq_true ⟨hcre, hb2⟩⟩
        have hold2' : (!((List.range (l + 1)).any (fun b => match ((State.empty dom dur).after run).cells b with
            | some cell => decide (((State.empty dom dur).after run).creator b cell.gen = d ∧ l < b + cell.size)
            | none => false))) = true := hold2
        simp only [htrue, Bool.not_true, Bool.false_eq_true] at hold2'
      · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
        cases heq
      · intro l' heq' _
        cases heq'
    · rintro (⟨holdF, -, -, hcl1, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
        d', ly', shp', content', heq, -, -, -⟩)
      · refine ⟨holdF, ?_⟩
        show (!((List.range (l + 1)).any (fun b => match ((State.empty dom dur).after run).cells b with
          | some cell => decide (((State.empty dom dur).after run).creator b cell.gen = d ∧ l < b + cell.size)
          | none => false))) = true
        simp only [Bool.not_eq_true', List.any_eq_false]
        intro b hbmem
        cases hcellb : ((State.empty dom dur).after run).cells b with
        | none =>
          rw [Bool.not_eq_true]
        | some cell =>
          rw [Bool.not_eq_true]
          apply decide_eq_false
          intro hr
          exact hcl1 (fun l' hl' => by simp only [hevlen, readStep, Option.some.injEq, reduceCtorEq] at hl')
            (hupd.mpr ((resetZeroes_iff_devCell hvis).mpr ⟨b, cell,
              by have hle := List.mem_range.mp hbmem; omega, hcellb, hr.1, hr.2⟩))
      · cases heq
  ·
    simp only [Step.apply, ih2, PendingAt, readStep, hevlen, reduceCtorEq]
    constructor
    · intro h
      exact (h rfl).elim
    · rintro (⟨-, -, -, hne⟩ | ⟨hh, ee, heq, -, -⟩)
      · exact absurd rfl (hne d)
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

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
        exact absurd h (by simp only [State.after, State.empty, List.not_mem_nil, not_false_eq_true])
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
          rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)] at ha
          simp only [readStep, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq, or_false, false_or] at ha
        by_cases hbL : b = (readRun (State.empty dom dur) [] run).length
        · subst hbL
          simp only [Execution.ofList] at hb
          rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)] at hb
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
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      simp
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
    | crashWarm =>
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
    | resetDev d => exact freshFree_append_resetDev ih1 ih2 hvis herase
    | _ =>
      rw [freshIn_append herase, pending_append]
      constructor
      · simp only [Step.apply, State.charge, ih1, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
          Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq,
          and_true, true_and, or_false]
        constructor
        · intro hold
          refine Or.inl ⟨hold, fun h => by simp only [readStep, reduceCtorEq] at h, fun h => by simp only [readStep, reduceCtorEq] at h, ?_, ?_, ?_⟩
          · intro _ hU
            rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ | ⟨l', vv, hev', -⟩) |
              (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
               ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · first
              | exact hmsr
              | exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', -, -, -⟩ := hF
              exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
              exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hfv) (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
            cases heq
          · intro l' heq' _
            cases heq'
        · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
            d', ly', shp', content', heq, -, -, -⟩)
          · exact holdF
          · cases heq
      · simp only [Step.apply, PendingAt, readStep, hevlen, reduceCtorEq, hpt]
        constructor
        · intro h
          obtain ⟨w', hw', hdev, hclearx⟩ := ih2.mp h
          refine Or.inl ⟨⟨w', by omega, ?_, ?_⟩, ?_, ?_, ?_⟩
          · obtain ⟨hh', ee', hev', hw3, hl3⟩ := hdev
            exact ⟨hh', ee', hev', hw3, hl3⟩
          · intro k hk1 hk2
            obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
            refine ⟨?_, ?_, ?_⟩
            · exact h1
            · exact h2
            · intro d
              have := h3 d
              exact this
          · intro h; cases h
          · intro h; cases h
          · intro d h; cases h
        · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
          · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3⟩,
              fun k hk1 hk2 => by
                obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
                exact ⟨fun h => h1 h, fun h => h2 h,
                  fun d h => h3 d h⟩⟩
          · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

end Gabbro.Core.AB
