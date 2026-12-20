module

public import Core.Trusted.Proofs.AB.Sim.FreshFree
/-!
  Appended-step cases of the fresh-content/pending agreement (`freshFree_iff`), split
  one step constructor per lemma so each proof stays within its heartbeat budget.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Appended-step case of `freshFree_iff`: alloc. -/
theorem freshFree_append_alloc {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {c : Ctx} {base size : Nat} {label : Label} {kind : Kind} {purpose dstep : Nat} {layout : Nat → Option (Nat × Nat)} {exec : Bool} {shp : Label}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (hvis : VisInv ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run))
    (hcov : CovInv (readRun (State.empty dom dur) [] run))
    (hdurS : ((State.empty dom dur).after run).durRegion = dur)
    (herase : EraseCreatedBound dur ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.alloc c base size label kind purpose dstep layout exec shp)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.alloc c base size label kind purpose dstep layout exec shp)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.alloc c base size label kind purpose dstep layout exec shp)]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.alloc c base size label kind purpose dstep layout exec shp)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.alloc c base size label kind purpose dstep layout exec shp)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.alloc c base size label kind purpose dstep layout exec shp)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.alloc c base size label kind purpose dstep layout exec shp)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.alloc c base size label kind purpose dstep layout exec shp)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.alloc c base size label kind purpose dstep layout exec shp)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.alloc c base size label kind purpose dstep layout exec shp))
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [freshIn_append herase, pending_append]
  constructor
  ·
    have hevlen'' : (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.alloc c base size label kind purpose dstep layout exec shp)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
        some (.alloc c base size (Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1)) (((State.empty dom dur).after run).dom c) label
          (toCellKind kind exec) purpose dstep layout shp) := hevlen
    have hkeepsiff : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.alloc c base size label kind purpose dstep layout exec shp)]) domB dur).KeepsAt
          (readRun (State.empty dom dur) [] run).length ↔
        ((State.empty dom dur).after run).keeps c base size label kind exec = true := by
      rw [keepsAt_iff (R := readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.alloc c base size label kind purpose dstep layout exec shp)])
        (evs := readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.alloc c base size label kind purpose dstep layout exec shp)]) (fun i _ => rfl) (by simp)]
      exact keepsIn_last_iff_keeps hvis hdurS (Or.inl (Option.some.inj (hevlen.symm.trans hevlen''))) rfl
    have hupd : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.alloc c base size label kind purpose dstep layout exec shp)]) domB dur).Updates
          (readRun (State.empty dom dur) [] run).length l ↔
        ¬ ((State.empty dom dur).after run).keeps c base size label kind exec = true ∧
          base ≤ l ∧ l < base + size := by
      unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults
      simp only [hevlen'', reduceCtorEq, or_false, false_or, exists_false, Execution.FreshAt, Execution.ResetsAt]
      constructor
      · intro hU
        rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh, ee, hev', -, -, -, -, -⟩ |
          ⟨l', vv, hev', -⟩) |
          (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', hb1, hb2, hnk⟩ |
           ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
        · simp at hev'
        · simp at hev'
        · simp at hev'
        · obtain ⟨rfl, rfl, rfl, -, -, -, -, -, -, -, -⟩ := Option.some.inj hev'
          exact ⟨fun hk => hnk (hkeepsiff.mpr hk), hb1, hb2⟩
        · simp at hev'
        · simp at hF
        · simp at hR
        · simp at hfv
      · rintro ⟨hkeep, hb1, hb2⟩
        exact Or.inr (Or.inl (Or.inl ⟨c, base, size, Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1), ((State.empty dom dur).after run).dom c, label,
          (toCellKind kind exec), purpose, dstep, layout, shp, rfl, hb1, hb2,
          fun hk => hkeep (hkeepsiff.mp hk)⟩))
    by_cases hkeep : ((State.empty dom dur).after run).keeps c base size label kind exec = true
    · simp only [Step.apply, hkeep, ↓reduceIte, List.mem_filter, ih1]
      constructor
      · intro hold
        obtain ⟨u, hF, hu, -, -⟩ := hold.1
        refine ⟨u, hF, by omega, ?_, ?_⟩
        · intro k hk1 hk2
          exact ⟨fun hc => by simp only [readStep, reduceCtorEq] at hc,
            fun hw => by simp only [readStep, reduceCtorEq] at hw⟩
        · intro w hw1 hw2
          refine ⟨?_, ?_, ?_⟩
          · intro l' heq'
            exact (hold.1.2.2 w hw1 hw2).1 (by
              show (readRun (State.empty dom dur) [] run)[w]? = some (.drainDev l')
              rw [← hpt w (by omega)]
              exact heq')
          · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
            simp only [readStep, reduceCtorEq] at heq
          · intro l' heq' hl' w' hh' ee' hev'' hw' hloc' hwlt
            obtain ⟨k, hk1, hk2, hk3⟩ := (hold.1.2.2 w hw1 hw2).2.2 l'
              (by show (readRun (State.empty dom dur) [] run)[w]? = some (.drainDev l');
                  rw [← hpt w (by omega)]; exact heq') hl' w' hh' ee'
              (by show (readRun (State.empty dom dur) [] run)[w']? = some (.devWrite hh' ee');
                  rw [← hpt w' (by omega)]; exact hev'') hw' hloc' hwlt
            refine ⟨k, hk1, hk2, ?_⟩
            rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩
            · exact Or.inl (by rw [hpt k (by omega)]; exact hk3)
            · exact Or.inr (Or.inl (by rw [hpt k (by omega)]; exact hk3))
            · exact Or.inr (Or.inr ⟨d, by rw [hpt k (by omega)]; exact hk3⟩)
      · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
          d', ly', shp', content', heq, -, -, -⟩)
        · refine ⟨holdF, ?_⟩
          simp only [Bool.true_or, eq_self_iff_true]
        · simp only [readStep, reduceCtorEq] at heq
    · have hkf : ((State.empty dom dur).after run).keeps c base size label kind exec = false := by
        cases hk : ((State.empty dom dur).after run).keeps c base size label kind exec with
        | false => rfl
        | true => exact absurd hk hkeep
      simp only [Step.apply, hkf, List.mem_filter, ih1, hupd, readStep, hevlen'', reduceCtorEq,
        Execution.FreshAt]
      constructor
      · intro hold
        obtain ⟨hold1, hold2⟩ := hold
        simp only [Bool.false_or] at hold2
        have hncov : ¬ (base ≤ l ∧ l < base + size) := by
          intro hcov
          rw [decide_eq_true hcov] at hold2
          simp only [Bool.not_true, Bool.false_eq_true] at hold2
        obtain ⟨u, hF, hu, -, -⟩ := hold1
        refine ⟨u, hF, by omega, ?_, ?_⟩
        · intro k hk1 hk2
          exact ⟨fun hc => by simp only [readStep, reduceCtorEq] at hc,
            fun hw => by simp only [readStep, reduceCtorEq] at hw⟩
        · intro w hw1 hw2
          refine ⟨?_, ?_, ?_⟩
          · intro l' heq'
            exact (hold1.2.2 w hw1 hw2).1 (by
              show (readRun (State.empty dom dur) [] run)[w]? = some (.drainDev l')
              rw [← hpt w (by omega)]
              exact heq')
          · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
            simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
          · intro l' heq' hl' w' hh' ee' hev'' hw' hloc' hwlt
            obtain ⟨k, hk1, hk2, hk3⟩ := (hold1.2.2 w hw1 hw2).2.2 l'
              (by show (readRun (State.empty dom dur) [] run)[w]? = some (.drainDev l');
                  rw [← hpt w (by omega)]; exact heq') hl' w' hh' ee'
              (by show (readRun (State.empty dom dur) [] run)[w']? = some (.devWrite hh' ee');
                  rw [← hpt w' (by omega)]; exact hev'') hw' hloc' hwlt
            refine ⟨k, hk1, hk2, ?_⟩
            rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩
            · exact Or.inl (by rw [hpt k (by omega)]; exact hk3)
            · exact Or.inr (Or.inl (by rw [hpt k (by omega)]; exact hk3))
            · exact Or.inr (Or.inr ⟨d, by rw [hpt k (by omega)]; exact hk3⟩)
      · rintro (⟨holdF, -, hcl1, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
          d', ly', shp', content', heq, -, -, -⟩)
        · refine ⟨holdF, ?_⟩
          by_cases hcov : base ≤ l ∧ l < base + size
          · exfalso
            exact hcl1 (fun l' hl' => by simp only [readStep, Option.some.injEq, reduceCtorEq] at hl') (hupd.mpr ⟨hkeep, hcov.1, hcov.2⟩)
          · simp only [decide_eq_false hcov, Bool.false_or, Bool.not_false, eq_self_iff_true]
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
  ·
    simp only [Step.apply, PendingAt, readStep, hevlen, reduceCtorEq, hpt]
    constructor
    · intro h
      obtain ⟨w', hw', hdev, hclearx⟩ := ih2.mp h
      refine Or.inl ⟨⟨w', by omega, ?_, ?_⟩, by simp [readStep], by simp [readStep], by intro d; simp [readStep]⟩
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
    · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3⟩,
          fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h,
              fun d h => h3 d h⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

/-- Appended-step case of `freshFree_iff`: allocFresh. -/
theorem freshFree_append_allocFresh {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {c : Ctx} {base size : Nat} {label : Label} {kind : Kind} {purpose dstep : Nat} {layout : Nat → Option (Nat × Nat)} {exec : Bool} {shp : Label} {content : Loc → Nat}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (hvis : VisInv ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run))
    (hcov : CovInv (readRun (State.empty dom dur) [] run))
    (hdurS : ((State.empty dom dur).after run).durRegion = dur)
    (herase : EraseCreatedBound dur ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.allocFresh c base size label kind purpose dstep layout exec shp content)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.allocFresh c base size label kind purpose dstep layout exec shp content)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.allocFresh c base size label kind purpose dstep layout exec shp content)]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.allocFresh c base size label kind purpose dstep layout exec shp content)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.allocFresh c base size label kind purpose dstep layout exec shp content)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.allocFresh c base size label kind purpose dstep layout exec shp content)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.allocFresh c base size label kind purpose dstep layout exec shp content)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.allocFresh c base size label kind purpose dstep layout exec shp content)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.allocFresh c base size label kind purpose dstep layout exec shp content)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.allocFresh c base size label kind purpose dstep layout exec shp content))
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [freshIn_append herase, pending_append]
  constructor
  ·
    have hevlen' : (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.allocFresh c base size label kind purpose dstep layout exec shp content)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
        some (.allocFresh c base size (Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1)) (((State.empty dom dur).after run).dom c) label
          (toCellKind kind exec) purpose dstep layout shp content) := hevlen
    have hkeepsiff : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.allocFresh c base size label kind purpose dstep layout exec shp content)]) domB dur).KeepsAt
          (readRun (State.empty dom dur) [] run).length ↔
        ((State.empty dom dur).after run).keeps c base size label kind exec = true := by
      rw [keepsAt_iff (R := readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.allocFresh c base size label kind purpose dstep layout exec shp content)])
        (evs := readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.allocFresh c base size label kind purpose dstep layout exec shp content)]) (fun i _ => rfl) (by simp)]
      exact keepsIn_last_iff_keeps hvis hdurS (Or.inr ⟨content, Option.some.inj (hevlen.symm.trans hevlen')⟩) rfl
    by_cases hkeep : ((State.empty dom dur).after run).keeps c base size label kind exec = true
    · simp only [Step.apply, hkeep, ↓reduceIte, List.mem_filter, ih1, readStep, hevlen', reduceCtorEq,
        Execution.Updates, Execution.WritesAt, Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt,
        Execution.Faults, hkeepsiff]
      constructor
      · intro hold
        refine Or.inl ⟨hold.1, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_, ?_, ?_⟩
        · intro _ hU
          rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩) |
            (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
             ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
          · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', hb1, hb2, hnk⟩ := hF
            exact hnk (hkeepsiff.mpr hkeep)
          · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
            exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen'.symm.trans hfv) (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, hb1, hb2⟩
          obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -, -⟩ := heq
          obtain ⟨hold1, hold2⟩ := hold
          exact absurd (show base ≤ l ∧ l < base + size from ⟨hb1, hb2⟩) (by
            intro hcov
            rw [decide_eq_true hcov] at hold2
            simp only [Bool.not_true, Bool.false_eq_true] at hold2)
        · intro l' heq' _ w' hh' ee' hev'' hw' hloc' hwlt
          exact heq'.elim
      · rintro (⟨holdF, -, hcl1, hcl2, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, hb1, hb2, hnk⟩)
        · refine ⟨holdF, ?_⟩
          by_cases hcov : base ≤ l ∧ l < base + size
          · exfalso
            exact hcl2 ⟨c, base, size, Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1), ((State.empty dom dur).after run).dom c, label,
              (toCellKind kind exec), purpose, dstep, layout, shp, content,
              Option.some.inj (hevlen.symm.trans hevlen'), hcov.1, hcov.2⟩
          · simp only [decide_eq_false hcov, hcov, decide_false, Bool.not_false, not_false_eq_true, eq_self_iff_true]
        · obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -⟩ := Eq.symm heq
          exact absurd hkeep (fun hk => hnk (hkeepsiff.mpr hk))
    · have hkf : ((State.empty dom dur).after run).keeps c base size label kind exec = false := by
        cases hk : ((State.empty dom dur).after run).keeps c base size label kind exec with
        | false => rfl
        | true => exact absurd hk hkeep
      have happly : (Step.apply ((State.empty dom dur).after run)
          (.allocFresh c base size label kind purpose dstep layout exec shp content)).freshFree =
          (List.range size).map (fun k => base + k) ++
            ((State.empty dom dur).after run).freshFree.filter (fun l => !decide (base ≤ l ∧ l < base + size)) := by
        simp only [Step.apply, hkf, ↓reduceIte] <;> rfl
      constructor
      · intro hold
        rw [happly] at hold
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filter] at hold
        rcases hold with ⟨k, hk1, hk2⟩ | ⟨hold1, hold2⟩
        · have hk2' : base + k = l := hk2
          exact Or.inr ⟨c, base, size, Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1), ((State.empty dom dur).after run).dom c, label,
            (toCellKind kind exec), purpose, dstep, layout, shp, content, rfl,
            by rw [← hk2']; exact Nat.le_add_right base k,
            by rw [← hk2']; exact Nat.add_lt_add_left hk1 base,
            fun hk => by have hkk := hkeepsiff.mp hk; rw [hkf] at hkk; cases hkk⟩
        · have hncov : ¬ (base ≤ l ∧ l < base + size) := by
            intro hcov
            rw [decide_eq_true hcov] at hold2
            simp only [Bool.not_true, Bool.false_eq_true] at hold2
          refine Or.inl ⟨ih1.mp hold1, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_, ?_, ?_⟩
          · intro _ hU
            simp only [Execution.Updates, Execution.WritesAt, Execution.Zeroes, Execution.FreshAt,
              Execution.ResetsAt, Execution.Faults, hevlen', reduceCtorEq, or_false, false_or] at hU
            rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩) |
              (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
               ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
            · simp at hev'
            · simp at hev'
            · simp at hev'
            · simp at hev'
            · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', hb1, hb2, -⟩ := hF
              obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -⟩ := Option.some.inj hev'
              exact hncov ⟨hb1, hb2⟩
            · simp at hR
            · simp at hfv
          · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, hb1, hb2⟩
            simp only [readStep] at heq
            obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -, -⟩ := heq
            exact hncov ⟨hb1, hb2⟩
          · intro l' heq' _ w' hh' ee' hev'' hw' hloc' hwlt
            simp only [readStep, reduceCtorEq] at heq'
      · have happly : (Step.apply ((State.empty dom dur).after run)
            (.allocFresh c base size label kind purpose dstep layout exec shp content)).freshFree =
            (List.range size).map (fun k => base + k) ++
              ((State.empty dom dur).after run).freshFree.filter (fun l => !decide (base ≤ l ∧ l < base + size)) := by
          simp only [Step.apply, hkf, ↓reduceIte] <;> rfl
        rintro (⟨holdF, -, hcl1, hcl2, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, hb1, hb2, hnk⟩)
        · rw [happly]
          simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filter]
          refine Or.inr ⟨ih1.mpr holdF, ?_⟩
          by_cases hcov : base ≤ l ∧ l < base + size
          · exfalso
            exact hcl1 (fun l' hl' => by simp only [readStep, Option.some.injEq, reduceCtorEq] at hl')
              (Or.inr (Or.inr (Or.inl ⟨c, base, size, Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1), ((State.empty dom dur).after run).dom c, label,
                (toCellKind kind exec), purpose, dstep, layout, shp, content, hevlen', hcov.1, hcov.2,
                fun hk => by have hkk := hkeepsiff.mp hk; rw [hkf] at hkk; cases hkk⟩)))
          · simp only [hcov, decide_false, Bool.not_false]
        · simp only [readStep] at heq
          obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -, -⟩ := heq
          rw [happly]
          simp only [List.mem_append, List.mem_map, List.mem_range]
          have hb1' : base ≤ l := hb1
          have hb2' : l < base + size := hb2
          refine Or.inl ⟨l - base, ?_, ?_⟩
          · show l - base < size
            exact Nat.sub_lt_left_of_lt_add hb1' hb2'
          · show base + (l - base) = l
            exact Nat.add_sub_cancel' hb1'

  ·
    simp only [Step.apply, PendingAt, readStep, hevlen, reduceCtorEq, hpt]
    constructor
    · intro h
      obtain ⟨w', hw', hdev, hclearx⟩ := ih2.mp h
      refine Or.inl ⟨⟨w', by omega, ?_, ?_⟩, by simp [readStep], by simp [readStep], by intro d; simp [readStep]⟩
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
    · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3⟩,
          fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h,
              fun d h => h3 d h⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

end Gabbro.Core.AB
