module

public import Core.Trusted.Proofs.AB.Sim.FreshFree
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAlloc
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAccess
public import Core.Trusted.Proofs.AB.Sim.FreshFreeRestA

/-!
  Appended-step cases of the fresh-content/pending agreement (`freshFree_iff`), split
  one step constructor per lemma so each proof stays within its heartbeat budget.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {ua : Nat → Nat}

/-- Appended-step case of `freshFree_iff`: crash. -/
theorem freshFree_append_crash {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur (ua0 := ua)).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur ua ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.crash)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)]) domB dur (ua0 := ua)).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.crash)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)]) domB dur (ua0 := ua)).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.crash))
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append_other (fun _ _ _ _ h => by cases h) herase, pending_append]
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
    · rintro (⟨-, -, -, -, -, -, -, -, -, hne, -, -⟩ | ⟨hh, ee, heq, -, -⟩)
      · exact absurd rfl hne
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

/-- Appended-step case of `freshFree_iff`: resetDev. -/
theorem freshFree_append_resetDev {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {d : Ctx}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur (ua0 := ua)).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (hvis : VisInv ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run))
    (herase : EraseCreatedBound dur ua ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.resetDev d)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)]) domB dur (ua0 := ua)).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.resetDev d)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)]) domB dur (ua0 := ua)).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.resetDev d))
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append_other (fun _ _ _ _ h => by cases h) herase, pending_append]
  constructor
  ·
    have hupd : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.resetDev d)]) domB dur (ua0 := ua)).Updates (readRun (State.empty dom dur) [] run).length l ↔
        resetZeroes (readRun (State.empty dom dur) [] run) d l (readRun (State.empty dom dur) [] run).length = true := by
      unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults
      constructor
      · intro hU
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
    · rintro (⟨-, -, -, -, -, -, -, -, -, -, hne, -⟩ | ⟨hh, ee, heq, -, -⟩)
      · exact absurd rfl (hne d)
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq


end Gabbro.Core.AB
