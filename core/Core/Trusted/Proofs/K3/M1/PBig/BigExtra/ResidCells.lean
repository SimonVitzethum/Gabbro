module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidHist

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- The cell at one address at the end of a run: either an allocation
    covering the address created the live cell, or the cell was already
    there with the same generation and no step of the run freed, quarantined
    or revoked it or crashed. -/
theorem cells_history : ∀ (rs : Run) (s0 : State) (loc : Nat) (cell : Cell),
    (∀ t, t < rs.length → ∀ c base size label kind pu d lay ex shp,
      rs[t]? = some (.alloc c base size label kind pu d lay ex shp) → 0 < size) →
    (s0.after rs).cells loc = some cell → cell.state = .live →
    (∃ t, t < rs.length ∧ ∃ c base size label kind pu d lay ex shp,
      rs[t]? = some (.alloc c base size label kind pu d lay ex shp) ∧
      base ≤ loc ∧ loc < base + size) ∨
    (∃ cell0, s0.cells loc = some cell0 ∧ cell0.gen = cell.gen ∧
      cell0.state = .live ∧
      (∀ t, t < rs.length → ∀ c cap d shp, rs[t]? ≠ some (.free c cap d shp) ∨
        cap.loc ≠ loc) ∧
      (∀ t, t < rs.length → ∀ c cap, rs[t]? ≠ some (.quarantine c cap) ∨
        cap.loc ≠ loc) ∧
      (∀ t, t < rs.length → ∀ c cap, rs[t]? ≠ some (.revoke c cap) ∨
        cap.loc ≠ loc) ∧
      (∀ t, t < rs.length → rs[t]? ≠ some .crash)) := by
  intro rs
  induction rs with
  | nil =>
    intro s0 loc cell _ hcell hlive
    refine Or.inr ⟨cell, hcell, rfl, hlive, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simp only [List.length_nil] at ht
      omega
    · intro t ht
      simp only [List.length_nil] at ht
      omega
    · intro t ht
      simp only [List.length_nil] at ht
      omega
    · intro t ht
      simp only [List.length_nil] at ht
      omega
  | cons r rs ih =>
    intro s0 loc cell hsize hcell hlive
    have hafter : s0.after (r :: rs) = (Step.apply s0 r).after rs := rfl
    rw [hafter] at hcell
    have hsize' : ∀ t, t < rs.length → ∀ c base size label kind pu d lay ex shp,
        rs[t]? = some (.alloc c base size label kind pu d lay ex shp) → 0 < size := by
      intro t ht c base size label kind pu d lay ex shp ht'
      exact hsize (t + 1) (by simp only [List.length_cons]; omega) c base size label kind pu d lay ex shp (by
        simp only [List.getElem?_cons_succ]
        exact ht')
    by_cases hcrash : r = .crash
    · subst hcrash
      rcases ih (Step.apply s0 .crash) loc cell hsize' hcell hlive with
        ⟨t, htlen, c, base, size, label, kind, pu, d, lay, ex, shp, htstep, hcov1, hcov2⟩ |
        ⟨cell0, hcell0, hgen0, hlive0, -, -, -, -⟩
      · exact Or.inl ⟨t + 1, by simp only [List.length_cons]; omega, c, base, size, label, kind,
          pu, d, lay, ex, shp, by
          simp only [List.getElem?_cons_succ]
          exact htstep, hcov1, hcov2⟩
      · have hcc : (Step.apply s0 .crash).cells =
            fun l => (s0.cells l).map fun (cell1 : Cell) => { cell1 with state := .freed } := rfl
        rw [hcc] at hcell0
        simp only [] at hcell0
        cases hcb : s0.cells loc with
        | none =>
          rw [hcb] at hcell0
          cases hcell0
        | some c0 =>
          rw [hcb] at hcell0
          simp only [Option.map_some, Option.some.injEq] at hcell0
          subst hcell0
          rw [hcb] at hlive0
          cases hlive0
    · by_cases halloc : ∃ c base size label kind pu d lay ex shp,
          r = .alloc c base size label kind pu d lay ex shp
      · obtain ⟨c, base, size, label, kind, pu, d, lay, ex, shp, rfl⟩ := halloc
        have hsz : 0 < size := hsize 0 (by simp only [List.length_cons]; omega) c base size
          label kind pu d lay ex shp (by simp only [List.getElem?_cons_zero])
        by_cases hbase : base = loc
        · subst hbase
          exact Or.inl ⟨0, by simp only [List.length_cons]; omega, c, base, size, label, kind, pu,
            d, lay, ex, shp, by simp only [List.getElem?_cons_zero], Nat.le_refl _, by omega⟩
        · have hcell1 : (Step.apply s0 (.alloc c base size label kind pu d lay ex shp)).cells loc =
              s0.cells loc := by
            have hcc : (Step.apply s0 (.alloc c base size label kind pu d lay ex shp)).cells =
                upd s0.cells base (some
                  { size := size, owner := s0.dom c,
                    gen := (s0.cells base).elim 0 fun cell1 => cell1.gen + 1,
                    label := label, kind := kind, purpose := pu, state := .live,
                    layout := lay, exec := ex }) := rfl
            rw [hcc, updAtOther _ _ (Ne.symm hbase)]
          rcases ih (Step.apply s0 (.alloc c base size label kind pu d lay ex shp)) loc cell
            hsize' hcell hlive with
            ⟨t, htlen, c', base', size', label', kind', pu', d', lay', ex', shp', htstep, hcov1, hcov2⟩ |
            ⟨cell0, hcell0, hgen0, hlive0, hfree0, hquar0, hrev0, hcrash0⟩
          · exact Or.inl ⟨t + 1, by simp only [List.length_cons]; omega, c', base', size', label',
              kind', pu', d', lay', ex', shp', by
              simp only [List.getElem?_cons_succ]
              exact htstep, hcov1, hcov2⟩
          · refine Or.inr ⟨cell0, ?_, hgen0, hlive0, ?_, ?_, ?_, ?_⟩
            · rw [← hcell1]
              exact hcell0
            · intro t ht c' cap d' shp'
              cases t with
              | zero =>
                left
                intro heq
                simp only [List.getElem?_cons_zero] at heq
                cases heq
              | succ t' =>
                simp only [List.getElem?_cons_succ]
                exact hfree0 t' (by simp only [List.length_cons] at ht; omega) c' cap d' shp'
            · intro t ht c' cap
              cases t with
              | zero =>
                left
                intro heq
                simp only [List.getElem?_cons_zero] at heq
                cases heq
              | succ t' =>
                simp only [List.getElem?_cons_succ]
                exact hquar0 t' (by simp only [List.length_cons] at ht; omega) c' cap
            · intro t ht c' cap
              cases t with
              | zero =>
                left
                intro heq
                simp only [List.getElem?_cons_zero] at heq
                cases heq
              | succ t' =>
                simp only [List.getElem?_cons_succ]
                exact hrev0 t' (by simp only [List.length_cons] at ht; omega) c' cap
            · intro t ht
              cases t with
              | zero =>
                intro heq
                simp only [List.getElem?_cons_zero] at heq
                cases heq
              | succ t' =>
                simp only [List.getElem?_cons_succ]
                exact hcrash0 t' (by simp only [List.length_cons] at ht; omega)
      · by_cases hfreef : ∃ c cap d shp, r = .free c cap d shp
        · obtain ⟨c, cap, d, shp, rfl⟩ := hfreef
          by_cases hloc : cap.loc = loc
          · subst hloc
            have hcc : (Step.apply s0 (.free c cap d shp)).cells =
                upd s0.cells cap.loc
                  ((s0.cells cap.loc).map fun (cell1 : Cell) =>
                    { cell1 with state := .freed }) := rfl
            rcases ih (Step.apply s0 (.free c cap d shp)) cap.loc cell hsize' hcell hlive with
              ⟨t, htlen, c', base', size', label', kind', pu', d', lay', ex', shp', htstep, hcov1, hcov2⟩ |
              ⟨cell0, hcell0, hgen0, hlive0, -, -, -, -⟩
            · exact Or.inl ⟨t + 1, by simp only [List.length_cons]; omega, c', base', size',
                label', kind', pu', d', lay', ex', shp', by
                simp only [List.getElem?_cons_succ]
                exact htstep, hcov1, hcov2⟩
            · rw [hcc, updAtSelf] at hcell0
              cases hcb : s0.cells cap.loc with
              | none =>
                rw [hcb] at hcell0
                cases hcell0
              | some c0 =>
                rw [hcb] at hcell0
                simp only [Option.map_some, Option.some.injEq] at hcell0
                subst hcell0
                cases hlive0
          · have hcell1 : (Step.apply s0 (.free c cap d shp)).cells loc = s0.cells loc := by
              have hcc : (Step.apply s0 (.free c cap d shp)).cells =
                  upd s0.cells cap.loc
                    ((s0.cells cap.loc).map fun (cell1 : Cell) =>
                      { cell1 with state := .freed }) := rfl
              rw [hcc, updAtOther _ _ (Ne.symm hloc)]
            rcases ih (Step.apply s0 (.free c cap d shp)) loc cell hsize' hcell hlive with
              ⟨t, htlen, c', base', size', label', kind', pu', d', lay', ex', shp', htstep, hcov1, hcov2⟩ |
              ⟨cell0, hcell0, hgen0, hlive0, hfree0, hquar0, hrev0, hcrash0⟩
            · exact Or.inl ⟨t + 1, by simp only [List.length_cons]; omega, c', base', size',
                label', kind', pu', d', lay', ex', shp', by
                simp only [List.getElem?_cons_succ]
                exact htstep, hcov1, hcov2⟩
            · refine Or.inr ⟨cell0, ?_, hgen0, hlive0, ?_, ?_, ?_, ?_⟩
              · rw [← hcell1]
                exact hcell0
              · intro t ht c' cap' d' shp'
                cases t with
                | zero =>
                  by_cases heq : (Step.free c cap d shp :: rs)[0]? = some (.free c' cap' d' shp')
                  · right
                    simp only [List.getElem?_cons_zero, Option.some.injEq, Step.free.injEq] at heq
                    intro hloc2
                    apply hloc
                    rw [← hloc2]
                    exact congrArg Cap.loc heq.2.1
                  · left
                    simp only [List.getElem?_cons_zero] at heq ⊢
                    exact heq
                | succ t' =>
                  simp only [List.getElem?_cons_succ]
                  exact hfree0 t' (by simp only [List.length_cons] at ht; omega) c' cap' d' shp'
              · intro t ht c' cap'
                cases t with
                | zero =>
                  by_cases heq : (Step.free c cap d shp :: rs)[0]? = some (.quarantine c' cap')
                  · simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at heq
                  · left
                    simp only [List.getElem?_cons_zero] at heq ⊢
                    exact heq
                | succ t' =>
                  simp only [List.getElem?_cons_succ]
                  exact hquar0 t' (by simp only [List.length_cons] at ht; omega) c' cap'
              · intro t ht c' cap'
                cases t with
                | zero =>
                  by_cases heq : (Step.free c cap d shp :: rs)[0]? = some (.revoke c' cap')
                  · simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at heq
                  · left
                    simp only [List.getElem?_cons_zero] at heq ⊢
                    exact heq
                | succ t' =>
                  simp only [List.getElem?_cons_succ]
                  exact hrev0 t' (by simp only [List.length_cons] at ht; omega) c' cap'
              · intro t ht
                cases t with
                | zero =>
                  intro heq
                  simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at heq
                | succ t' =>
                  simp only [List.getElem?_cons_succ]
                  exact hcrash0 t' (by simp only [List.length_cons] at ht; omega)
        · by_cases hquarf : ∃ c cap, r = .quarantine c cap
          · obtain ⟨c, cap, rfl⟩ := hquarf
            by_cases hloc : cap.loc = loc
            · subst hloc
              have hcc : (Step.apply s0 (.quarantine c cap)).cells =
                    upd s0.cells cap.loc
                      ((s0.cells cap.loc).map fun (cell1 : Cell) =>
                        { cell1 with state := .quarantined }) := rfl
              rcases ih (Step.apply s0 (.quarantine c cap)) cap.loc cell hsize' hcell hlive with
                ⟨t, htlen, c', base', size', label', kind', pu', d', lay', ex', shp', htstep, hcov1, hcov2⟩ |
                ⟨cell0, hcell0, hgen0, hlive0, -, -, -, -⟩
              · exact Or.inl ⟨t + 1, by simp only [List.length_cons]; omega, c', base', size',
                    label', kind', pu', d', lay', ex', shp', by
                    simp only [List.getElem?_cons_succ]
                    exact htstep, hcov1, hcov2⟩
              · rw [hcc, updAtSelf] at hcell0
                cases hcb : s0.cells cap.loc with
                | none =>
                    rw [hcb] at hcell0
                    cases hcell0
                | some c0 =>
                    rw [hcb] at hcell0
                    simp only [Option.map_some, Option.some.injEq] at hcell0
                    subst hcell0
                    cases hlive0
            · have hcell1 : (Step.apply s0 (.quarantine c cap)).cells loc =
                    s0.cells loc := by
                have hcc : (Step.apply s0 (.quarantine c cap)).cells =
                      upd s0.cells cap.loc
                        ((s0.cells cap.loc).map fun (cell1 : Cell) =>
                          { cell1 with state := .quarantined }) := rfl
                rw [hcc, updAtOther _ _ (Ne.symm hloc)]
              rcases ih (Step.apply s0 (.quarantine c cap)) loc cell hsize' hcell hlive with
                ⟨t, htlen, c', base', size', label', kind', pu', d', lay', ex', shp', htstep, hcov1, hcov2⟩ |
                ⟨cell0, hcell0, hgen0, hlive0, hfree0, hquar0, hrev0, hcrash0⟩
              · exact Or.inl ⟨t + 1, by simp only [List.length_cons]; omega, c', base', size',
                    label', kind', pu', d', lay', ex', shp', by
                    simp only [List.getElem?_cons_succ]
                    exact htstep, hcov1, hcov2⟩
              · refine Or.inr ⟨cell0, ?_, hgen0, hlive0, ?_, ?_, ?_, ?_⟩
                · rw [← hcell1]
                    exact hcell0
                · intro t ht c' cap' d' shp'
                  cases t with
                  | zero =>
                    by_cases heq : (Step.quarantine c cap :: rs)[0]? = some (.free c' cap' d' shp')
                    · simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at heq
                    · left
                      simp only [List.getElem?_cons_zero] at heq ⊢
                      exact heq
                  | succ t' =>
                    simp only [List.getElem?_cons_succ]
                    exact hfree0 t' (by simp only [List.length_cons] at ht; omega) c' cap' d' shp'
                · intro t ht c' cap'
                  cases t with
                  | zero =>
                    by_cases heq : (Step.quarantine c cap :: rs)[0]? = some (.quarantine c' cap')
                    · right
                      simp only [List.getElem?_cons_zero, Option.some.injEq, Step.quarantine.injEq] at heq
                      intro hloc2
                      apply hloc
                      rw [← hloc2]
                      exact congrArg Cap.loc heq.2
                    · left
                      simp only [List.getElem?_cons_zero] at heq ⊢
                      exact heq
                  | succ t' =>
                    simp only [List.getElem?_cons_succ]
                    exact hquar0 t' (by simp only [List.length_cons] at ht; omega) c' cap'
                · intro t ht c' cap'
                  cases t with
                  | zero =>
                    by_cases heq : (Step.quarantine c cap :: rs)[0]? = some (.revoke c' cap')
                    · simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at heq
                    · left
                      simp only [List.getElem?_cons_zero] at heq ⊢
                      exact heq
                  | succ t' =>
                    simp only [List.getElem?_cons_succ]
                    exact hrev0 t' (by simp only [List.length_cons] at ht; omega) c' cap'
                · intro t ht
                  cases t with
                  | zero =>
                    intro heq
                    simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at heq
                  | succ t' =>
                    simp only [List.getElem?_cons_succ]
                    exact hcrash0 t' (by simp only [List.length_cons] at ht; omega)
          · by_cases hrevf : ∃ c cap, r = .revoke c cap
            · obtain ⟨c, cap, rfl⟩ := hrevf
              by_cases hloc : cap.loc = loc
              · subst hloc
                have hcc : (Step.apply s0 (.revoke c cap)).cells =
                    upd s0.cells cap.loc
                      ((s0.cells cap.loc).map fun (cell1 : Cell) =>
                        { cell1 with state := .quarantined }) := rfl
                rcases ih (Step.apply s0 (.revoke c cap)) cap.loc cell hsize' hcell hlive with
                  ⟨t, htlen, c', base', size', label', kind', pu', d', lay', ex', shp', htstep, hcov1, hcov2⟩ |
                  ⟨cell0, hcell0, hgen0, hlive0, -, -, -, -⟩
                · exact Or.inl ⟨t + 1, by simp only [List.length_cons]; omega, c', base', size',
                    label', kind', pu', d', lay', ex', shp', by
                    simp only [List.getElem?_cons_succ]
                    exact htstep, hcov1, hcov2⟩
                · rw [hcc, updAtSelf] at hcell0
                  cases hcb : s0.cells cap.loc with
                  | none =>
                    rw [hcb] at hcell0
                    cases hcell0
                  | some c0 =>
                    rw [hcb] at hcell0
                    simp only [Option.map_some, Option.some.injEq] at hcell0
                    subst hcell0
                    cases hlive0
              · have hcell1 : (Step.apply s0 (.revoke c cap)).cells loc =
                    s0.cells loc := by
                  have hcc : (Step.apply s0 (.revoke c cap)).cells =
                      upd s0.cells cap.loc
                        ((s0.cells cap.loc).map fun (cell1 : Cell) =>
                          { cell1 with state := .quarantined }) := rfl
                  rw [hcc, updAtOther _ _ (Ne.symm hloc)]
                rcases ih (Step.apply s0 (.revoke c cap)) loc cell hsize' hcell hlive with
                  ⟨t, htlen, c', base', size', label', kind', pu', d', lay', ex', shp', htstep, hcov1, hcov2⟩ |
                  ⟨cell0, hcell0, hgen0, hlive0, hfree0, hquar0, hrev0, hcrash0⟩
                · exact Or.inl ⟨t + 1, by simp only [List.length_cons]; omega, c', base', size',
                    label', kind', pu', d', lay', ex', shp', by
                    simp only [List.getElem?_cons_succ]
                    exact htstep, hcov1, hcov2⟩
                · refine Or.inr ⟨cell0, ?_, hgen0, hlive0, ?_, ?_, ?_, ?_⟩
                  · rw [← hcell1]
                    exact hcell0
                  · intro t ht c' cap' d' shp'
                    cases t with
                    | zero =>
                      by_cases heq : (Step.revoke c cap :: rs)[0]? = some (.free c' cap' d' shp')
                      · simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at heq
                      · left
                        simp only [List.getElem?_cons_zero] at heq ⊢
                        exact heq
                    | succ t' =>
                      simp only [List.getElem?_cons_succ]
                      exact hfree0 t' (by simp only [List.length_cons] at ht; omega) c' cap' d' shp'
                  · intro t ht c' cap'
                    cases t with
                    | zero =>
                      by_cases heq : (Step.revoke c cap :: rs)[0]? = some (.quarantine c' cap')
                      · simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at heq
                      · left
                        simp only [List.getElem?_cons_zero] at heq ⊢
                        exact heq
                    | succ t' =>
                      simp only [List.getElem?_cons_succ]
                      exact hquar0 t' (by simp only [List.length_cons] at ht; omega) c' cap'
                  · intro t ht c' cap'
                    cases t with
                    | zero =>
                      by_cases heq : (Step.revoke c cap :: rs)[0]? = some (.revoke c' cap')
                      · right
                        simp only [List.getElem?_cons_zero, Option.some.injEq, Step.revoke.injEq] at heq
                        intro hloc2
                        apply hloc
                        rw [← hloc2]
                        exact congrArg Cap.loc heq.2
                      · left
                        simp only [List.getElem?_cons_zero] at heq ⊢
                        exact heq
                    | succ t' =>
                      simp only [List.getElem?_cons_succ]
                      exact hrev0 t' (by simp only [List.length_cons] at ht; omega) c' cap'
                  · intro t ht
                    cases t with
                    | zero =>
                      intro heq
                      simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at heq
                    | succ t' =>
                      simp only [List.getElem?_cons_succ]
                      exact hcrash0 t' (by simp only [List.length_cons] at ht; omega)
            · have hcell1 : (Step.apply s0 r).cells loc = s0.cells loc := by
                cases r <;>
                  first
                    | rfl
                    | exact absurd rfl hcrash
                    | exact absurd ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ halloc
                    | exact absurd ⟨_, _, _, _, rfl⟩ hfreef
                    | exact absurd ⟨_, _, rfl⟩ hquarf
                    | exact absurd ⟨_, _, rfl⟩ hrevf
              rcases ih (Step.apply s0 r) loc cell hsize' hcell hlive with
                ⟨t, htlen, c', base', size', label', kind', pu', d', lay', ex', shp', htstep, hcov1, hcov2⟩ |
                ⟨cell0, hcell0, hgen0, hlive0, hfree0, hquar0, hrev0, hcrash0⟩
              · exact Or.inl ⟨t + 1, by simp only [List.length_cons]; omega, c', base', size',
                  label', kind', pu', d', lay', ex', shp', by
                  simp only [List.getElem?_cons_succ]
                  exact htstep, hcov1, hcov2⟩
              · refine Or.inr ⟨cell0, ?_, hgen0, hlive0, ?_, ?_, ?_, ?_⟩
                · rw [← hcell1]
                  exact hcell0
                · intro t ht c' cap' d' shp'
                  cases t with
                  | zero =>
                    left
                    intro heq
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at heq
                    exact hfreef ⟨c', cap', d', shp', heq⟩
                  | succ t' =>
                    simp only [List.getElem?_cons_succ]
                    exact hfree0 t' (by simp only [List.length_cons] at ht; omega) c' cap' d' shp'
                · intro t ht c' cap'
                  cases t with
                  | zero =>
                    left
                    intro heq
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at heq
                    exact hquarf ⟨c', cap', heq⟩
                  | succ t' =>
                    simp only [List.getElem?_cons_succ]
                    exact hquar0 t' (by simp only [List.length_cons] at ht; omega) c' cap'
                · intro t ht c' cap'
                  cases t with
                  | zero =>
                    left
                    intro heq
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at heq
                    exact hrevf ⟨c', cap', heq⟩
                  | succ t' =>
                    simp only [List.getElem?_cons_succ]
                    exact hrev0 t' (by simp only [List.length_cons] at ht; omega) c' cap'
                · intro t ht
                  cases t with
                  | zero =>
                    intro heq
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at heq
                    exact hcrash heq
                  | succ t' =>
                    simp only [List.getElem?_cons_succ]
                    exact hcrash0 t' (by simp only [List.length_cons] at ht; omega)

end Gabbro.Core.Goal.M1
