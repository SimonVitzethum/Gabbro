module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ExtraOkR3
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Guarantees

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  History lemmas over emitted runs at `p_big`: the marked list remembers the
  last requirement mark and nothing else (a crash clears it), the lock `0`
  state remembers the last acquisition until a release or a crash, and a
  cell's generation at one address remembers the allocations there. These
  are the run-global facts behind `PBigRunOkResid`.
-/

/-- A mark step appends its requirement to the marked list. -/
theorem marked_apply_mark {s : State} {c : Ctx} {p : Nat} :
    (Step.apply s (.mark c p)).marked = s.marked ++ [p] := rfl

/-- A crash clears the marked list. -/
theorem marked_apply_crash {s : State} :
    (Step.apply s .crash).marked = [] := rfl

/-- Any other step leaves the marked list unchanged. -/
theorem marked_apply_other {r : Step} {s : State}
    (hmark : ∀ c p, r ≠ .mark c p) (hcrash : r ≠ .crash) :
    (Step.apply s r).marked = s.marked := by
  cases r with
  | mark c p => exact absurd rfl (hmark c p)
  | crash => exact absurd rfl hcrash
  | _ => rfl

/-- The marked list at the end of a run: either the initial marks survive
    (no crash in the run), or a classified mark put the requirement there
    with no crash after it. -/
theorem marked_history : ∀ (rs : Run) (s0 : State),
    (∀ t, t < rs.length → ∀ c p, rs[t]? = some (.mark c p) → c = 0 ∧ p = 0) →
    0 ∈ (s0.after rs).marked →
    (0 ∈ s0.marked ∧ ∀ k, k < rs.length → rs[k]? ≠ some .crash) ∨
    (∃ t, t < rs.length ∧ rs[t]? = some (.mark 0 0) ∧
      ∀ k, t < k → k < rs.length → rs[k]? ≠ some .crash) := by
  intro rs
  induction rs with
  | nil =>
    intro s0 _ hmem
    exact Or.inl ⟨hmem, fun k hk => by simp only [List.length_nil] at hk; omega⟩
  | cons r rs ih =>
    intro s0 hclass hmem
    have hafter : s0.after (r :: rs) = (Step.apply s0 r).after rs := rfl
    rw [hafter] at hmem
    by_cases hcrash : r = .crash
    · subst hcrash
      have hclass' : ∀ t, t < rs.length → ∀ c p, rs[t]? = some (.mark c p) →
          c = 0 ∧ p = 0 := by
        intro t ht c p ht'
        exact hclass (t + 1) (by simp only [List.length_cons]; omega) c p (by
          simp only [List.getElem?_cons_succ]
          exact ht')
      rcases ih (Step.apply s0 .crash) hclass' hmem with ⟨hm0, -⟩ | ⟨t, htlen, htmark, htcrash⟩
      · rw [marked_apply_crash] at hm0
        cases hm0
      · exact Or.inr ⟨t + 1, by simp only [List.length_cons]; omega, by
          simp only [List.getElem?_cons_succ]
          exact htmark, by
          intro k hk1 hk2
          have hk' : rs[k - 1]? ≠ some .crash := by
            have hkk : k - 1 < rs.length := by
              have : k < rs.length + 1 := hk2
              omega
            exact htcrash (k - 1) (by omega) hkk
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simpa using hk'⟩
    · by_cases hmark : ∃ c p, r = .mark c p
      · obtain ⟨c, p, rfl⟩ := hmark
        have hcp : c = 0 ∧ p = 0 :=
          hclass 0 (by simp only [List.length_cons]; omega) c p
            (by simp only [List.getElem?_cons_zero])
        obtain ⟨rfl, rfl⟩ := hcp
        have hclass' : ∀ t, t < rs.length → ∀ c p, rs[t]? = some (.mark c p) →
            c = 0 ∧ p = 0 := by
          intro t ht c p ht'
          exact hclass (t + 1) (by simp only [List.length_cons]; omega) c p (by
            simp only [List.getElem?_cons_succ]
            exact ht')
        rw [marked_apply_mark] at hmem
        rcases ih (Step.apply s0 (.mark 0 0)) hclass' hmem with ⟨hm0, hnoc⟩ | ⟨t, htlen, htmark, htcrash⟩
        · exact Or.inr ⟨0, by simp, by simp, by
            intro k hk1 hk2
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp only [List.getElem?_cons_succ]
            exact hnoc k' (by simp only [List.length_cons] at hk2 ⊢; omega)⟩
        · exact Or.inr ⟨t + 1, by simp only [List.length_cons]; omega, by
            simp only [List.getElem?_cons_succ]
            exact htmark, by
            intro k hk1 hk2
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp only [List.getElem?_cons_succ]
            exact htcrash k' (by omega) (by simp only [List.length_cons] at hk2 ⊢; omega)⟩
      · have hmark' : ∀ c p, r ≠ .mark c p := by
          intro c p hcp
          exact hmark ⟨c, p, hcp⟩
        rw [marked_apply_other hmark' hcrash] at hmem
        have hclass' : ∀ t, t < rs.length → ∀ c p, rs[t]? = some (.mark c p) →
            c = 0 ∧ p = 0 := by
          intro t ht c p ht'
          exact hclass (t + 1) (by simp only [List.length_cons]; omega) c p (by
            simp only [List.getElem?_cons_succ]
            exact ht')
        rcases ih (Step.apply s0 r) hclass' hmem with ⟨hm0, hnoc⟩ | ⟨t, htlen, htmark, htcrash⟩
        · refine Or.inl ⟨hm0, ?_⟩
          intro k hk hkcrash
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero] at hkcrash
            exact hcrash hkcrash.symm
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hkcrash
            exact hnoc k' (by simp only [List.length_cons] at hk ⊢; omega) hkcrash
        · exact Or.inr ⟨t + 1, by simp only [List.length_cons]; omega, by
            simp only [List.getElem?_cons_succ]
            exact htmark, by
            intro k hk1 hk2
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp only [List.getElem?_cons_succ]
            exact htcrash k' (by omega) (by simp only [List.length_cons] at hk2 ⊢; omega)⟩

/-- A release step of lock `0` by context `0` clears lock `0` in the
    successor state only if held by `0`. -/
theorem locks_apply_release {s : State} {c l : Nat} :
    (Step.apply s (.lockRelease c l)).locks =
      fun l' => if l' = l ∧ (s.locks l).map Prod.fst = some c then none else s.locks l' := rfl

/-- The lock `0` state at the end of a run: if it is free at the end and was
    held at the start, a classified release or a crash freed it. -/
theorem locks_history : ∀ (rs : Run) (s0 : State),
    (∀ t, t < rs.length → ∀ c l rk, rs[t]? = some (.lockAcquire c l rk) →
      c = 0 ∧ l = 0 ∧ rk = 0) →
    (∀ t, t < rs.length → ∀ c l, rs[t]? = some (.lockRelease c l) → c = 0 ∧ l = 0) →
    s0.locks 0 ≠ none →
    (s0.after rs).locks 0 = none →
    ∃ t, t < rs.length ∧ (rs[t]? = some (.lockRelease 0 0) ∨ rs[t]? = some .crash) := by
  intro rs
  induction rs with
  | nil =>
    intro s0 _ _ h0 hfin
    rw [show s0.after [] = s0 from rfl] at hfin
    exact absurd hfin h0
  | cons r rs ih =>
    intro s0 hacq hrel h0 hfin
    have hafter : s0.after (r :: rs) = (Step.apply s0 r).after rs := rfl
    rw [hafter] at hfin
    have hacq' : ∀ t, t < rs.length → ∀ c l rk, rs[t]? = some (.lockAcquire c l rk) →
        c = 0 ∧ l = 0 ∧ rk = 0 := by
      intro t ht c l rk ht'
      exact hacq (t + 1) (by simp only [List.length_cons]; omega) c l rk (by
        simp only [List.getElem?_cons_succ]
        exact ht')
    have hrel' : ∀ t, t < rs.length → ∀ c l, rs[t]? = some (.lockRelease c l) →
        c = 0 ∧ l = 0 := by
      intro t ht c l ht'
      exact hrel (t + 1) (by simp only [List.length_cons]; omega) c l (by
        simp only [List.getElem?_cons_succ]
        exact ht')
    by_cases hcrash : r = .crash
    · subst hcrash
      exact ⟨0, by simp only [List.length_cons]; omega, Or.inr (by simp only [List.getElem?_cons_zero])⟩
    · by_cases hrel0 : r = .lockRelease 0 0
      · subst hrel0
        exact ⟨0, by simp only [List.length_cons]; omega, Or.inl (by simp only [List.getElem?_cons_zero])⟩
      · have hne0 : (Step.apply s0 r).locks 0 ≠ none := by
          cases r with
          | lockAcquire c l rk =>
            have hcl : c = 0 ∧ l = 0 ∧ rk = 0 :=
              hacq 0 (by simp only [List.length_cons]; omega) c l rk
                (by simp only [List.getElem?_cons_zero])
            obtain ⟨rfl, rfl, rfl⟩ := hcl
            show (Step.apply s0 (.lockAcquire 0 0 0)).locks 0 ≠ none
            simp only [Step.apply, updAtSelf]
            intro hcontra
            cases hcontra
          | lockRelease c l =>
            have hcl : c = 0 ∧ l = 0 :=
              hrel 0 (by simp only [List.length_cons]; omega) c l
                (by simp only [List.getElem?_cons_zero])
            exact absurd (by rw [hcl.1, hcl.2]) hrel0
          | lockWait c l =>
            exact h0
          | crash => exact absurd rfl hcrash
          | _ => exact h0
        obtain ⟨t, htlen, ht⟩ := ih (Step.apply s0 r) hacq' hrel' hne0 hfin
        exact ⟨t + 1, by simp only [List.length_cons]; omega, by
          simp only [List.getElem?_cons_succ]
          exact ht⟩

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
          exact Or.inl ⟨0, by simp only [List.length_cons]; omega, c, loc, size, label, kind, pu,
            d, lay, ex, shp, by simp only [List.getElem?_cons_zero], Nat.le_refl _, by omega⟩
        · have hcell1 : (Step.apply s0 (.alloc c base size label kind pu d lay ex shp)).cells loc =
              s0.cells loc := by
            have hcc : (Step.apply s0 (.alloc c base size label kind pu d lay ex shp)).cells =
                upd s0.cells base (some
                  { size := size, owner := s0.dom c,
                    gen := (s0.cells base).elim 0 fun cell1 => cell1.gen + 1,
                    label := label, kind := kind, purpose := pu, state := .live,
                    layout := lay, exec := ex }) := rfl
            rw [hcc, updAtOther _ _ hbase]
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
            · intro t ht c' cap d' shp' ht'
              cases t with
              | zero =>
                simp only [List.getElem?_cons_zero] at ht'
                cases ht'
              | succ t' =>
                simp only [List.getElem?_cons_succ] at ht'
                exact Or.inl (hfree0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap d' shp' ht')
            · intro t ht c' cap ht'
              cases t with
              | zero =>
                simp only [List.getElem?_cons_zero] at ht'
                cases ht'
              | succ t' =>
                simp only [List.getElem?_cons_succ] at ht'
                exact Or.inl (hquar0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap ht')
            · intro t ht c' cap ht'
              cases t with
              | zero =>
                simp only [List.getElem?_cons_zero] at ht'
                cases ht'
              | succ t' =>
                simp only [List.getElem?_cons_succ] at ht'
                exact Or.inl (hrev0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap ht')
            · intro t ht ht'
              cases t with
              | zero =>
                simp only [List.getElem?_cons_zero] at ht'
                exact hcrash ht'.symm
              | succ t' =>
                simp only [List.getElem?_cons_succ] at ht'
                exact hcrash0 t' (by simp only [List.length_cons] at ht ⊢; omega) ht'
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
              rw [hcc, updAtOther _ _ hloc]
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
              · intro t ht c' cap' d' shp' ht'
                cases t with
                | zero =>
                  simp only [List.getElem?_cons_zero] at ht'
                  exact Or.inr (fun hloc2 => hloc (by
                    have h1 : cap'.loc = cap.loc := by
                      injection ht' with ht'
                      rw [← ht']
                    rw [h1] at hloc2
                    exact hloc2))
                | succ t' =>
                  simp only [List.getElem?_cons_succ] at ht'
                  exact Or.inl (hfree0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' d' shp' ht')
              · intro t ht c' cap' ht'
                cases t with
                | zero =>
                  simp only [List.getElem?_cons_zero] at ht'
                  cases ht'
                | succ t' =>
                  simp only [List.getElem?_cons_succ] at ht'
                  exact Or.inl (hquar0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' ht')
              · intro t ht c' cap' ht'
                cases t with
                | zero =>
                  simp only [List.getElem?_cons_zero] at ht'
                  cases ht'
                | succ t' =>
                  simp only [List.getElem?_cons_succ] at ht'
                  exact Or.inl (hrev0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' ht')
              · intro t ht ht'
                cases t with
                | zero =>
                  simp only [List.getElem?_cons_zero] at ht'
                  exact hcrash ht'.symm
                | succ t' =>
                  simp only [List.getElem?_cons_succ] at ht'
                  exact hcrash0 t' (by simp only [List.length_cons] at ht ⊢; omega) ht'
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
                rw [hcc, updAtOther _ _ hloc]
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
                · intro t ht c' cap' d' shp' ht'
                  cases t with
                  | zero =>
                    simp only [List.getElem?_cons_zero] at ht'
                    cases ht'
                  | succ t' =>
                    simp only [List.getElem?_cons_succ] at ht'
                    exact Or.inl (hfree0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' d' shp' ht')
                · intro t ht c' cap' ht'
                  cases t with
                  | zero =>
                    simp only [List.getElem?_cons_zero] at ht'
                    exact Or.inr (fun hloc2 => hloc (by
                      have h1 : cap'.loc = cap.loc := by
                        injection ht' with ht'
                        rw [← ht']
                      rw [h1] at hloc2
                      exact hloc2))
                  | succ t' =>
                    simp only [List.getElem?_cons_succ] at ht'
                    exact Or.inl (hquar0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' ht')
                · intro t ht c' cap' ht'
                  cases t with
                  | zero =>
                    simp only [List.getElem?_cons_zero] at ht'
                    cases ht'
                  | succ t' =>
                    simp only [List.getElem?_cons_succ] at ht'
                    exact Or.inl (hrev0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' ht')
                · intro t ht ht'
                  cases t with
                  | zero =>
                    simp only [List.getElem?_cons_zero] at ht'
                    exact hcrash ht'.symm
                  | succ t' =>
                    simp only [List.getElem?_cons_succ] at ht'
                    exact hcrash0 t' (by simp only [List.length_cons] at ht ⊢; omega) ht'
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
                  rw [hcc, updAtOther _ _ hloc]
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
                  · intro t ht c' cap' d' shp' ht'
                    cases t with
                    | zero =>
                      simp only [List.getElem?_cons_zero] at ht'
                      cases ht'
                    | succ t' =>
                      simp only [List.getElem?_cons_succ] at ht'
                      exact Or.inl (hfree0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' d' shp' ht')
                  · intro t ht c' cap' ht'
                    cases t with
                    | zero =>
                      simp only [List.getElem?_cons_zero] at ht'
                      cases ht'
                    | succ t' =>
                      simp only [List.getElem?_cons_succ] at ht'
                      exact Or.inl (hquar0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' ht')
                  · intro t ht c' cap' ht'
                    cases t with
                    | zero =>
                      simp only [List.getElem?_cons_zero] at ht'
                      exact Or.inr (fun hloc2 => hloc (by
                        have h1 : cap'.loc = cap.loc := by
                          injection ht' with ht'
                          rw [← ht']
                        rw [h1] at hloc2
                        exact hloc2))
                    | succ t' =>
                      simp only [List.getElem?_cons_succ] at ht'
                      exact Or.inl (hrev0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' ht')
                  · intro t ht ht'
                    cases t with
                    | zero =>
                      simp only [List.getElem?_cons_zero] at ht'
                      exact hcrash ht'.symm
                    | succ t' =>
                      simp only [List.getElem?_cons_succ] at ht'
                      exact hcrash0 t' (by simp only [List.length_cons] at ht ⊢; omega) ht'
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
                · intro t ht c' cap' d' shp' ht'
                  cases t with
                  | zero =>
                    simp only [List.getElem?_cons_zero] at ht'
                    exact Or.inl (fun h => hfreef ⟨c', cap', d', shp', h⟩)
                  | succ t' =>
                    simp only [List.getElem?_cons_succ] at ht'
                    exact Or.inl (hfree0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' d' shp' ht')
                · intro t ht c' cap' ht'
                  cases t with
                  | zero =>
                    simp only [List.getElem?_cons_zero] at ht'
                    exact Or.inl (fun h => hquarf ⟨c', cap', h⟩)
                  | succ t' =>
                    simp only [List.getElem?_cons_succ] at ht'
                    exact Or.inl (hquar0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' ht')
                · intro t ht c' cap' ht'
                  cases t with
                  | zero =>
                    simp only [List.getElem?_cons_zero] at ht'
                    exact Or.inl (fun h => hrevf ⟨c', cap', h⟩)
                  | succ t' =>
                    simp only [List.getElem?_cons_succ] at ht'
                    exact Or.inl (hrev0 t' (by simp only [List.length_cons] at ht ⊢; omega) c' cap' ht')
                · intro t ht ht'
                  cases t with
                  | zero =>
                    simp only [List.getElem?_cons_zero] at ht'
                    exact hcrash ht'.symm
                  | succ t' =>
                    simp only [List.getElem?_cons_succ] at ht'
                    exact hcrash0 t' (by simp only [List.length_cons] at ht ⊢; omega) ht'

end Gabbro.Core.Goal.M1
