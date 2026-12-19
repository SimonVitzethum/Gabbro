module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Steps6
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Disjointness of a `p_big` run (assignment K3-BA2): the cell bounds and pairwise
  disjointness of live cells are preserved by every classified step (an allocation
  is disjoint from the live cells at its state, a freed or quarantined cell keeps
  its extent, a crash frees every cell, and every other step changes no cell), so
  they hold after every prefix of the emitted run.
-/

/-- The cell bounds and disjointness half of `DisjointRun` at one state. -/
def PBigCellsOk (s : State) : Prop :=
  (∀ b cell, s.cells b = some cell → 0 < cell.size ∧ b + cell.size ≤ 2 ^ 64) ∧
  ∀ b b' cell cell', s.cells b = some cell → s.cells b' = some cell' → b ≠ b' →
    cell.state ≠ .freed → cell'.state ≠ .freed →
    b + cell.size ≤ b' ∨ b' + cell'.size ≤ b

/-- The start state of `p_big` has disjoint bounded cells. -/
theorem pBigCellsOk_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    PBigCellsOk (M.start p_big) := by
  have hinv := pBigInv_init hE
  rw [← pBig_init_ref]
  refine ⟨?_, hinv.disjoint⟩
  intro b cell hb
  exact ⟨(hinv.cells b cell hb).1.1, (hinv.cells b cell hb).2.2.2.2.1⟩

/-- A classified step preserves the cell bounds and disjointness. -/
theorem pBigCellsOk_apply_formX {h : Hw} {s : State} {r : Step} (hok : PBigCellsOk s)
    (hf : PBigFormX h s r) : PBigCellsOk (r.apply s) := by
  cases r with
  | alloc c base size label kind purpose dur layout exec shp =>
    obtain ⟨hc, hlabel, hexec, hsize, hlayout, hfit, hkindord, hdisj, hfree, hdur, hwidth⟩ :=
      pBig_alloc_formX hf
    subst hc
    have hcells : (Step.apply s (.alloc 0 base size label kind purpose dur layout exec shp)).cells =
        upd s.cells base (some
          { size := size, owner := s.dom 0,
            gen := (s.cells base).elim 0 fun cell => cell.gen + 1, label := label,
            kind := kind, purpose := purpose, state := .live, layout := layout,
            exec := exec }) := rfl
    refine ⟨?_, ?_⟩
    · intro b cell hb
      rw [hcells] at hb
      by_cases hb0 : b = base
      · subst hb0
        rw [updAtSelf] at hb
        cases hb
        exact ⟨hsize.1, hfit⟩
      · rw [updAtOther _ _ hb0] at hb
        exact hok.1 b cell hb
    · intro b b' cell cell' hb hb' hne hst hst'
      rw [hcells] at hb hb'
      by_cases hb0 : b = base
      · subst hb0
        rw [updAtSelf] at hb
        cases hb
        have hb'2 : s.cells b' = some cell' := by
          rw [updAtOther _ _ (show b' ≠ b from fun hh => hne hh.symm)] at hb'
          exact hb'
        rcases hdisj b' cell' hb'2 hst' with h1 | h1
        · exact Or.inr h1
        · exact Or.inl h1
      · by_cases hb'0 : b' = base
        · subst hb'0
          rw [updAtSelf] at hb'
          cases hb'
          have hb2 : s.cells b = some cell := by
            rw [updAtOther _ _ hb0] at hb
            exact hb
          rcases hdisj b cell hb2 hst with h1 | h1
          · exact Or.inl h1
          · exact Or.inr h1
        · rw [updAtOther _ _ hb0] at hb
          rw [updAtOther _ _ hb'0] at hb'
          exact hok.2 b b' cell cell' hb hb' hne hst hst'
  | free c via dur shp =>
    obtain ⟨hc, hUs, hwrite⟩ := pBig_free_formX hf
    subst hc
    have hcells : (Step.apply s (.free 0 via dur shp)).cells =
        upd s.cells via.loc
          ((s.cells via.loc).map fun cell => { cell with state := CellState.freed }) := rfl
    refine ⟨?_, ?_⟩
    · intro b cell hb
      rw [hcells] at hb
      by_cases hb0 : b = via.loc
      · subst hb0
        rw [updAtSelf] at hb
        cases hbcell : s.cells via.loc with
        | none => rw [hbcell] at hb; cases hb
        | some old =>
          rw [hbcell] at hb
          cases hb
          exact hok.1 via.loc old hbcell
      · rw [updAtOther _ _ hb0] at hb
        exact hok.1 b cell hb
    · intro b b' cell cell' hb hb' hne hst hst'
      rw [hcells] at hb hb'
      by_cases hb0 : b = via.loc
      · subst hb0
        rw [updAtSelf] at hb
        cases hbcell : s.cells via.loc with
        | none => rw [hbcell] at hb; cases hb
        | some old =>
          rw [hbcell] at hb
          cases hb
          exact absurd rfl hst
      · by_cases hb'0 : b' = via.loc
        · subst hb'0
          rw [updAtSelf] at hb'
          cases hb'cell : s.cells via.loc with
          | none => rw [hb'cell] at hb'; cases hb'
          | some old =>
            rw [hb'cell] at hb'
            cases hb'
            exact absurd rfl hst'
        · rw [updAtOther _ _ hb0] at hb
          rw [updAtOther _ _ hb'0] at hb'
          exact hok.2 b b' cell cell' hb hb' hne hst hst'
  | quarantine c via =>
    obtain ⟨hc, hUs⟩ := pBig_usable_formX hf
    obtain ⟨-, old, hold, hlive, -⟩ := hUs
    subst hc
    have hlive' : old.state ≠ .freed := by
      rw [hlive]
      intro hh
      cases hh
    have hcells : (Step.apply s (.quarantine 0 via shp)).cells =
        upd s.cells via.loc
          ((s.cells via.loc).map fun cell => { cell with state := CellState.quarantined }) := rfl
    refine ⟨?_, ?_⟩
    · intro b cell hb
      rw [hcells] at hb
      by_cases hb0 : b = via.loc
      · subst hb0
        rw [updAtSelf, hold] at hb
        cases hb
        exact hok.1 via.loc old hold
      · rw [updAtOther _ _ hb0] at hb
        exact hok.1 b cell hb
    · intro b b' cell cell' hb hb' hne hst hst'
      rw [hcells] at hb hb'
      by_cases hb0 : b = via.loc
      · subst hb0
        rw [updAtSelf, hold] at hb
        cases hb
        have hb'2 : s.cells b' = some cell' := by
          rw [updAtOther _ _ (show b' ≠ via.loc from fun hh => hne hh.symm)] at hb'
          exact hb'
        exact hok.2 via.loc b' old cell' hold hb'2 hne hlive' hst'
      · by_cases hb'0 : b' = via.loc
        · subst hb'0
          rw [updAtSelf, hold] at hb'
          cases hb'
          have hb2 : s.cells b = some cell := by
            rw [updAtOther _ _ hb0] at hb
            exact hb
          exact hok.2 b via.loc cell old hb2 hold hne hst hlive'
        · rw [updAtOther _ _ hb0] at hb
          rw [updAtOther _ _ hb'0] at hb'
          exact hok.2 b b' cell cell' hb hb' hne hst hst'
  | revoke c via =>
    obtain ⟨hc, hUs⟩ := pBig_revoke_formX hf
    obtain ⟨-, old, hold, hlive, -⟩ := hUs
    subst hc
    have hlive' : old.state ≠ .freed := by
      rw [hlive]
      intro hh
      cases hh
    have hcells : (Step.apply s (.revoke 0 via shp)).cells =
        upd s.cells via.loc
          ((s.cells via.loc).map fun cell => { cell with state := CellState.quarantined }) := rfl
    refine ⟨?_, ?_⟩
    · intro b cell hb
      rw [hcells] at hb
      by_cases hb0 : b = via.loc
      · subst hb0
        rw [updAtSelf, hold] at hb
        cases hb
        exact hok.1 via.loc old hold
      · rw [updAtOther _ _ hb0] at hb
        exact hok.1 b cell hb
    · intro b b' cell cell' hb hb' hne hst hst'
      rw [hcells] at hb hb'
      by_cases hb0 : b = via.loc
      · subst hb0
        rw [updAtSelf, hold] at hb
        cases hb
        have hb'2 : s.cells b' = some cell' := by
          rw [updAtOther _ _ (show b' ≠ via.loc from fun hh => hne hh.symm)] at hb'
          exact hb'
        exact hok.2 via.loc b' old cell' hold hb'2 hne hlive' hst'
      · by_cases hb'0 : b' = via.loc
        · subst hb'0
          rw [updAtSelf, hold] at hb'
          cases hb'
          have hb2 : s.cells b = some cell := by
            rw [updAtOther _ _ hb0] at hb
            exact hb
          exact hok.2 b via.loc cell old hb2 hold hne hst hlive'
        · rw [updAtOther _ _ hb0] at hb
          rw [updAtOther _ _ hb'0] at hb'
          exact hok.2 b b' cell cell' hb hb' hne hst hst'
  | crash =>
    refine ⟨?_, ?_⟩
    · intro b cell hb
      have hb2 : (s.cells b).map (fun cell => { cell with state := CellState.freed }) =
          some cell := hb
      cases hbcell : s.cells b with
      | none => rw [hbcell] at hb2; cases hb2
      | some old =>
        rw [hbcell] at hb2
        cases hb2
        exact hok.1 b old hbcell
    · intro b b' cell cell' hb hb' hne hst hst'
      have hb2 : (s.cells b).map (fun cell => { cell with state := CellState.freed }) =
          some cell := hb
      cases hbcell : s.cells b with
      | none => rw [hbcell] at hb2; cases hb2
      | some old =>
        rw [hbcell] at hb2
        cases hb2
        exact absurd rfl hst
  | tick c d rd =>
    refine ⟨?_, ?_⟩
    · intro b cell hb
      rw [tick_fields.1] at hb
      exact hok.1 b cell hb
    · intro b b' cell cell' hb hb' hne hst hst'
      rw [tick_fields.1] at hb hb'
      exact hok.2 b b' cell cell' hb hb' hne hst hst'
  | spec c pc n cell w sc ds =>
    refine ⟨?_, ?_⟩
    · intro b cell hb
      rw [spec_fields.1] at hb
      exact hok.1 b cell hb
    · intro b b' cell cell' hb hb' hne hst hst'
      rw [spec_fields.1] at hb hb'
      exact hok.2 b b' cell cell' hb hb' hne hst hst'
  | access x1 x2 x3 x4 x5 => exact hok
  | send x1 x2 x3 x4 x5 => exact hok
  | recv x1 x2 => exact hok
  | grant x1 x2 x3 x4 x5 => exact hok
  | endCtx x1 => exact hok
  | spawn x1 x2 x3 => exact hok
  | join x1 x2 => exact hok
  | switchDomain x1 x2 => exact hok
  | clockRead x1 x2 => exact hok
  | crypto x1 x2 x3 x4 x5 x6 => exact hok
  | wrap x1 x2 x3 => exact hok
  | lockAcquire x1 x2 x3 => exact hok
  | lockRelease x1 x2 => exact hok
  | ask x1 x2 => exact hok
  | ctEq x1 x2 x3 x4 => exact hok
  | protect x1 x2 => exact hok
  | fence x1 x2 => exact hok
  | erase x1 x2 => exact hok
  | mark x1 x2 => exact hok
  | require x1 x2 => exact hok
  | persist x1 x2 => exact hok
  | clause x1 x2 => exact hok
  | share x1 x2 x3 x4 => exact hok
  | fault x1 x2 => exact hok
  | lockWait x1 x2 => exact hok
  | touch x1 x2 x3 => exact hok
  | noise x1 x2 => exact hok
  | writeBack x1 => exact hok
  | glitch x1 x2 x3 x4 x5 => exact hok
  | preempt x1 x2 => exact hok
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact hok
  | devWrite c via ev =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1
  | drainDev l =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1
  | flushDev c loc gen =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1

/-- The preserved cell property holds after every prefix of a run whose steps
    preserve it. -/
theorem pBigCellsOk_after_take {init : State} {run : Run}
    (hall : AllSteps init run (fun s r => PBigCellsOk s → PBigCellsOk (r.apply s)))
    (hinit : PBigCellsOk init) :
    ∀ n, n ≤ run.length → PBigCellsOk (init.after (run.take n)) := by
  induction run generalizing init with
  | nil =>
    intro n hn
    have hn0 : n = 0 := by
      simp only [List.length_nil] at hn
      omega
    subst hn0
    exact hinit
  | cons r rs ih =>
    intro n hn
    cases n with
    | zero => exact hinit
    | succ k =>
      have hlen : k ≤ rs.length := by
        simp only [List.length_cons] at hn
        omega
      exact ih (fun j st hj => hall (j + 1) st hj) (hall 0 r rfl hinit) k hlen

/-- Disjointness of a `p_big` run. -/
theorem pBig_disjointRun_of_reaches {M : CodeModel} {h : Hw}
    (hclass : PBigStepClass (M := M) h) (hE : M.elaborate = elaborateText)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) (M.init p_big) es u) :
    DisjointRun (M.start p_big) (emitted CEv.emit es) := by
  obtain ⟨-, hall⟩ := pBig_allSteps_reaches hclass
    (P := fun s r => PBigCellsOk s → PBigCellsOk (r.apply s))
    (fun hf hok => pBigCellsOk_apply_formX hok hf) (pBigInv_init hE) hr
  rw [pBig_init_ref] at hall
  have hinit : PBigCellsOk (M.start p_big) := pBigCellsOk_init hE
  have key : ∀ n, n ≤ (emitted CEv.emit es).length →
      PBigCellsOk ((M.start p_big).after ((emitted CEv.emit es).take n)) :=
    fun n hn => pBigCellsOk_after_take hall hinit n hn
  exact ⟨fun n hn b cell hb => (key n hn).1 b cell hb,
    fun n hn b b' cell cell' hb hb' hne h1 h2 =>
      (key n hn).2 b b' cell cell' hb hb' hne h1 h2⟩

end Gabbro.Core.Goal.M1
