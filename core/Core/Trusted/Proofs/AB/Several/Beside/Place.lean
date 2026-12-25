module

public import Core.Trusted.Proofs.AB.Several.Beside.Even

/-
  What an instruction reads of the cells beside an execution of B with several contexts: the label of a cell is the same
  in both machines (`Even.cell_label`, `Even.created_label`), an allocation of B has a place in A (`Even.place`), and a
  step of A that is memory safe and starts contexts in their domains keeps the record of the cells neat (`Even.neat`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {x : Execution} {k₀ n : Nat} {s : State}

/-- The cell A has where B records one. -/
theorem Even.found (E : Even x k₀ n s) {b m g : Nat} {st : CellState} (h : x.cellsAt n b = some (m, g, st)) :
    ∃ cell, s.cells b = some cell ∧ cell.size = m ∧ cell.gen = g ∧ cell.state = st := by
  obtain ⟨cell, h1, h2⟩ := Option.map_eq_some_iff.mp ((E.cells b).trans h)
  cases h2
  exact ⟨cell, h1, rfl, rfl, rfl⟩

theorem Even.recorded (E : Even x k₀ n s) {b : Nat} {cell : Cell} (h : s.cells b = some cell) :
    x.cellsAt n b = some (cell.size, cell.gen, cell.state) := by
  rw [← E.cells b, h]; rfl

/-- The number of the next cell at a base. -/
theorem Even.count (E : Even x k₀ n s) (b : Nat) :
    ((x.cellsAt n b).elim 0 fun c => c.2.1 + 1) = (s.cells b).elim 0 fun c => c.gen + 1 := by
  rw [← E.cells b]
  cases s.cells b <;> rfl

theorem Even.created_label (E : Even x k₀ n s) (cap : Cap) : x.createdLabelAt (toHandle cap) n = cellLabel s cap := by
  unfold Execution.createdLabelAt cellLabel
  show (match x.cellsAt n cap.loc with | some (_, g, st) => _ | none => _) = _
  cases h : s.cells cap.loc with
  | none =>
    rw [← E.cells cap.loc, h]
    rfl
  | some cell =>
    rw [E.recorded h]
    show (if cell.gen = cap.gen ∧ cell.state ≠ .freed then x.youngestAllocLabel cap.loc n else _) = _
    rw [← E.label _ cell h]

variable (hP : ∀ i e, x.event i = some e → e.Shared) (hw : x.WellFormed) (hr : Runtime x)
include hP hw hr

theorem Even.cell_label (E : Even x k₀ n s) (hn : n ≤ x.size) {cap : Cap} {lb : Nat}
    (hl : x.CellLabel n (toHandle cap) lb) : cellLabel s cap = lb := by
  rw [← E.created_label cap]
  unfold Execution.createdLabelAt
  rcases hl with ⟨a, m, o, k, p, st, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · rw [h3]
    show (if cap.gen = cap.gen ∧ st ≠ .freed then x.youngestAllocLabel cap.loc n else _) = lb
    rw [if_pos ⟨rfl, h4⟩]
    obtain ⟨a', _, h5, h6, ⟨_, _, _, _, _, _, _, rfl⟩, -⟩ := stands hP hw.domain n hn _ _ _ h3
    rcases h2 with ⟨_, _, _, _, h2⟩ | ⟨_, _, _, _, _, h2⟩
    · by_cases ha : a' = a
      · subst ha
        cases h6.symm.trans h2
        rfl
      · exact (hr.freshGen a' a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha h6 h2).elim
    · exact (hP _ _ h2).elim
  · rw [h2]
    show (match x.cellsAt n cap.loc with | some (_, g, st) => _ | none => _) = _
    cases h3 : x.cellsAt n cap.loc with
    | none => rfl
    | some r =>
      obtain ⟨m, g, st⟩ := r
      show (if g = cap.gen ∧ st ≠ .freed then _ else _) = _
      refine if_neg fun ⟨h4, h5⟩ => ?_
      subst h4
      obtain ⟨a', _, h6, h7, ⟨_, _, _, _, _, _, _, rfl⟩, -⟩ := stands hP hw.domain n hn _ _ _ h3
      exact h1 a' m _ _ _ _ st ⟨h6, .inl ⟨_, _, _, _, h7⟩, h3, h5⟩

/-- An allocation of B has its place in A. -/
theorem Even.place (E : Even x k₀ n s) (N : Neat x n) {c b m g o lb p d shp : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)} (he : x.event n = some (.alloc c b m g o lb k p d ly shp))
    (hg : g = (x.cellsAt n b).elim 0 fun c => c.2.1 + 1) :
    (∀ b' cell, s.cells b' = some cell → cell.state ≠ .freed → b' + cell.size ≤ b ∨ b + m ≤ b') ∧
      ∀ cell, s.cells b = some cell → cell.state = .freed := by
  have hl : (Ev.alloc c b m g o lb k p d ly shp).Lays b m g lb := ⟨_, _, _, _, _, _, _, rfl⟩
  refine ⟨fun b' cell h1 h2 => ?_, fun cell h1 => vacant_base hP hw.domain hw hr N (hw.lt_size he) he hl hg
    (E.recorded h1)⟩
  rcases Nat.lt_or_ge b (b' + cell.size) with h3 | h3
  · rcases Nat.lt_or_ge b' (b + m) with h4 | h4
    · exact (vacant hP hw.domain hw hr N (hw.lt_size he) he hl hg (E.recorded h1) h2 h4 h3).elim
    · exact .inr h4
  · exact .inl h3

omit hw hr in
/-- A step of A that is memory safe and starts a context in its domain keeps the record of the cells neat. -/
theorem Even.neat (E : Even x k₀ n s) (N : Neat x n) {st : Step} {e : Ev} (he : x.event n = some e) (h : Does st e)
    (hf : StepFits s st e) (hv : s.revoked = []) (h1 : memorySafeAt s st)
    (h2 : ∀ c c' d, st = .spawn c c' d → d = s.startDom c') : Neat x (n + 1) := by
  refine N.succ he ?_ ?_ ?_
  · rintro b m g lb ⟨_, _, _, _, _, _, _, rfl⟩
    cases h
    rw [E.count]
    exact hf.1
  · rintro hd ⟨_, _, _, rfl⟩
    cases h with
    | @free c d d' shp via =>
      rcases h1 with ⟨⟨-, cell, h3, h4, h5⟩, -⟩ | ⟨-, h3, -⟩
      · refine ⟨cell.size, ?_⟩
        show x.cellsAt n via.loc = some (cell.size, via.gen, .live)
        rw [E.recorded h3, h4, h5]
      · rw [hv] at h3; cases h3
  · rintro c₁ c d rfl
    cases h
    exact (h2 _ _ _ rfl).trans (E.dom c).2

end Gabbro.Core.Axiomatic
