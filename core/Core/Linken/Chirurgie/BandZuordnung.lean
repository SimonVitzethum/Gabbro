module

public import Core.Linken.Chirurgie.FrameLauf

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The module bands with their cumulative offsets. Each module keeps its own code width, so the
    next band starts exactly where the previous one ends. -/
def modulBaender (ms : List Modul) (start : Nat) : List (Nat × Modul) :=
  match ms with
  | [] => []
  | m :: rest => (start, m) :: modulBaender rest (start + m.fragment.code.length)

/-- No band of a list starts before the list's own starting offset. -/
theorem modulBaender_ge (ms : List Modul) (start : Nat) :
    ∀ o m, (o, m) ∈ modulBaender ms start → start ≤ o := by
  induction ms generalizing start with
  | nil => intro o m h; cases h
  | cons m' rest ih =>
    intro o m h
    simp only [modulBaender, List.mem_cons] at h
    rcases h with heq | htail
    · cases heq
      exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right start m'.fragment.code.length)
        (ih (start + m'.fragment.code.length) o m htail)

/-- A position belongs to at most one band: a hit in a later band contradicts the upper bound of
    an earlier one, and two hits in the tail reduce to the induction hypothesis. -/
theorem modulBaender_eindeutig (ms : List Modul) (start p : Nat) :
    ∀ o1 m1, (o1, m1) ∈ modulBaender ms start →
      o1 ≤ p ∧ p < o1 + m1.fragment.code.length →
    ∀ o2 m2, (o2, m2) ∈ modulBaender ms start →
      o2 ≤ p ∧ p < o2 + m2.fragment.code.length →
    (o1, m1) = (o2, m2) := by
  induction ms generalizing start with
  | nil => intro o1 m1 h1; cases h1
  | cons m' rest ih =>
    intro o1 m1 h1 hb1 o2 m2 h2 hb2
    simp only [modulBaender, List.mem_cons] at h1 h2
    rcases h1 with heq1 | htail1
    · rcases h2 with heq2 | htail2
      · cases heq1
        cases heq2
        rfl
      · cases heq1
        have hge := modulBaender_ge rest (start + m'.fragment.code.length) o2 m2 htail2
        omega
    · rcases h2 with heq2 | htail2
      · cases heq2
        have hge := modulBaender_ge rest (start + m'.fragment.code.length) o1 m1 htail1
        omega
      · exact ih (start + m'.fragment.code.length) o1 m1 htail1 hb1 o2 m2 htail2 hb2

/-- The total width of a module list is the sum of its module widths. -/
def sumBreiten (ms : List Modul) : Nat :=
  (ms.map fun m => m.fragment.code.length).sum

/-- Every band ends before the end of the whole layout. -/
theorem modulBaender_ende (ms : List Modul) (start : Nat) :
    ∀ o m, (o, m) ∈ modulBaender ms start →
      o + m.fragment.code.length ≤ start + sumBreiten ms := by
  induction ms generalizing start with
  | nil => intro o m h; cases h
  | cons m' rest ih =>
    intro o m h
    simp only [modulBaender, List.mem_cons] at h
    rcases h with heq | htail
    · cases heq
      simp only [sumBreiten, List.map_cons, List.sum_cons]
      omega
    · have htailEnd := ih (start + m'.fragment.code.length) o m htail
      simp only [sumBreiten] at htailEnd
      simp only [sumBreiten, List.map_cons, List.sum_cons]
      omega

/-- Every position below the total width lies in one of the bands. -/
theorem modulBaender_bedeckt (ms : List Modul) (start p : Nat) (hstart : start ≤ p)
    (h : p < start + sumBreiten ms) :
    ∃ o m, (o, m) ∈ modulBaender ms start ∧ o ≤ p ∧ p < o + m.fragment.code.length := by
  induction ms generalizing start with
  | nil =>
    simp only [sumBreiten, List.map_nil, List.sum_nil, Nat.add_zero] at h
    omega
  | cons m' rest ih =>
    simp only [sumBreiten, List.map_cons, List.sum_cons] at h
    by_cases hlt : p < start + m'.fragment.code.length
    · refine ⟨start, m', ?_, hstart, hlt⟩
      simp only [modulBaender, List.mem_cons]
      exact Or.inl trivial
    · have hge : start + m'.fragment.code.length ≤ p := Nat.le_of_not_gt hlt
      have htail : p < (start + m'.fragment.code.length) + sumBreiten rest := by
        simp only [sumBreiten]
        omega
      obtain ⟨o, m, hmem, ho, hp⟩ := ih (start + m'.fragment.code.length) hge htail
      refine ⟨o, m, ?_, ho, hp⟩
      simp only [modulBaender, List.mem_cons]
      exact Or.inr hmem

/-- The bound fragments of a list occupy exactly the sum of the widths of the standalone module
    fragments; the generated library transfer does not change the width. -/
theorem verknuepfte_laenge (ms : List Modul) :
    ((bindefragmente ms).foldl Fragment.anhaengen Fragment.leer).code.length = sumBreiten ms := by
  induction ms with
  | nil => simp only [bindefragmente, List.foldl_nil, sumBreiten, List.map_nil, List.sum_nil,
      Fragment.leer, List.length_nil]
  | cons m rest ih =>
    simp only [bindefragmente, List.foldl_cons]
    rw [foldl_anhaengen_laenge]
    simp only [fragment_anhaengen_code, List.length_append, Fragment.leer, List.length_nil,
      Nat.zero_add, ih]
    rw [bindefragment_laenge]
    change m.fragment.code.length +
      (List.foldl Fragment.anhaengen Fragment.leer (bindefragmente rest)).code.length =
        sumBreiten (m :: rest)
    rw [ih]
    rfl

end Gabbro.Core.Linken
