module

public import Core.Trusted.Axiomatic.Behaviour
import Mathlib.Tactic.IntervalCases

/- Satisfiability of the `mca` refuter bundle of `CodeModel.NonVacuous` at the measure of
   `Goal.OccurrenceSatisfiable`: an execution in which the device (context `1`, the outside
   party) writes the word `0` twice (`1`, then `2`) and the program (context `0`) reads `2`
   before `1` — outside writes present, so the SC leg's first disjunct fails, and on
   hardware that is not multi-copy atomic (`mca = false`) no sequentially consistent run
   has the same threads: a well-formed execution with the same untimed course reads `2`
   then `1`, while every SC-shaped execution (the shape stated in `scShape`: after a read
   of `2` at word `0` by context `0`, every later such read still reads `2`) reads `2`
   again. The model-bound form (a refused text, `execsB`/`execsA` runs) is the concrete
   model's business. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The device's first write of word `0` (value `1`), by outside context `1`. -/
def scW1 : Ev :=
  .access ⟨0, 0, true⟩ { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 1,
                        rf := none, width := 1, ty := 0 } none 0

/-- The device's second write of word `0` (value `2`). -/
def scW2 : Ev :=
  .access ⟨0, 0, true⟩ { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 2,
                        rf := none, width := 1, ty := 0 } none 0

/-- The program's first read of word `0`: it sees the second write. -/
def scR2 : Ev :=
  .access ⟨0, 0, false⟩ { ctx := 0, kind := .read, loc := 0, order := .rlx, value := 2,
    rf := some 1, width := 1, ty := 0 } none 0

/-- The program's second read of word `0`: it still sees the first write. -/
def scR1 : Ev :=
  .access ⟨0, 0, false⟩ { ctx := 0, kind := .read, loc := 0, order := .rlx, value := 1,
    rf := some 0, width := 1, ty := 0 } none 0

/-- The first read without its reads-from index. -/
def scR2u : Ev :=
  .access ⟨0, 0, false⟩ { ctx := 0, kind := .read, loc := 0, order := .rlx, value := 2,
                        rf := none, width := 1, ty := 0 } none 0

/-- The second read without its reads-from index. -/
def scR1u : Ev :=
  .access ⟨0, 0, false⟩ { ctx := 0, kind := .read, loc := 0, order := .rlx, value := 1,
                        rf := none, width := 1, ty := 0 } none 0

theorem scR2_untimed : scR2.untimed = scR2u := rfl

theorem scR1_untimed : scR1.untimed = scR1u := rfl

/-- The non-multi-copy-atomic execution: `w1`, `w2`, read `w2`, read `w1`. -/
def scBadX : Execution := Execution.ofList [scW1, scW2, scR2, scR1] (fun _ => 0)

/-- The sequentially consistent shape at word `0` for context `0`: after a read of `2`,
    every later read of word `0` by context `0` still reads `2`. -/
def scShape (y : Execution) : Prop :=
  ∀ (ia ib : Nat) (ha hb : Handle) (ea eb : Event) (aa ab : Option Nat) (da db : Nat),
    ia < ib → y.event ia = some (.access ha ea aa da) →
    y.event ib = some (.access hb eb ab db) →
    ea.ctx = 0 → ea.loc = 0 → ea.kind.writes = false → ea.value = 2 →
    eb.ctx = 0 → eb.loc = 0 → eb.kind.writes = false → eb.value = 2

/-- The course predicate of `ThreadIsC` at context `0`, as a Bool. -/
def coursePred (e : Ev) : Bool :=
  !e.timing && (match e with
    | .crash => true
    | .crashWarm => true
    | _ => (e.ctx == 0) && !e.ofHw)

theorem coursePred_iff (e : Ev) : coursePred e = true ↔
    e.timing = false ∧ (e = .crash ∨ e = .crashWarm ∨ (e.ctx = 0 ∧ e.ofHw = false)) := by
  cases e <;> simp only [coursePred, Ev.timing, Ev.ctx, Ev.ofHw, Bool.not_eq_true,
    beq_iff_eq, and_true, true_and, or_true, true_or, and_false, false_and, or_false,
    false_or, reduceCtorEq]

/-- A singleton in a filtered filterMap comes from an index. -/
theorem exists_of_filterMap_filter_singleton {l : List Nat} {g : Nat → Option Ev}
    {p : Ev → Bool} {b : Ev} (h : (l.filterMap g).filter p = [b]) :
    ∃ j ∈ l, g j = some b := by
  induction l with
  | nil => simp only [List.filterMap_nil, List.filter_nil] at h; cases h
  | cons i0 l ih =>
      cases hg0 : g i0 with
      | none =>
          simp only [List.filterMap_cons, hg0] at h
          obtain ⟨j, hj, hgj⟩ := ih h
          exact ⟨j, List.mem_cons_of_mem i0 hj, hgj⟩
      | some e =>
          simp only [List.filterMap_cons, hg0] at h
          by_cases hp : p e = true
          · rw [List.filter_cons_of_pos hp] at h
            have heq : e = b := by injection h
            subst heq
            exact ⟨i0, List.mem_cons_self i0 l, hg0⟩
          · rw [List.filter_cons_of_neg hp] at h
            obtain ⟨j, hj, hgj⟩ := ih h
            exact ⟨j, List.mem_cons_of_mem i0 hj, hgj⟩

/-- Two successive elements of a filtered filterMap come from increasing indices. -/
theorem exists_two_of_filterMap_filter {l : List Nat} {g : Nat → Option Ev} {p : Ev → Bool}
    {a b : Ev} (hpair : l.Pairwise (· < ·)) (h : (l.filterMap g).filter p = [a, b]) :
    ∃ i ∈ l, ∃ j ∈ l, g i = some a ∧ g j = some b ∧ i < j := by
  induction l with
  | nil => simp only [List.filterMap_nil, List.filter_nil] at h; cases h
  | cons i0 l ih =>
      rw [List.pairwise_cons] at hpair
      obtain ⟨hlt, hpair'⟩ := hpair
      cases hg0 : g i0 with
      | none =>
          simp only [List.filterMap_cons, hg0] at h
          obtain ⟨i, hi, j, hj, hgi, hgj, hij⟩ := ih hpair' h
          exact ⟨i, List.mem_cons_of_mem i0 hi, j, List.mem_cons_of_mem i0 hj, hgi, hgj, hij⟩
      | some e =>
          simp only [List.filterMap_cons, hg0] at h
          by_cases hp : p e = true
          · rw [List.filter_cons_of_pos hp] at h
            have heq : e = a := by injection h
            subst heq
            have htail : (l.filterMap g).filter p = [b] := by
              injection h with h1 h2
              exact h2
            obtain ⟨j, hj, hgj⟩ := exists_of_filterMap_filter_singleton htail
            exact ⟨i0, List.mem_cons_self i0 l, j, List.mem_cons_of_mem i0 hj, hg0, hgj,
              hlt j hj⟩
          · rw [List.filter_cons_of_neg hp] at h
            obtain ⟨i, hi, j, hj, hgi, hgj, hij⟩ := ih hpair' h
            exact ⟨i, List.mem_cons_of_mem i0 hi, j, List.mem_cons_of_mem i0 hj, hgi, hgj, hij⟩

/-- The course of the bad execution at context `0` is its two reads. -/
theorem scThreadIsC : scBadX.ThreadIsC Ev.untimed 0 [scR2u, scR1u] := by
  have hev0 : scBadX.event 0 = some scW1 := rfl
  have hev1 : scBadX.event 1 = some scW2 := rfl
  have hev2 : scBadX.event 2 = some scR2 := rfl
  have hev3 : scBadX.event 3 = some scR1 := rfl
  have henv : ∀ i, 4 ≤ i → scBadX.event i = none := fun i hi =>
    List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  refine ⟨[2, 3], List.pairwise_cons.mpr
    ⟨fun a ha => by simp only [List.mem_singleton] at ha; omega,
      List.pairwise_cons.mpr ⟨fun a ha => absurd ha List.not_mem_nil,
        List.Pairwise.nil⟩⟩, ?_, by simp only [hev2, hev3, Option.map_some, scR2_untimed, scR1_untimed]⟩
  intro i
  by_cases hi : i < 4
  · interval_cases i
    · constructor
      · intro hmem
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
        exact absurd hmem (by omega)
      · rintro ⟨e, he, ht, hdisj⟩
        rw [hev0] at he
        have hrfl : e = scW1 := Option.some.inj he.symm
        subst hrfl
        rcases hdisj with h | h | h
        · unfold scW1 at h; cases h
        · unfold scW1 at h; cases h
        · cases h.1
    · constructor
      · intro hmem
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
        exact absurd hmem (by omega)
      · rintro ⟨e, he, ht, hdisj⟩
        rw [hev1] at he
        have hrfl : e = scW2 := Option.some.inj he.symm
        subst hrfl
        rcases hdisj with h | h | h
        · unfold scW2 at h; cases h
        · unfold scW2 at h; cases h
        · cases h.1
    · constructor
      · intro _
        exact ⟨scR2, hev2, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · intro _
        exact List.mem_cons_self 2 [3]
    · constructor
      · intro _
        exact ⟨scR1, hev3, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · intro _
        exact List.mem_cons_of_mem 2 (List.mem_cons_self 3 [])
  · constructor
    · intro hmem
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
      exact absurd hmem (by omega)
    · rintro ⟨e, he, -, -⟩
      rw [henv i (by omega)] at he; cases he

/-- Every well-formed execution has a course at context `0`. -/
theorem exists_threadIsC {y : Execution} (hy : y.WellFormed) :
    ∃ es, y.ThreadIsC Ev.untimed 0 es := by
  set is' := (List.range y.size).filter
    (fun i => ((y.event i).map coursePred).getD false) with his'
  have hpair : is'.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hmem : ∀ i, i ∈ is' ↔ ∃ e, y.event i = some e ∧ e.timing = false ∧
      (e = .crash ∨ e = .crashWarm ∨ (e.ctx = 0 ∧ e.ofHw = false)) := by
    intro i
    constructor
    · intro hi
      rw [his', List.mem_filter] at hi
      obtain ⟨-, hpredeq⟩ := hi
      cases hEv : y.event i with
      | none =>
          rw [hEv] at hpredeq
          simp only [Option.map_none, Option.getD_none] at hpredeq
          cases hpredeq
      | some e =>
          rw [hEv] at hpredeq
          simp only [Option.map_some, Option.getD_some] at hpredeq
          obtain ⟨ht, hdisj⟩ := (coursePred_iff e).mp hpredeq
          exact ⟨e, hEv, ht, hdisj⟩
    · rintro ⟨e, hev, ht, hdisj⟩
      rw [his', List.mem_filter]
      have hsize : i < y.size := by
        have hsome : (y.event i).isSome = true := by rw [hev]; rfl
        exact (hy.domain i).mp hsome
      refine ⟨List.mem_range.mpr hsize, ?_⟩
      rw [hev]
      simp only [Option.map_some, Option.getD_some]
      exact (coursePred_iff e).mpr ⟨ht, hdisj⟩
  refine ⟨is'.filterMap (fun i => (y.event i).map Ev.untimed), is', hpair, hmem, ?_⟩
  have hsome : ∀ l : List Nat, (∀ i ∈ l, ∃ e, y.event i = some e) →
      l.map (fun i => (y.event i).map Ev.untimed) =
      (l.filterMap (fun i => (y.event i).map Ev.untimed)).map some := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i0 l ih =>
        obtain ⟨e, hev⟩ := hl i0 (List.mem_cons_self i0 l)
        rw [hev]
        simp only [List.map_cons, List.filterMap_cons, hev, Option.map_some]
        rw [ih (fun i hi => hl i (List.mem_cons_of_mem i0 hi))]
  exact hsome is' (fun i hi => by
    obtain ⟨e, hev, -, -⟩ := (hmem i).mp hi
    exact ⟨e, hev⟩)

/-- Satisfiable: the `mca` refuter bundle — outside writes `w1` then `w2`, the program
    reads `w2` before `w1`, and no well-formed execution with the same threads is
    SC-shaped. -/
theorem scMcaRefuter_erfuellbar : ∃ x : Execution,
    ¬ x.NoOutsideWrites (fun c => c == 1) ∧
    (∃ i1 i2 j1 j2, x.event i1 = some scW1 ∧ x.event i2 = some scW2 ∧ i1 < i2 ∧
      x.event j1 = some scR2 ∧ x.event j2 = some scR1 ∧ j1 < j2) ∧
    ∀ y, y.WellFormed → SameThreadsComm x y → ¬ scShape y := by
  refine ⟨scBadX, ?_, ⟨0, 1, 2, 3, rfl, rfl, by omega, rfl, rfl, by omega⟩, ?_⟩
  · intro hnw
    have h1 := hnw 0 ⟨0, 0, true⟩
      { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 1, rf := none,
        width := 1, ty := 0 } none 0 rfl rfl
    exact absurd h1 (by decide)
  · intro y hyWF hcomm hshape
    obtain ⟨es', hyC⟩ := exists_threadIsC hyWF
    have hfilter := hcomm 0 [scR2u, scR1u] es' scThreadIsC hyC
    have hLHS : ([scR2u, scR1u] : List Ev).filter (fun e => !e.quietTick) =
        [scR2u, scR1u] := rfl
    rw [hLHS] at hfilter
    obtain ⟨is', hpair, hm', hmap⟩ := hyC
    have hes' : es' = is'.filterMap (fun i => (y.event i).map Ev.untimed) := by
      have hsome : ∀ l : List Nat, (∀ i ∈ l, ∃ e, y.event i = some e) →
          l.map (fun i => (y.event i).map Ev.untimed) =
          (l.filterMap (fun i => (y.event i).map Ev.untimed)).map some := by
        intro l hl
        induction l with
        | nil => rfl
        | cons i0 l ih =>
            obtain ⟨e, hev⟩ := hl i0 (List.mem_cons_self i0 l)
            rw [hev]
            simp only [List.map_cons, List.filterMap_cons, hev, Option.map_some]
            rw [ih (fun i hi => hl i (List.mem_cons_of_mem i0 hi))]
      have h1 := hsome is' (fun i hi => by
        obtain ⟨e, hev, -, -⟩ := (hm' i).mp hi
        exact ⟨e, hev⟩)
      rw [h1] at hmap
      exact (Function.Injective.list_map (fun a b h => Option.some.inj h)) hmap.symm
    rw [hes'] at hfilter
    obtain ⟨ia, hia, ib, hib, hga, hgb, hlt⟩ :=
      exists_two_of_filterMap_filter hpair hfilter.symm
    obtain ⟨ea, hea⟩ : ∃ ea, y.event ia = some ea := by
      cases hEv : y.event ia with
      | none => rw [hEv] at hga; simp only [Option.map_none] at hga; cases hga
      | some ea => exact ⟨ea, rfl⟩
    obtain ⟨eb, heb⟩ : ∃ eb, y.event ib = some eb := by
      cases hEv : y.event ib with
      | none => rw [hEv] at hgb; simp only [Option.map_none] at hgb; cases hgb
      | some eb => exact ⟨eb, rfl⟩
    have hua : ea.untimed = scR2u := by
      rw [hea] at hga
      exact Option.some.inj hga
    have hub : eb.untimed = scR1u := by
      rw [heb] at hgb
      exact Option.some.inj hgb
    have hval : ∀ (e : Ev) (u : Ev) (v : Nat) (h : Handle) (ev : Event) (a : Option Nat)
        (d : Nat), e = .access h ev a d → e.untimed = u → u = .access ⟨0, 0, false⟩
        { ctx := 0, kind := .read, loc := 0, order := .rlx, value := v, rf := none,
          width := 1, ty := 0 } none 0 → ev.value = v ∧ ev.ctx = 0 ∧ ev.loc = 0 ∧
        ev.kind.writes = false := by
      intro e u v h ev a d rfl hu huu
      simp only [Ev.untimed] at hu
      rw [huu] at hu
      exact ⟨congrArg (fun e => match e with | .access _ ev _ _ => ev.value | _ => 0) hu,
        congrArg (fun e => match e with | .access _ ev _ _ => ev.ctx | _ => 0) hu,
        congrArg (fun e => match e with | .access _ ev _ _ => ev.loc | _ => 0) hu,
        congrArg (fun e => match e with | .access _ ev _ _ => ev.kind.writes | _ => true) hu⟩
    cases ea with
    | access ha ea' aa da =>
        obtain ⟨hva, hctxa, hloca, hkwra⟩ := hval (.access ha ea' aa da) scR2u 2 ha ea' aa da
          rfl hua rfl
        cases eb with
        | access hb eb' ab db =>
            obtain ⟨hvb, hctxb, hlocb, hkwrb⟩ := hval (.access hb eb' ab db) scR1u 1 hb eb'
              ab db rfl hub rfl
            have h2 := hshape ia ib ha hb ea' eb' aa ab da db hlt hea heb hctxa hloca
              hkwra hva hctxb hlocb hkwrb
            omega
        | _ =>
            simp only [Ev.untimed] at hub
            cases hub
    | _ =>
        simp only [Ev.untimed] at hua
        cases hua

end Gabbro.Core.Goal
