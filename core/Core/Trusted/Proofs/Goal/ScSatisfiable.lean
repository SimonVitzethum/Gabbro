module

public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Proofs.Ideal.Courses
import Mathlib.Data.List.Sort

/- Satisfiability of the bundle that refutes sequential consistency with outside writes present, in
   `CodeModel.NonVacuous`: an execution in which an outside party (context `1`) writes and two contexts of the
   program (`0` and `2`) buffer their stores: each stores into its own word and reads the other's word as it was
   before. No execution has the same threads of the program's contexts and the shape every sequentially consistent
   run has (`scShape`), whatever the outside party does in it; the outside party's own thread is never compared.
   The form bound to a model (a refused text and its executions on A and B) is the concrete model's business. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Which contexts are outside parties: only context `1`. -/
def scOut (c : Ctx) : Bool := c == 1

/-- The write of the outside party, into word `7`. -/
def scOutW : Ev :=
  .access ⟨0, 0, true⟩ ⟨1, .write, 7, .rlx, 1, none, 1, 0, 0, {}, none, none⟩ none 0

/-- Context `c` stores `1` into word `l`. -/
def scPut (c l : Nat) : Ev :=
  .access ⟨0, 0, true⟩ ⟨c, .write, l, .na, 1, none, 1, 0, 0, {}, none, none⟩ none 0

/-- Context `c` reads the start value `0` of word `l`. -/
def scMiss (c l : Nat) : Ev :=
  .access ⟨0, 0, false⟩ ⟨c, .read, l, .na, 0, none, 1, 0, 0, {}, none, none⟩ none 0

/-- The execution with buffered stores: each context of the program misses the other's store. -/
def scBadX : Execution :=
  Execution.ofList [scOutW, scPut 0 0, scMiss 0 1, scPut 2 1, scMiss 2 0] (fun _ => 0)

/-- The shape of a sequentially consistent run at the words `0` and `1`, into which nothing but `1` is stored: once
    a word holds `1`, no later read finds `0` in it. -/
def scShape (y : Execution) : Prop :=
  ∀ (ia ib : Nat) (ha hb : Handle) (ea eb : Event) (aa ab : Option Nat) (da db : Nat),
    ia < ib → y.event ia = some (.access ha ea aa da) → y.event ib = some (.access hb eb ab db) →
    ea.loc = eb.loc → ea.loc < 2 → ea.kind.writes = true → ea.value = 1 →
    eb.kind.writes = false → eb.value ≠ 0

/-- The course predicate of `ThreadIsC` at context `c`, as a Bool. -/
def coursePred (c : Ctx) (e : Ev) : Bool :=
  !e.timing && (match e with
    | .crash => true
    | .crashWarm => true
    | _ => (e.ctx == c) && !e.ofHw)

theorem coursePred_iff (c : Ctx) (e : Ev) : coursePred c e = true ↔
    e.timing = false ∧ (e = .crash ∨ e = .crashWarm ∨ (e.ctx = c ∧ e.ofHw = false)) := by
  cases e <;> simp only [coursePred, Ev.timing, Ev.ctx, Ev.ofHw, Bool.not_eq_true,
    Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_true, Bool.and_false,
    Bool.false_and, beq_iff_eq, and_true, true_and, or_true,
    true_or, and_false, false_and, or_false, false_or, reduceCtorEq]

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
            exact ⟨i0, List.mem_cons_self, hg0⟩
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
            simp only [List.cons.injEq] at h
            obtain ⟨rfl, htail⟩ := h
            obtain ⟨j, hj, hgj⟩ := exists_of_filterMap_filter_singleton htail
            exact ⟨i0, List.mem_cons_self, j, List.mem_cons_of_mem i0 hj, hg0, hgj,
              hlt j hj⟩
          · rw [List.filter_cons_of_neg hp] at h
            obtain ⟨i, hi, j, hj, hgi, hgj, hij⟩ := ih hpair' h
            exact ⟨i, List.mem_cons_of_mem i0 hi, j, List.mem_cons_of_mem i0 hj, hgi, hgj, hij⟩

/-- The course of context `c` in `y`, computed. -/
def courseOf (y : Execution) (c : Ctx) : List Ev :=
  ((List.range y.size).filter fun i => ((y.event i).map (coursePred c)).getD false).filterMap
    fun i => (y.event i).map Ev.untimed

/-- Where every event has a value, mapping and collecting agree. -/
theorem map_event_eq {y : Execution} : ∀ l : List Nat, (∀ i ∈ l, ∃ e, y.event i = some e) →
    l.map (fun i => (y.event i).map Ev.untimed) = (l.filterMap (fun i => (y.event i).map Ev.untimed)).map some := by
  intro l hl
  induction l with
  | nil => rfl
  | cons i0 l ih =>
      obtain ⟨e, hev⟩ := hl i0 List.mem_cons_self
      simp only [List.map_cons, List.filterMap_cons, hev, Option.map_some]
      rw [ih (fun i hi => hl i (List.mem_cons_of_mem i0 hi))]

/-- The computed course is the course of `c`. -/
theorem threadIsC_courseOf {y : Execution} (hd : ∀ i e, y.event i = some e → i < y.size) (c : Ctx) :
    y.ThreadIsC Ev.untimed c (courseOf y c) := by
  have hmem : ∀ i, i ∈ (List.range y.size).filter (fun i => ((y.event i).map (coursePred c)).getD false) ↔
      ∃ e, y.event i = some e ∧ e.timing = false ∧
        (e = .crash ∨ e = .crashWarm ∨ (e.ctx = c ∧ e.ofHw = false)) := by
    intro i
    rw [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨-, h⟩
      cases hEv : y.event i with
      | none => rw [hEv] at h; cases h
      | some e => rw [hEv] at h; exact ⟨e, rfl, (coursePred_iff c e).mp h⟩
    · rintro ⟨e, hev, h⟩
      refine ⟨hd i e hev, ?_⟩
      rw [hev]
      exact (coursePred_iff c e).mpr h
  refine ⟨_, List.pairwise_lt_range.filter _, hmem, map_event_eq _ fun i hi => ?_⟩
  obtain ⟨e, hev, -⟩ := (hmem i).mp hi
  exact ⟨e, hev⟩

/-- Two events in the course of a context lie in that order in the execution. -/
theorem two_of_courseOf {y : Execution} {c : Ctx} {a b : Ev}
    (h : (courseOf y c).filter (fun e => !e.quietTick) = [a, b]) :
    ∃ i j ea eb, i < j ∧ y.event i = some ea ∧ y.event j = some eb ∧ ea.untimed = a ∧ eb.untimed = b := by
  obtain ⟨i, -, j, -, hi, hj, hij⟩ := exists_two_of_filterMap_filter (List.pairwise_lt_range.filter _) h
  obtain ⟨ea, hea, ha⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨eb, heb, hb⟩ := Option.map_eq_some_iff.mp hj
  exact ⟨i, j, ea, eb, hij, hea, heb, ha, hb⟩

/-- An event that is the store `scPut` up to its times. -/
theorem of_untimed_put {e : Ev} {c l : Nat} (h : e.untimed = scPut c l) :
    ∃ hh ev a d, e = .access hh ev a d ∧ ev.loc = l ∧ ev.kind.writes = true ∧ ev.value = 1 := by
  cases e with
  | access hh ev a d =>
      have h' := congrArg (fun e => match e with
        | .access _ ev _ _ => (ev.loc, ev.kind.writes, ev.value)
        | _ => (0, false, 0)) h
      exact ⟨hh, ev, a, d, rfl, congrArg (·.1) h', congrArg (·.2.1) h', congrArg (·.2.2) h'⟩
  | _ => cases h

/-- An event that is the read `scMiss` up to its times. -/
theorem of_untimed_miss {e : Ev} {c l : Nat} (h : e.untimed = scMiss c l) :
    ∃ hh ev a d, e = .access hh ev a d ∧ ev.loc = l ∧ ev.kind.writes = false ∧ ev.value = 0 := by
  cases e with
  | access hh ev a d =>
      have h' := congrArg (fun e => match e with
        | .access _ ev _ _ => (ev.loc, ev.kind.writes, ev.value)
        | _ => (0, true, 1)) h
      exact ⟨hh, ev, a, d, rfl, congrArg (·.1) h', congrArg (·.2.1) h', congrArg (·.2.2) h'⟩
  | _ => cases h

/-- Satisfiable: an execution with an outside write in which two contexts of the program miss each other's store, and
    no well-formed execution with the same threads of the program's contexts has the shape of a sequentially
    consistent run. -/
theorem scMcaRefuter_erfuellbar : ∃ x : Execution,
    ¬ x.NoOutsideWrites scOut ∧
    ∀ y, y.WellFormed → SameThreadsComm scOut x y → ¬ scShape y := by
  refine ⟨scBadX, fun hnw => ?_, fun y hyWF hcomm hshape => ?_⟩
  · have h1 := hnw 0 ⟨0, 0, true⟩ ⟨1, .write, 7, .rlx, 1, none, 1, 0, 0, {}, none, none⟩ none 0 rfl rfl
    exact absurd h1 (by decide)
  · have hdx : ∀ i e, scBadX.event i = some e → i < scBadX.size := fun i e h =>
      (List.getElem?_eq_some_iff.mp h).1
    have hdy : ∀ i e, y.event i = some e → i < y.size := fun i e h =>
      (hyWF.domain i).mp (by rw [h]; rfl)
    have h0 := hcomm 0 _ _ rfl (threadIsC_courseOf hdx 0) (threadIsC_courseOf hdy 0)
    have h2 := hcomm 2 _ _ rfl (threadIsC_courseOf hdx 2) (threadIsC_courseOf hdy 2)
    have e0 : (courseOf scBadX 0).filter (fun e => !e.quietTick) = [scPut 0 0, scMiss 0 1] := rfl
    have e2 : (courseOf scBadX 2).filter (fun e => !e.quietTick) = [scPut 2 1, scMiss 2 0] := rfl
    obtain ⟨i0, j0, a0, b0, h01, ha0, hb0, ua0, ub0⟩ := two_of_courseOf (h0.symm.trans e0)
    obtain ⟨i2, j2, a2, b2, h23, ha2, hb2, ua2, ub2⟩ := two_of_courseOf (h2.symm.trans e2)
    obtain ⟨_, _, _, _, rfl, l0, w0, v0⟩ := of_untimed_put ua0
    obtain ⟨_, _, _, _, rfl, l1, r1, z1⟩ := of_untimed_miss ub0
    obtain ⟨_, _, _, _, rfl, l2, w2, v2⟩ := of_untimed_put ua2
    obtain ⟨_, _, _, _, rfl, l3, r3, z3⟩ := of_untimed_miss ub2
    have k1 : ¬ i0 < j2 := fun hlt =>
      hshape i0 j2 _ _ _ _ _ _ _ _ hlt ha0 hb2 (l0.trans l3.symm) (lt_of_eq_of_lt l0 (by decide)) w0 v0 r3 z3
    have k2 : ¬ i2 < j0 := fun hlt =>
      hshape i2 j0 _ _ _ _ _ _ _ _ hlt ha2 hb0 (l2.trans l1.symm) (lt_of_eq_of_lt l2 (by decide)) w2 v2 r1 z1
    omega

end Gabbro.Core.Goal
