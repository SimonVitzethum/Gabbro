module

public import Core.Trusted.Proofs.K3.M1.RefNamed2.Deterministic286Text
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The race gadget for NV:286, read literally over `Execution`: two program contexts run the
  same code — load the word, branch on it, fall through to store `1`, spawn context `1`, load,
  send, stop; on the taken branch, load, send, stop. In trace A context `1` starts while the
  word is still `0`, so its course has six events (load, spawn, store, load, send, end); in
  trace B context `0` finishes first, so context `1` takes the branch and its course has four
  (load, load, send, end). Every load reads from a program store or from nothing, so no event
  is an input (`Execution.InputAt`) in either trace, the input views (all blank) agree, and the
  courses of context `1` differ in length: a renaming changes no length and no value, so
  `DeterministicRuns` over the two executions is refuted. Realising the two traces as
  `execsA` runs of a printed text (spawn and branch steps) is the remaining work for NV:286.
-/

/-- The handle of the race gadget: the cell at address `0`, generation `0`, read-only. -/
def r286raceH : Handle := ⟨0, 0, false⟩

/-- A load by context `c` of value `v` at word `0`, read from `rf`. -/
def r286raceLoad (c v : Nat) (rf : Option Nat) : Ev :=
  .access r286raceH ⟨c, .read, 0, .rlx, v, rf, 8, 0, 0⟩ none 0

/-- A store by context `c` of value `v` at word `0`. -/
def r286raceStore (c v : Nat) : Ev :=
  .access r286raceH ⟨c, .write, 0, .rlx, v, none, 8, 0, 0⟩ none 0

/-- A send of payload `1` by context `c`. -/
def r286raceSend (c : Ctx) : Ev :=
  .send c ⟨0, 0, 1⟩ 0 false none

/-- Trace A events: context `0` loads `0` and spawns `1`; context `1` runs the fall-through
    (stores `1`, loads `1`, sends); context `0` stores `1`, loads `1`, sends; both end. -/
def r286raceEvsA : List Ev :=
  [r286raceLoad 0 0 none, .spawn 0 1 0, r286raceLoad 1 0 none, .spawn 1 1 0,
    r286raceStore 1 1, r286raceLoad 1 1 (some 4), r286raceSend 1, .endCtx 1,
    r286raceStore 0 1, r286raceLoad 0 1 (some 8), r286raceSend 0, .endCtx 0]

/-- Trace B events: context `0` runs to its end first; context `1` then loads `1`, takes the
    branch, loads again, sends and ends. -/
def r286raceEvsB : List Ev :=
  [r286raceLoad 0 0 none, .spawn 0 1 0, r286raceStore 0 1, r286raceLoad 0 1 (some 2),
    r286raceSend 0, .endCtx 0, r286raceLoad 1 1 (some 2), r286raceLoad 1 1 (some 2),
    r286raceSend 1, .endCtx 1]

/-- Trace A as an execution with no outside party. -/
noncomputable def r286raceXA : Execution :=
  Execution.ofList r286raceEvsA (fun _ => 0) none

/-- Trace B as an execution with no outside party. -/
noncomputable def r286raceXB : Execution :=
  Execution.ofList r286raceEvsB (fun _ => 0) none

/-- The outside predicate of the race gadget: no context is outside. -/
def r286raceOutside : Ctx → Bool := fun _ => false

theorem r286raceEvsA_length : r286raceEvsA.length = 12 := rfl

theorem r286raceEvsB_length : r286raceEvsB.length = 10 := rfl

/-- In a crash-free execution every event is in start `0`. -/
theorem startOf_eq_zero_of_crashFree {evs : List Ev} {dom : Ctx → Nat}
    (hfree : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e ≠ Ev.crash) (i : Nat) :
    (Execution.ofList evs dom).startOf i = 0 := by
  have hev : ∀ k, (Execution.ofList evs dom).event k ≠ some Ev.crash := by
    intro k hk
    have h1 : (Execution.ofList evs dom).event k = evs[k]? := rfl
    rw [h1] at hk
    cases hke : evs[k]? with
    | none => rw [hke] at hk; cases hk
    | some e =>
      rw [hke] at hk
      exact hfree k e hke (Option.some.inj hk)
  simp only [Execution.startOf, decide_eq_true_eq, List.filter_eq_nil_iff,
    List.length_eq_zero_iff, not_and]
  exact fun k _ h1 => hev k h1

theorem r286raceA_crashFree : ∀ (i : Nat) (e : Ev), r286raceEvsA[i]? = some e → e ≠ Ev.crash := by
  intro i e hi
  by_cases hlt : i < 12
  · interval_cases i <;> intro hc <;> subst hc <;>
      simp only [r286raceEvsA, r286raceLoad, r286raceStore, r286raceSend, r286raceH,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        reduceCtorEq] at hi
  · have hnone : r286raceEvsA[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [r286raceEvsA_length]; omega)
    rw [hnone] at hi
    cases hi

theorem r286raceB_crashFree : ∀ (i : Nat) (e : Ev), r286raceEvsB[i]? = some e → e ≠ Ev.crash := by
  intro i e hi
  by_cases hlt : i < 10
  · interval_cases i <;> intro hc <;> subst hc <;>
      simp only [r286raceEvsB, r286raceLoad, r286raceStore, r286raceSend, r286raceH,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        reduceCtorEq] at hi
  · have hnone : r286raceEvsB[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [r286raceEvsB_length]; omega)
    rw [hnone] at hi
    cases hi

theorem r286raceA_event (i : Nat) : r286raceXA.event i = r286raceEvsA[i]? := rfl

theorem r286raceB_event (i : Nat) : r286raceXB.event i = r286raceEvsB[i]? := rfl

theorem r286raceA_startOf (i : Nat) : r286raceXA.startOf i = 0 :=
  startOf_eq_zero_of_crashFree r286raceA_crashFree i

theorem r286raceB_startOf (i : Nat) : r286raceXB.startOf i = 0 :=
  startOf_eq_zero_of_crashFree r286raceB_crashFree i

/-- No event of trace A is an input: loads read from program stores of the same start. -/
theorem r286raceA_not_input (i : Nat) : ¬ r286raceXA.InputAt r286raceOutside i := by
  by_cases hlt : i < 12
  · interval_cases i <;> intro h <;> simp only [Execution.InputAt] at h <;>
      rcases h with ⟨c, m, hm⟩ | ⟨c, v, hm⟩ |
        ⟨c, b, s, g, o, l, k, p, d, ly, hm, ho⟩ |
        ⟨c, s, l, k, p, d, ly, ex, hm, ho⟩ | ⟨e, hm, ho, hg⟩ | ⟨e, j, hm, hrf, hsrc⟩ <;>
      simp only [r286raceA_event, r286raceEvsA, r286raceLoad, r286raceStore,
        r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, reduceCtorEq] at hm <;>
      first
        | simp only [r286raceOutside, Bool.false_eq_true] at ho
        | (subst hm; simp only [Ev.ReadsFrom, Option.some.injEq, reduceCtorEq] at hrf <;>
           subst hrf <;>
           rcases hsrc with ⟨h', e', a', d', hj, ho⟩ | ⟨l, v, hj⟩ | hlt <;>
             first
               | simp only [r286raceOutside, Bool.false_eq_true] at ho
               | simp only [r286raceA_event, r286raceEvsA, r286raceLoad, r286raceStore,
                   r286raceSend, r286raceH, List.getElem?_cons_succ,
                   List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hj
               | simp only [r286raceA_startOf, lt_irrefl] at hlt)
  ·     have hnone : r286raceXA.event i = none :=
      List.getElem?_eq_none_iff.mpr (by rw [r286raceEvsA_length]; omega)
    simp only [Execution.InputAt, hnone, reduceCtorEq, not_false_eq_true, not_exists,
      false_and, or_false, exists_false]

/-- No event of trace B is an input. -/
theorem r286raceB_not_input (i : Nat) : ¬ r286raceXB.InputAt r286raceOutside i := by
  by_cases hlt : i < 10
  · interval_cases i <;> intro h <;> simp only [Execution.InputAt] at h <;>
      rcases h with ⟨c, m, hm⟩ | ⟨c, v, hm⟩ |
        ⟨c, b, s, g, o, l, k, p, d, ly, hm, ho⟩ |
        ⟨c, s, l, k, p, d, ly, ex, hm, ho⟩ | ⟨e, hm, ho, hg⟩ | ⟨e, j, hm, hrf, hsrc⟩ <;>
      simp only [r286raceB_event, r286raceEvsB, r286raceLoad, r286raceStore,
        r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, reduceCtorEq] at hm <;>
      first
        | simp only [r286raceOutside, Bool.false_eq_true] at ho
        | (subst hm; simp only [Ev.ReadsFrom, Option.some.injEq, reduceCtorEq] at hrf <;>
           subst hrf <;>
           rcases hsrc with ⟨h', e', a', d', hj, ho⟩ | ⟨l, v, hj⟩ | hlt <;>
             first
               | simp only [r286raceOutside, Bool.false_eq_true] at ho
               | simp only [r286raceB_event, r286raceEvsB, r286raceLoad, r286raceStore,
                   r286raceSend, r286raceH, List.getElem?_cons_succ,
                   List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hj
               | simp only [r286raceB_startOf, lt_irrefl] at hlt)
  ·     have hnone : r286raceXB.event i = none :=
      List.getElem?_eq_none_iff.mpr (by rw [r286raceEvsB_length]; omega)
    simp only [Execution.InputAt, hnone, reduceCtorEq, not_false_eq_true, not_exists,
      false_and, or_false, exists_false]

/-- A list mapped to `none` everywhere is a replicate. -/
theorem map_none_replicate (l : List Nat) (f : Nat → Option Ev)
    (hf : ∀ i ∈ l, f i = none) :
    l.map f = List.replicate l.length none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : f a = none := hf a List.mem_cons_self
    have hl : ∀ i ∈ l, f i = none := fun i hi => hf i (List.mem_cons_of_mem a hi)
    simp only [List.map_cons, List.length_cons, List.replicate_succ, ha]
    rw [ih hl]

end Gabbro.Core.Goal.M1.RefNamed
