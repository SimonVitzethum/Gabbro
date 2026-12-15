module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Thread

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The ticks of context `0` in a prefix execution (NV:292): the tick predicate
  at an index below the length is the evenness of the index, and a prefix of
  length `2 * n` has exactly `n` ticks.
-/

theorem two_mul_mod_two (n : Nat) : (2 * n) % 2 = 0 :=
  Nat.mul_mod_right 2 n

open Classical in
theorem prefix_tick_decide {N i : Nat} (hi : i < N) :
    decide (∃ d rd, (prefixExec N).event i = some (.tick 0 d rd)) = decide (i % 2 = 0) := by
  rw [prefixExec_event hi]
  by_cases he : i % 2 = 0
  · rw [loopEv_even he]
    have hiff : (∃ d rd, some (Ev.tick 0 1 false) = some (Ev.tick 0 d rd)) ↔ i % 2 = 0 :=
      ⟨fun _ => he, fun _ => ⟨1, false, rfl⟩⟩
    simp only [hiff]
  · rw [loopEv_odd he]
    have hiff : (∃ d rd, some (Ev.touch 0 0 0) = some (Ev.tick 0 d rd)) ↔ i % 2 = 0 :=
      ⟨fun h => by
        obtain ⟨d, rd, hh⟩ := h
        simp only [Option.some.injEq, reduceCtorEq] at hh, fun hh => absurd hh he⟩
    simp only [hiff]

theorem actsOf_prefixExec (N : Nat) :
    (prefixExec N).actsOf 0 =
      ((List.range N).filter (fun i => decide (i % 2 = 0))).length := by
  simp only [Execution.actsOf, prefixExec_size]
  congr 1
  apply List.filter_congr
  intro i hi
  exact prefix_tick_decide (List.mem_range.mp hi)

theorem evenFilter_length (n : Nat) :
    ((List.range (2 * n)).filter (fun i => decide (i % 2 = 0))).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrange : List.range (2 * (n + 1)) = List.range (2 * n) ++ [2 * n, 2 * n + 1] := by
      have e1 : List.range (2 * (n + 1)) = List.range (2 * n + 1) ++ [2 * n + 1] :=
        List.range_succ (n := 2 * n + 1)
      have e2 : List.range (2 * n + 1) = List.range (2 * n) ++ [2 * n] :=
        List.range_succ (n := 2 * n)
      rw [e1, e2, List.append_assoc]
      rfl
    have hd1 : decide ((2 * n) % 2 = 0) = true := by
      simp only [decide_eq_true_eq]
      exact two_mul_mod_two n
    have hd2 : decide ((2 * n + 1) % 2 = 0) = false := by
      simp only [decide_eq_false_iff_not]
      exact mod2_succ (two_mul_mod_two n)
    have hd2' : ¬ decide ((2 * n + 1) % 2 = 0) = true := by
      intro hh
      rw [hd2] at hh
      cases hh
    have hf : List.filter (fun i => decide (i % 2 = 0)) [2 * n, 2 * n + 1] = [2 * n] := by
      rw [List.filter_cons_of_pos (p := fun i => decide (i % 2 = 0)) hd1,
        List.filter_cons_of_neg (p := fun i => decide (i % 2 = 0)) hd2', List.filter_nil]
    rw [hrange, List.filter_append, hf, List.length_append]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, ih]

theorem actsOf_prefixExec_even (n : Nat) : (prefixExec (2 * n)).actsOf 0 = n := by
  rw [actsOf_prefixExec, evenFilter_length]

end Gabbro.Core.Goal.M1.RefNamed
