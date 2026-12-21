module

public import Core.Trusted.Proofs.Platform.S.SatisfiableSteps
public import Core.Trusted.Platform.S.Live
import Mathlib.Data.List.Basic

/- The S row-30 (partial reset) Portable refuter: a thread restarted by `resetDev` repeats its
   recorded operation, which no run on hardware with `noPartialReset` — equal in the eight fields
   `Portable` quantifies over — can repeat without a restart. Generic cons decomposition of
   `behaviour` first, then the rip invariant on the one-instruction image. -/

@[expose] public section

namespace Gabbro.Core.S

/-- `List.range (n + 1)` cons decomposition. -/
theorem range_succ_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc List.range (n + 1 + 1) = List.range (n + 1) ++ [n + 1] := by rw [List.range_succ]
      _ = (0 :: (List.range n).map (· + 1)) ++ [n + 1] := by rw [ih]
      _ = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := by rw [List.cons_append]
      _ = 0 :: ((List.range n ++ [n]).map (· + 1)) := by
          rw [List.map_append, List.map_singleton]
      _ = 0 :: (List.range (n + 1)).map (· + 1) := by rw [List.range_succ]

/-- `behaviour` of a cons trace: the head step's record (if any) followed by the tail's behaviour.
    All ingredients (`thread`, `ctx`, `stepRecord`, `op`) are pointwise in the indexed step. -/
theorem behaviour_cons {img : SImage} {x : SState × SEv} {rest : STrace} {c : Nat} :
    behaviour img (x :: rest) c =
      (match (match STrace.thread (x :: rest) 0 with
        | some k => if STrace.ctx (x :: rest) img 0 k = some c then
            stepRecord img (x :: rest) 0 else none
        | none => none) with
      | none => behaviour img rest c
      | some b => b :: behaviour img rest c) := by
  have hpt : ∀ i : Nat,
      (match STrace.thread (x :: rest) (i + 1) with
       | some k => if STrace.ctx (x :: rest) img (i + 1) k = some c then
           stepRecord img (x :: rest) (i + 1) else none
       | none => none) =
      (match STrace.thread rest i with
       | some k => if STrace.ctx rest img i k = some c then stepRecord img rest i else none
       | none => none) := by
    intro i
    simp only [STrace.thread, STrace.ctx, STrace.threadAt, stepRecord, STrace.op,
      List.getElem?_cons_succ]; rfl
  have hfun : (fun i => match STrace.thread (x :: rest) (i + 1) with
      | some k => if STrace.ctx (x :: rest) img (i + 1) k = some c then
          stepRecord img (x :: rest) (i + 1) else none
      | none => none) =
    (fun i => match STrace.thread rest i with
      | some k => if STrace.ctx rest img i k = some c then stepRecord img rest i else none
      | none => none) := funext hpt
  simp only [behaviour, List.length_cons, range_succ_cons, List.filterMap_cons,
    List.filterMap_map, Function.comp_apply]
  congr 2 <;> exact List.filterMap_congr (fun i _ => hpt i)

end Gabbro.Core.S
