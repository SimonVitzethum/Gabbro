module

public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Ideal.IdealSound
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort

/- The mid grouping witness for machine B, split out of `LawfulB` for size. -/
namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Satisfiable: an answer arriving while an instruction is open stands in its unit — the send, the
answer after its effect, its tick and its touch group as one unit with the send as its visible step. -/
theorem implB_mid_grouping_erfuellbar :
    ∃ (x : Execution) (ls : List (Option (Ev × Bool))),
      IsUnit (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = x) (fun _ => false) none) 0 [] ls
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩,
          Ev.touch 0 0 0] := by
  refine ⟨Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩,
      Ev.touch 0 0 0] (fun _ => 0) none,
    [some ((Ev.send 0 ⟨0, 0, 0⟩ 0 false none).untimed,
        (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).shown (fun _ => false) none []),
     some ((Ev.tick 0 1 false).untimed, (Ev.tick 0 1 false).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]),
     some ((Ev.recv 0 ⟨0, 0, 0⟩).untimed, (Ev.recv 0 ⟨0, 0, 0⟩).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false]),
     some ((Ev.touch 0 0 0).untimed, (Ev.touch 0 0 0).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩])], ?_⟩
  have h1 : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step []
      (some ((Ev.send 0 ⟨0, 0, 0⟩ 0 false none).untimed,
        (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).shown (fun _ => false) none []))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none] :=
    ⟨Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 1 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h2 : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]
      (some ((Ev.tick 0 1 false).untimed, (Ev.tick 0 1 false).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false] :=
    ⟨Ev.tick 0 1 false, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 2 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h3 : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false]
      (some ((Ev.recv 0 ⟨0, 0, 0⟩).untimed, (Ev.recv 0 ⟨0, 0, 0⟩).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false]))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩] :=
    ⟨Ev.recv 0 ⟨0, 0, 0⟩, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 3 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h4 : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false,
        Ev.recv 0 ⟨0, 0, 0⟩]
      (some ((Ev.touch 0 0 0).untimed, (Ev.touch 0 0 0).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩]))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩,
        Ev.touch 0 0 0] :=
    ⟨Ev.touch 0 0 0, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 4 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have hmid : (implB (⟨fun _ => none, fun _ => 0⟩ : Code)
        (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
          Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
        (fun _ => false) none).midCan
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false]
      (some ((Ev.recv 0 ⟨0, 0, 0⟩).untimed, (Ev.recv 0 ⟨0, 0, 0⟩).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false])) 0 = true := by
    have hnr : ¬ ReachReadsB (⟨fun _ => none, fun _ => 0⟩ : Code) 0 := by
      intro hpc
      have key : ∀ pc, ReachReadsB (⟨fun _ => none, fun _ => 0⟩ : Code) pc → False := by
        intro pc h
        induction h with
        | here hi _ => cases hi
        | step _ _ _ ih => exact ih
        | stepT _ _ ih => exact ih
      exact key 0 hpc
    dsimp only [implB, Ev.untimed, Ev.ctx, Ev.ofEnv, openInstr, readsAnswerSinceCrash,
      Ev.readsAnswer, List.foldl_cons, List.foldl_nil]
    letI := Classical.propDecidable (ReachReadsB (⟨fun _ => none, fun _ => 0⟩ : Code) 0)
    rw [decide_eq_false hnr]
    rfl
  have hnr : ¬ ReachReadsB (⟨fun _ => none, fun _ => 0⟩ : Code) 0 := by
    intro hpc
    have key : ∀ pc, ReachReadsB (⟨fun _ => none, fun _ => 0⟩ : Code) pc → False := by
      intro pc h
      induction h with
      | here hi _ => cases hi
      | step _ _ _ ih => exact ih
      | stepT _ _ ih => exact ih
    exact key 0 hpc
  refine ⟨List.cons_ne_nil _ _, ⟨_, UnitPath.cons h1 (Or.inl ⟨rfl, rfl⟩) (UnitPath.cons h2
    (Or.inl ⟨rfl, rfl⟩) (UnitPath.cons h3 (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩)
    (UnitPath.cons h4 (Or.inl ⟨rfl, rfl⟩) (.nil _)))), ?_⟩, ?_⟩
  · have hvS : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none) (fun _ => false) none).visible (some ((Ev.send 0 ⟨0, 0, 0⟩ 0 false none).untimed, (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).shown (fun _ => false) none []) : Option (Ev × Bool)) = true := rfl
    have hvT : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none) (fun _ => false) none).visible (some ((Ev.tick 0 1 false).untimed, (Ev.tick 0 1 false).shown (fun _ => false) none [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]) : Option (Ev × Bool)) = false := rfl
    have hvR : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none) (fun _ => false) none).visible (some ((Ev.recv 0 ⟨0, 0, 0⟩).untimed, (Ev.recv 0 ⟨0, 0, 0⟩).shown (fun _ => false) none [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false]) : Option (Ev × Bool)) = true := rfl
    have hvTo : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none) (fun _ => false) none).visible (some ((Ev.touch 0 0 0).untimed, (Ev.touch 0 0 0).shown (fun _ => false) none [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩]) : Option (Ev × Bool)) = false := rfl
    have hmS : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none) (fun _ => false) none).midCan [] (some ((Ev.send 0 ⟨0, 0, 0⟩ 0 false none).untimed, (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).shown (fun _ => false) none []) : Option (Ev × Bool)) 0 = false := rfl
    have hmT : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none) (fun _ => false) none).midCan [Ev.send 0 ⟨0, 0, 0⟩ 0 false none] (some ((Ev.tick 0 1 false).untimed, (Ev.tick 0 1 false).shown (fun _ => false) none [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]) : Option (Ev × Bool)) 0 = false := rfl
    have hmTo : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none) (fun _ => false) none).midCan [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩] (some ((Ev.touch 0 0 0).untimed, (Ev.touch 0 0 0).shown (fun _ => false) none [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩]) : Option (Ev × Bool)) 0 = false := rfl
    letI := Classical.propDecidable (ReachReadsB (⟨fun _ => none, fun _ => 0⟩ : Code) 0)
    simp only [implB, Ev.untimed, Ev.ctx, Ev.ofEnv, Ev.shown, visibleAfter,
      openInstr, readsAnswerSinceCrash, Ev.readsAnswer, List.foldl_cons, List.foldl_nil,
      decide_eq_false hnr]
    exact Nat.le_refl 1
  intro l u hs _
  obtain ⟨e, y, hy, hst, rfl, rfl⟩ := hs
  subst hy
  have h4i := hst 4 (show (4 : Nat) < 5 by omega)
  have hget : ([Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.recv 0 ⟨0, 0, 0⟩,
        Ev.touch 0 0 0] ++ [e])[4]? = some e := rfl
  rw [hget] at h4i
  have hev : (Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false,
      Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none).event 4 = none := rfl
  rw [hev] at h4i
  simp only [Option.map_none, Option.map_some] at h4i
  cases h4i


end Gabbro.Core.IdealRun

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
open Gabbro.Core.IdealRun

/-- Satisfiable: the pair of executions `[endCtx 0, tick, touch, recv 0 m]` and `[endCtx 0, tick, touch]`
both are complete and crash-free, their inputs agree (`θ = id`, the trailing answer is an input at the
end of the view), and as a two-run execution set they satisfy `DeterministicRuns`: both courses are
`[endCtx 0]`, since a course ends at its context's end and the later answer is input without course
effect. -/
theorem trailingRecv_erfuellbar :
    ∃ x y : Execution,
      x = Execution.ofList [Ev.endCtx 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.recv 0 ⟨0, 0, 0⟩]
          (fun _ => 0) ∧
      y = Execution.ofList [Ev.endCtx 0, Ev.tick 0 1 false, Ev.touch 0 0 0] (fun _ => 0) ∧
      x.Complete (fun _ => false) ∧ y.Complete (fun _ => false) ∧
      (∀ i, x.event i ≠ some .crash) ∧ (∀ i, y.event i ≠ some .crash) ∧
      InputsAgree (fun _ => false) x y 0 id ∧
      DeterministicRuns (fun z => z = x ∨ z = y) (fun _ => false) := by
  set x : Execution := Execution.ofList [Ev.endCtx 0, Ev.tick 0 1 false, Ev.touch 0 0 0,
    Ev.recv 0 ⟨0, 0, 0⟩] (fun _ => 0) with hxdef
  set y : Execution := Execution.ofList [Ev.endCtx 0, Ev.tick 0 1 false, Ev.touch 0 0 0]
    (fun _ => 0) with hydef
  have he0 : x.event 0 = some (Ev.endCtx 0) := rfl
  have he1 : x.event 1 = some (Ev.tick 0 1 false) := rfl
  have he2 : x.event 2 = some (Ev.touch 0 0 0) := rfl
  have he3 : x.event 3 = some (Ev.recv 0 ⟨0, 0, 0⟩) := rfl
  have hf0 : y.event 0 = some (Ev.endCtx 0) := rfl
  have hf1 : y.event 1 = some (Ev.tick 0 1 false) := rfl
  have hf2 : y.event 2 = some (Ev.touch 0 0 0) := rfl
  have henx : ∀ i, 4 ≤ i → x.event i = none := fun i hi =>
    List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  have heny : ∀ i, 3 ≤ i → y.event i = none := fun i hi =>
    List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  have hcrx : ∀ k, x.event k ≠ some .crash := by
    intro k hk
    by_cases hk4 : k < 4
    · interval_cases k <;> simp only [he0, he1, he2, he3] at hk <;> cases hk
    · rw [henx k (by omega)] at hk; cases hk
  have hcry : ∀ k, y.event k ≠ some .crash := by
    intro k hk
    by_cases hk3 : k < 3
    · interval_cases k <;> simp only [hf0, hf1, hf2] at hk <;> cases hk
    · rw [heny k (by omega)] at hk; cases hk
  have hsx : ∀ i, x.startOf i = 0 := fun i => startOf_eq_zero hcrx i
  have hsy : ∀ i, y.startOf i = 0 := fun i => startOf_eq_zero hcry i
  have hcandy : ∀ c n i, y.CourseCand (fun _ => false) c n i ↔
      (c = 0 ∧ n = 0 ∧ (i = 0 ∨ i = 1)) := by
    intro c n i
    by_cases hi : i < 3
    · interval_cases i
      · constructor
        · rintro ⟨e, he, hctx, -, -, hs⟩
          rw [hf0] at he
          have hrfl : e = Ev.endCtx 0 := Option.some.inj he.symm
          subst hrfl
          refine ⟨?_, ?_, Or.inl rfl⟩
          · rcases hctx with h | h
            · exact h.symm
            · cases h.2
          · rw [hsy 0] at hs; exact hs.symm
        · rintro ⟨rfl, rfl, -⟩
          exact ⟨Ev.endCtx 0, hf0, Or.inl rfl, rfl, rfl, hsy 0⟩
      · constructor
        · rintro ⟨e, he, hctx, -, -, hs⟩
          rw [hf1] at he
          have hrfl : e = Ev.tick 0 1 false := Option.some.inj he.symm
          subst hrfl
          refine ⟨?_, ?_, Or.inr rfl⟩
          · rcases hctx with h | h
            · exact h.symm
            · cases h.2
          · rw [hsy 1] at hs; exact hs.symm
        · rintro ⟨rfl, rfl, -⟩
          exact ⟨Ev.tick 0 1 false, hf1, Or.inl rfl, rfl, rfl, hsy 1⟩
      · constructor
        · rintro ⟨e, he, -, -, ht, -⟩
          rw [hf2] at he
          have hrfl : e = Ev.touch 0 0 0 := Option.some.inj he.symm
          subst hrfl
          cases ht
        · rintro ⟨-, -, h⟩
          rcases h with h | h <;> omega
    · constructor
      · rintro ⟨e, he, -⟩
        rw [heny i (by omega)] at he; cases he
      · rintro ⟨-, -, h⟩
        rcases h with rfl | rfl <;> omega
  have hcandx : ∀ c n i, x.CourseCand (fun _ => false) c n i ↔
      (c = 0 ∧ n = 0 ∧ (i = 0 ∨ i = 1 ∨ i = 3)) := by
    intro c n i
    by_cases hi3 : i = 3
    · subst hi3
      constructor
      · rintro ⟨e, he, hctx, -, -, hs⟩
        rw [he3] at he
        have hrfl : e = Ev.recv 0 ⟨0, 0, 0⟩ := Option.some.inj he.symm
        subst hrfl
        refine ⟨?_, ?_, Or.inr (Or.inr rfl)⟩
        · rcases hctx with h | h
          · exact h.symm
          · cases h.2
        · rw [hsx 3] at hs; exact hs.symm
      · rintro ⟨rfl, rfl, -⟩
        exact ⟨Ev.recv 0 ⟨0, 0, 0⟩, he3, Or.inl rfl, rfl, rfl, hsx 3⟩
    · by_cases hi : i < 3
      · have hieq : x.event i = y.event i := by
          interval_cases i <;> simp only [he0, he1, he2, hf0, hf1, hf2]
        have htr : x.CourseCand (fun _ => false) c n i ↔ y.CourseCand (fun _ => false) c n i := by
          constructor
          · rintro ⟨e, he, hctx, ho, ht, hs⟩
            refine ⟨e, ?_, hctx, ho, ht, ?_⟩
            · rw [← hieq]; exact he
            · rw [hsy i]; rw [hsx i] at hs; exact hs
          · rintro ⟨e, he, hctx, ho, ht, hs⟩
            refine ⟨e, ?_, hctx, ho, ht, ?_⟩
            · rw [hieq]; exact he
            · rw [hsx i]; rw [hsy i] at hs; exact hs
        rw [htr, hcandy]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          rcases h3 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro ⟨h1, h2, h3⟩
          rcases h3 with rfl | rfl | rfl
          · exact ⟨h1, h2, Or.inl rfl⟩
          · exact ⟨h1, h2, Or.inr rfl⟩
          · omega
      · constructor
        · rintro ⟨e, he, -⟩
          rw [henx i (by omega)] at he; cases he
        · rintro ⟨-, -, h⟩
          rcases h with rfl | rfl | rfl <;> omega
  have hincx : ∀ c n i, x.InCourse (fun _ => false) c n i ↔ (c = 0 ∧ n = 0 ∧ i = 0) := by
    intro c n i
    constructor
    · rintro ⟨hcand, hend⟩
      obtain ⟨rfl, rfl, hdisj⟩ := (hcandx c n i).mp hcand
      refine ⟨rfl, rfl, ?_⟩
      rcases hdisj with rfl | rfl | rfl
      · rfl
      · exact absurd he0 (hend 0 (by omega) (hsx 0))
      · exact absurd he0 (hend 0 (by omega) (hsx 0))
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨(hcandx 0 0 0).mpr ⟨rfl, rfl, Or.inl rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  have hincy : ∀ c n i, y.InCourse (fun _ => false) c n i ↔ (c = 0 ∧ n = 0 ∧ i = 0) := by
    intro c n i
    constructor
    · rintro ⟨hcand, hend⟩
      obtain ⟨rfl, rfl, hdisj⟩ := (hcandy c n i).mp hcand
      refine ⟨rfl, rfl, ?_⟩
      rcases hdisj with rfl | rfl
      · rfl
      · exact absurd hf0 (hend 0 (by omega) (hsy 0))
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨(hcandy 0 0 0).mpr ⟨rfl, rfl, Or.inl rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  have hnoinput : ∀ (z : Execution) (i : Nat) (e : Ev), z.event i = some e →
      (e = Ev.endCtx 0 ∨ e = Ev.tick 0 1 false ∨ e = Ev.touch 0 0 0) →
      ¬ z.InputAt (fun _ => false) i := by
    intro z i e he hi h
    rcases hi with rfl | rfl | rfl <;>
      rcases h with ⟨c, m, he1⟩ | ⟨c, v, he1⟩ | ⟨c, b, s, g, o, l, k, p, d, ly, _, he1⟩ |
        ⟨c, s, l, k, p, d, ly, ex, he1⟩ | ⟨e', he1, -, hg⟩ | ⟨e', j, he1, hread, -⟩ <;>
      rw [he] at he1 <;>
      first | (have hrfl := Option.some.inj he1.symm; subst hrfl; obtain ⟨w, hw⟩ := hg; exact False.elim hw) |
        (cases he1; simp only [Ev.ReadsFrom] at hread) | cases he1
  have hinpx : ∀ i, x.InputAt (fun _ => false) i ↔ i = 3 := by
    intro i
    by_cases hi : i < 4
    · interval_cases i
      · constructor
        · intro h
          exact absurd h (hnoinput x 0 (Ev.endCtx 0) he0 (Or.inl rfl))
        · intro h; omega
      · constructor
        · intro h
          exact absurd h (hnoinput x 1 (Ev.tick 0 1 false) he1 (Or.inr (Or.inl rfl)))
        · intro h; omega
      · constructor
        · intro h
          exact absurd h (hnoinput x 2 (Ev.touch 0 0 0) he2 (Or.inr (Or.inr rfl)))
        · intro h; omega
      · constructor
        · intro _
          rfl
        · intro _
          exact Or.inl ⟨0, ⟨0, 0, 0⟩, he3⟩
    · constructor
      · intro h
        rcases h with ⟨c, m, he⟩ | ⟨c, v, he⟩ | ⟨c, b, s, g, o, l, k, p, d, ly, _, he⟩ |
          ⟨c, s, l, k, p, d, ly, ex, he⟩ | ⟨e, he, -, -, hread⟩ | ⟨e, j, he, hread, -⟩ <;>
          rw [henx i (by omega)] at he <;> cases he
      · intro h; omega
  have hinpy : ∀ i, ¬ y.InputAt (fun _ => false) i := by
    intro i h
    by_cases hi : i < 3
    · interval_cases i
      · exact hnoinput y 0 (Ev.endCtx 0) hf0 (Or.inl rfl) h
      · exact hnoinput y 1 (Ev.tick 0 1 false) hf1 (Or.inr (Or.inl rfl)) h
      · exact hnoinput y 2 (Ev.touch 0 0 0) hf2 (Or.inr (Or.inr rfl)) h
    · rcases h with ⟨c, m, he⟩ | ⟨c, v, he⟩ | ⟨c, b, s, g, o, l, k, p, d, ly, _, he⟩ |
        ⟨c, s, l, k, p, d, ly, ex, he⟩ | ⟨e, he, -, -, hread⟩ | ⟨e, j, he, hread, -⟩ <;>
        rw [heny i (by omega)] at he <;> cases he
  have hviewx : ∀ c n vs, x.InputViewIn (fun _ => false) c n vs →
      vs = if c = 0 ∧ n = 0 then [none, some (Ev.recv 0 ⟨0, 0, 0⟩)] else [] := by
    intro c n vs hv
    obtain ⟨is, hp, hm, hmap⟩ := hv
    by_cases hc : c = 0 ∧ n = 0
    · have his : is = [0, 3] := by
        apply hp.eq_of_mem_iff (List.pairwise_cons.mpr
          ⟨fun a ha => by simp only [List.mem_singleton] at ha; omega,
            List.pairwise_cons.mpr ⟨fun a ha => absurd ha List.not_mem_nil, List.Pairwise.nil⟩⟩)
        intro a
        have h1 := hm a
        constructor
        · intro ha
          have ha' := h1.mp ha
          rcases ha'.2 with hinc | hinput
          · have h0 := ((hincx c n a).mp hinc).2.2
            simp only [List.mem_cons]
            exact Or.inl h0
          · have h3 := (hinpx a).mp hinput
            simp only [List.mem_cons]
            exact Or.inr (Or.inl h3)
        · intro ha
          simp only [List.mem_cons] at ha
          apply h1.mpr
          rcases ha with rfl | rfl | ha
          · exact ⟨(hcandx c n 0).mpr ⟨hc.1, hc.2, Or.inl rfl⟩,
              Or.inl ((hincx c n 0).mpr ⟨hc.1, hc.2, rfl⟩)⟩
          · exact ⟨(hcandx c n 3).mpr ⟨hc.1, hc.2, Or.inr (Or.inr rfl)⟩,
              Or.inr ((hinpx 3).mpr rfl)⟩
          · exact absurd ha List.not_mem_nil
      rw [if_pos hc]
      rw [his] at hmap
      rw [← hmap]
      simp only [List.map_cons, List.map_nil]
      rw [if_neg (fun h => absurd ((hinpx 0).mp h) (by omega)), if_pos ((hinpx 3).mpr rfl), he3]
      rfl
    · have his : is = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have ha' := (hm a).mp ha
        rcases ha'.2 with hinc | hinput
        · exact hc ⟨((hincx c n a).mp hinc).1, ((hincx c n a).mp hinc).2.1⟩
        · have h3 := (hinpx a).mp hinput
          subst h3
          exact hc ⟨((hcandx c n 3).mp ha'.1).1, ((hcandx c n 3).mp ha'.1).2.1⟩
      rw [if_neg hc]
      rw [his] at hmap
      exact hmap.symm
  have hviewy : ∀ c n vs, y.InputViewIn (fun _ => false) c n vs →
      vs = if c = 0 ∧ n = 0 then [none] else [] := by
    intro c n vs hv
    obtain ⟨is, hp, hm, hmap⟩ := hv
    by_cases hc : c = 0 ∧ n = 0
    · have his : is = [0] := by
        apply hp.eq_of_mem_iff (List.pairwise_cons.mpr
          ⟨fun a ha => absurd ha List.not_mem_nil, List.Pairwise.nil⟩)
        intro a
        constructor
        · intro ha
          have ha' := (hm a).mp ha
          rcases ha'.2 with hinc | hinput
          · have h0 := ((hincy c n a).mp hinc).2.2
            simp only [List.mem_singleton, h0]
          · exact absurd hinput (hinpy a)
        · intro ha
          simp only [List.mem_singleton] at ha
          subst ha
          exact (hm 0).mpr ⟨(hcandy c n 0).mpr ⟨hc.1, hc.2, Or.inl rfl⟩,
            Or.inl ((hincy c n 0).mpr ⟨hc.1, hc.2, rfl⟩)⟩
      rw [if_pos hc]
      rw [his] at hmap
      rw [← hmap]
      simp only [List.map_cons, List.map_nil]
      rw [if_neg (hinpy 0)]
    · have his : is = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have ha' := (hm a).mp ha
        rcases ha'.2 with hinc | hinput
        · exact hc ⟨((hincy c n a).mp hinc).1, ((hincy c n a).mp hinc).2.1⟩
        · exact absurd hinput (hinpy a)
      rw [if_neg hc]
      rw [his] at hmap
      exact hmap.symm
  have hagree_all : ∀ (a b : Execution), (a = x ∨ a = y) → (b = x ∨ b = y) → ∀ n,
      InputsAgree (fun _ => false) a b n id := by
    intro a b ha hb n
    refine ⟨Function.injective_id, ?_⟩
    intro c vs vs' hva hvb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [hviewx c n vs hva, hviewx c n vs' hvb]
      by_cases hc : c = 0 ∧ n = 0
      · rw [if_pos hc]
        exact Or.inl ⟨[], by rw [List.append_nil]; rfl⟩
      · rw [if_neg hc]
        exact Or.inl ⟨[], by rw [List.append_nil]; rfl⟩
    · rw [hviewx c n vs hva, hviewy c n vs' hvb]
      by_cases hc : c = 0 ∧ n = 0
      · rw [if_pos hc, if_pos hc]
        exact Or.inr ⟨[some (Ev.recv 0 ⟨0, 0, 0⟩)], rfl⟩
      · rw [if_neg hc, if_neg hc]
        exact Or.inl ⟨[], List.append_nil _⟩
    · rw [hviewy c n vs hva, hviewx c n vs' hvb]
      by_cases hc : c = 0 ∧ n = 0
      · rw [if_pos hc, if_pos hc]
        exact Or.inl ⟨[some (Ev.recv 0 ⟨0, 0, 0⟩)], rfl⟩
      · rw [if_neg hc, if_neg hc]
        exact Or.inl ⟨[], List.append_nil _⟩
    · rw [hviewy c n vs hva, hviewy c n vs' hvb]
      by_cases hc : c = 0 ∧ n = 0
      · rw [if_pos hc]
        exact Or.inl ⟨[], by rw [List.append_nil]; rfl⟩
      · rw [if_neg hc]
        exact Or.inl ⟨[], by rw [List.append_nil]; rfl⟩
  have hagree : ∀ n, InputsAgree (fun _ => false) x y n id :=
    fun n => hagree_all x y (Or.inl rfl) (Or.inr rfl) n
  have hcompx : x.Complete (fun _ => false) := by
    intro c _ h
    obtain ⟨i, e, he, hctx, -⟩ := h
    have hc0 : c = 0 := by
      by_cases hi : i < 4
      · interval_cases i <;> simp only [he0, he1, he2, he3] at he <;>
          rw [← Option.some.inj he] at hctx <;> exact hctx.symm
      · rw [henx i (by omega)] at he; cases he
    subst hc0
    exact ⟨0, Or.inl he0⟩
  have hcompy : y.Complete (fun _ => false) := by
    intro c _ h
    obtain ⟨i, e, he, hctx, -⟩ := h
    have hc0 : c = 0 := by
      by_cases hi : i < 3
      · interval_cases i <;> simp only [hf0, hf1, hf2] at he <;>
          rw [← Option.some.inj he] at hctx <;> exact hctx.symm
      · rw [heny i (by omega)] at he; cases he
    subst hc0
    exact ⟨0, Or.inl hf0⟩
  have hcoursetr : ∀ (a b : Execution),
      (∀ c n i, a.InCourse (fun _ => false) c n i ↔ b.InCourse (fun _ => false) c n i) →
      (∀ c n i, a.InCourse (fun _ => false) c n i → a.event i = b.event i) →
      ∀ (c n : Nat) (es : List Ev), a.CourseIn (fun _ => false) c n es →
        b.CourseIn (fun _ => false) c n es := by
    intro a b hinc hev c n es hc
    obtain ⟨is, hp, hm, hmap⟩ := hc
    refine ⟨is, hp, fun i => (hm i).trans (hinc c n i), ?_⟩
    rw [← hmap]
    apply List.map_congr_left
    intro i hi
    rw [hev c n i ((hm i).mp hi)]
  have hcoursexy : ∀ (c n : Nat) (es : List Ev),
      x.CourseIn (fun _ => false) c n es → y.CourseIn (fun _ => false) c n es :=
    hcoursetr x y (fun c n i => (hincx c n i).trans (hincy c n i).symm)
      (fun c n i hi => by
        have h0 := ((hincx c n i).mp hi).2.2; subst h0; rw [he0, hf0])
  have hcourseyx : ∀ (c n : Nat) (es : List Ev),
      y.CourseIn (fun _ => false) c n es → x.CourseIn (fun _ => false) c n es :=
    hcoursetr y x (fun c n i => (hincy c n i).trans (hincx c n i).symm)
      (fun c n i hi => by
        have h0 := ((hincy c n i).mp hi).2.2; subst h0; rw [hf0, he0])
  have hren : ∀ (z : Execution),
      (∀ c n i, z.InCourse (fun _ => false) c n i ↔ (c = 0 ∧ n = 0 ∧ i = 0)) →
      z.event 0 = some (Ev.endCtx 0) →
      ∀ (c n : Nat) (es : List Ev), z.CourseIn (fun _ => false) c n es →
        es.map (Ev.renamed id) = es := by
    intro z hinc hz c n es hc
    obtain ⟨is, hp, hm, hmap⟩ := hc
    have hcong : es.map (Ev.renamed id) = es.map id := by
      apply List.map_congr_left
      intro e he
      have hsome : some e ∈ is.map (fun i => (z.event i).map Ev.untimed) := by
        rw [hmap]; exact List.mem_map.mpr ⟨e, he, rfl⟩
      obtain ⟨i, hi, hie⟩ := List.mem_map.mp hsome
      have h0 := ((hinc c n i).mp ((hm i).mp hi)).2.2
      subst h0
      rw [hz] at hie
      have hrfl : e = Ev.endCtx 0 := Option.some.inj hie.symm
      rw [hrfl]
      rfl
    rw [hcong, List.map_id]
  have hrenx : ∀ (c n : Nat) (es : List Ev), x.CourseIn (fun _ => false) c n es →
      es.map (Ev.renamed id) = es := hren x hincx he0
  have hreny : ∀ (c n : Nat) (es : List Ev), y.CourseIn (fun _ => false) c n es →
      es.map (Ev.renamed id) = es := hren y hincy hf0
  have hdet : DeterministicRuns (fun z => z = x ∨ z = y) (fun _ => false) := by
    intro x' y' hx' hy' n _
    refine ⟨id, hagree_all x' y' hx' hy' n, ?_⟩
    intro c es es' hc1 hc2
    have heq : es.map (Ev.renamed id) = es' := by
      rcases hx' with rfl | rfl
      · rcases hy' with rfl | rfl
        · rw [hrenx c n es hc1]; exact courseIn_unique hc1 hc2
        · rw [hrenx c n es hc1]; exact courseIn_unique hc1 (hcourseyx c n es' hc2)
      · rcases hy' with rfl | rfl
        · rw [hreny c n es hc1]; exact courseIn_unique (hcourseyx c n es hc1) hc2
        · rw [hreny c n es hc1]; exact courseIn_unique hc1 hc2
    exact ⟨Or.inl ⟨[], by rw [heq, List.append_nil]⟩, fun _ _ _ _ => heq⟩
  exact ⟨x, y, rfl, rfl, hcompx, hcompy, hcrx, hcry, hagree 0, hdet⟩

end Gabbro.Core.Axiomatic
