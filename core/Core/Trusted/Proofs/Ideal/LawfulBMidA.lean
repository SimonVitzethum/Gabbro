module

public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Ideal.IdealSound
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort

/- The mid grouping witness for machine B, split out of `LawfulB` for size. -/

@[expose] public section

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
      recvSinceCrash, Ev.readsAnswer, List.foldl_cons, List.foldl_nil]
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
      openInstr, readsAnswerSinceCrash, recvSinceCrash, Ev.readsAnswer, List.foldl_cons,
      List.foldl_nil, decide_eq_false hnr]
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
