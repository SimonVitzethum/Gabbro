module

public import Core.Trusted.Axiomatic.IdealB
import Mathlib.Tactic.IntervalCases

/- The mid grouping witness for machine B, split out of `LawfulB` for size. -/
namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Satisfiable: an answer arriving while an instruction is open stands in its unit — the send, the
answer after its effect, its tick and its touch group as one unit with the send as its visible step. -/
theorem implB_mid_grouping_erfuellbar :
    ∃ (x : Execution) (ls : List (Option (Ev × Bool))),
      IsUnit (implB (fun y => y = x) (fun _ => false) none) 0 [] ls
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩,
          Ev.touch 0 0 0] := by
  refine ⟨Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩,
      Ev.touch 0 0 0] (fun _ => 0) none,
    [some ((Ev.send 0 ⟨0, 0, 0⟩ 0 false none).untimed,
        (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).shown (fun _ => false) none []),
     some ((Ev.tick 0 1).untimed, (Ev.tick 0 1).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]),
     some ((Ev.recv 0 ⟨0, 0, 0⟩).untimed, (Ev.recv 0 ⟨0, 0, 0⟩).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1]),
     some ((Ev.touch 0 0 0).untimed, (Ev.touch 0 0 0).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩])], ?_⟩
  have h1 : (implB (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step []
      (some ((Ev.send 0 ⟨0, 0, 0⟩ 0 false none).untimed,
        (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).shown (fun _ => false) none []))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none] :=
    ⟨Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 1 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h2 : (implB (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]
      (some ((Ev.tick 0 1).untimed, (Ev.tick 0 1).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1] :=
    ⟨Ev.tick 0 1, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 2 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h3 : (implB (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1]
      (some ((Ev.recv 0 ⟨0, 0, 0⟩).untimed, (Ev.recv 0 ⟨0, 0, 0⟩).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1]))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩] :=
    ⟨Ev.recv 0 ⟨0, 0, 0⟩, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 3 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h4 : (implB (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1,
        Ev.recv 0 ⟨0, 0, 0⟩]
      (some ((Ev.touch 0 0 0).untimed, (Ev.touch 0 0 0).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩]))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩,
        Ev.touch 0 0 0] :=
    ⟨Ev.touch 0 0 0, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 4 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  refine ⟨.cons h1 (Or.inl ⟨rfl, rfl⟩) (.cons h2 (Or.inl ⟨rfl, rfl⟩)
    (.cons h3 (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
    (.cons h4 (Or.inl ⟨rfl, rfl⟩) (.nil _)))), List.cons_ne_nil _ _,
    ⟨1, VisCount.cons h1 (VisCount.cons h2 (VisCount.cons h3
      (VisCount.cons h4 (VisCount.nil _)))), Nat.le_refl _⟩, ?_⟩
  intro l u hs _
  obtain ⟨e, y, hy, hst, rfl, rfl⟩ := hs
  subst hy
  have h4i := hst 4 (show (4 : Nat) < 5 by omega)
  have hget : ([Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩,
        Ev.touch 0 0 0] ++ [e])[4]? = some e := rfl
  rw [hget] at h4i
  have hev : (Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1,
      Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none).event 4 = none := rfl
  rw [hev] at h4i
  simp only [Option.map_none, Option.map_some] at h4i
  cases h4i


end Gabbro.Core.IdealRun
