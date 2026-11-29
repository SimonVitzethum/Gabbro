module

public import Core.Ast.Declaration.AsyncExecutorLibrary
public import Core.Ast.Semantik.Runtime.Faden.Async.ExecutorSourceUnit

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine I

/-- A matched ideal replay transfers to the concrete run: the decoded commits
    agree at every cut and the concrete state agrees with the ideal state, so
    the observed epochs agree as well. -/
theorem asyncExecutorReplay_transfer (u : AsyncExecutorUnit capacity)
    {ideal : I.Lauf u.sourceMachine} {concrete : Maschine.Lauf u.sourceMachine}
    (matched : I.Laufabgleich concrete ideal)
    (pattern : AsyncExecutorReplay (u.commits ideal.zeit.spur)
      (fun tick => some (ideal.zeit.zustand tick).epoche)) :
    AsyncExecutorReplay (u.commits concrete.zeit.spur)
      (fun tick => (concrete.zeit.zustand tick).map Zustand.epoche) := by
  have sameTrace : u.commits concrete.zeit.spur = u.commits ideal.zeit.spur := by
    funext tick
    exact congrArg (fun cut => cut.map fun (_, op, reply) => (op, reply))
      (u.returnEffectMatches matched tick)
  have sameEpoch : (fun tick => (concrete.zeit.zustand tick).map Zustand.epoche) =
      (fun tick => some (ideal.zeit.zustand tick).epoche) := by
    funext tick
    simp only [u.sourceStateMatches matched tick, Option.map_some]
  rw [sameTrace, sameEpoch]
  exact pattern

/-- The concrete-replay duty is discharged by the library's matched replay
    witness; no weaker or degenerate run is used. -/
theorem asyncExecutorConcreteReplay_of_library (u : AsyncExecutorUnit capacity)
    (lib : AsyncExecutorLibraryAussage u) : AsyncExecutorConcreteReplayAussage u := by
  obtain ⟨ideal, concrete, _, valid, matched, pattern⟩ := lib.2.2.2.2
  refine ⟨ideal.umgebung, concrete, valid, ?_⟩
  exact asyncExecutorReplay_transfer u matched pattern

/-- Any unit satisfying the library statement also satisfies the joint
    satisfiability statement: acceptance, commit rules and epoch steps are
    its leading conjuncts, and the concrete replay follows from its last. -/
theorem asyncExecutorLibraryErfuellbar_of_library (u : AsyncExecutorUnit 0)
    (lib : AsyncExecutorLibraryAussage u) : AsyncExecutorLibraryErfuellbarAussage := by
  exact ⟨u, lib.1, lib.2.1, lib.2.2.1, asyncExecutorConcreteReplay_of_library u lib⟩

/-- The joint satisfiability statement reduces exactly to the satisfiability
    of the library statement; no separate witness construction is duplicated. -/
theorem asyncExecutorLibraryErfuellbar_of_library_existential
    (existenz : ∃ u : AsyncExecutorUnit 0, AsyncExecutorLibraryAussage u) :
    AsyncExecutorLibraryErfuellbarAussage := by
  obtain ⟨u, lib⟩ := existenz
  exact asyncExecutorLibraryErfuellbar_of_library u lib

end Gabbro.Core.Ast.Semantik
