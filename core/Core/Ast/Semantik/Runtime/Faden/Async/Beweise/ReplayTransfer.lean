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

end Gabbro.Core.Ast.Semantik
