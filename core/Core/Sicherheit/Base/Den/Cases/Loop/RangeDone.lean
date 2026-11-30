module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- An exhausted range iteration completes normally at the outer continuation: the start
    configuration is already the normal target, so the run is the identity run. -/
theorem denSound_rangeDone {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (name : Identifier) (bounds : RangeBounds) (current : Int)
    (fromStart : bounds.start ≤ current) (body : BBraced result (bounds.binding :: before))
    (env : DenEnv before) (past : bounds.stop < current) :
    DenSound (Den.rangeDone (functions := functions) name bounds current fromStart body env past) := by
  intro rest
  refine ⟨mk env.toEnv rest .running functions, ?_, ?_⟩
  · simp only [startOfSubject]
    rw [dif_neg (by omega)]
    exact .refl
  · simp only [DenTarget, Outcome.top]
    rfl

end Gabbro.Core.Base.Den

end
