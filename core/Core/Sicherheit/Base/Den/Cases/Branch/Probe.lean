module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

theorem probe_arms {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {allow : Bool} {labels : List Identifier}
    {payloads : List (Option (Ty .value))} (index : Nat) (payload : Option DenValue)
    (arms : BVariantArms result before allow labels payloads) (env : DenEnv before)
    {out : Outcome result before} (h : Den functions (DenSubject.arms index payload arms env) out) :
    DenSound h := by
  induction h <;> skip

theorem probe_narrow {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (source : Local before (.int lo hi))
    (visible : source.visible) (publicSource : source.binding.secret = false)
    (lower upper : Int) (ordered : lower ≤ upper) (failure : NarrowFailure result before)
    (env : DenEnv before)
    {out : Outcome result (narrowBinding source lower upper :: before)}
    (h : Den functions (DenSubject.core
      (.narrowElse source visible publicSource lower upper ordered failure) env) out) :
    DenSound h := by
  induction h <;> skip

end Gabbro.Core.Base.Den

end
