module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- An index-option binding installs its carrier local and pops the trailing done block. -/
theorem denSound_letOption {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {count : Nat} (mutable : Bool) (name : Identifier)
    (ordinary : ordinaryLocal name) (carrier : Identifier)
    (resolved : before.carrierCount carrier = some count) (initializer : OptionInitializer before count)
    (env : DenEnv before) :
    ∀ rest : BCont (⟨name, indexOptionType count, mutable, false, false⟩ :: before),
      ∃ c, BaseSteps (startOfSubject
          (DenSubject.core (result := result)
            (.letOption mutable name ordinary carrier resolved initializer) env)
          rest functions) c ∧
        DenTarget functions rest
          (.normal (DenEnv.ofEnv (Umgebung.erweitere env.toEnv
            ⟨name, indexOptionType count, mutable, false, false⟩
            (match initializer with
             | .absent => optionAbsent
             | .present expression fits =>
                 optionPresent (Wert.widen (exprType expression) (indexType _) fits
                   (expression.wert env.toEnv))))) : Outcome result
              (⟨name, indexOptionType count, mutable, false, false⟩ :: before)) c := by
  intro rest
  let binding : Binding := ⟨name, indexOptionType count, mutable, false, false⟩
  let carried : Wert (indexOptionType count) :=
    match initializer with
    | .absent => optionAbsent
    | .present expression fits =>
        optionPresent (Wert.widen (exprType expression) (indexType _) fits (expression.wert env.toEnv))
  apply Den.coreNormalSound env (.letOption mutable name ordinary carrier resolved initializer)
    (Umgebung.erweitere env.toEnv binding carried) rest
  unfold startOfSubject
  change Option.getD (stepCore env.toEnv functions
    (.letOption mutable name ordinary carrier resolved initializer)
    (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest)
    (mk env.toEnv BCont.nil .running functions) =
    mk (Umgebung.erweitere env.toEnv binding carried)
      (BCont.cons (BFrame.block (BBlock.done : BBlock result (binding :: before) (binding :: before))) rest)
      .running functions
  rfl

end Gabbro.Core.Base.Den

end
