module

public import Core.Trusted.Reading

/- The statement that machine B admits at least what machine A runs; it is proved in `AB.Agree.All`. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Every run of A that keeps A's guarantees, crashes included, read as events, is an execution of B of the
    same code under the same hardware choice and the same durable region: B admits at least what A runs. -/
def ARunsAreBExecutionsStatement : Prop :=
  ∀ (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (dur : Option (Nat × Nat))
    (es : List (Option CEv)) (u : CSys),
    ReachesBy (CStep code decl hw) (codeInit code dom dur) es u →
    RunGuarantees decl (State.empty dom dur) (emitted CEv.emit es) hw →
    hw.dmaCoherent = true →
    ExecutionOf code hw decl.outside decl.device decl.clearance dom
      (Execution.ofList (readRun (State.empty dom dur) [] (emitted CEv.emit es)) dom dur)

end Gabbro.Core.AB
