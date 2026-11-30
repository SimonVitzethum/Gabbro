module

public import Core.Sicherheit.Base.Impl.System.Group.AllRulesGuaranteeAux
public import Core.Sicherheit.Base.Impl.System.Discharge.CoreConc

@[expose] public section

namespace Gabbro.Core.Base.Impl

example (s t : BaseSystem) (e : Option BaseEvent) (hr : keyCreateRule s e t) :
    match BaseEvent.toRefOpt e with
    | some step => refStepGood s.toRef step
    | none => True := by
  exact coreConcGuaranteeGood BName.keyCreate s t e hr

end Gabbro.Core.Base.Impl
