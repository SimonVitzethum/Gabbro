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

example (s t : BaseSystem) (e : Option BaseEvent) (step : Ref.Step)
    (he : BaseEvent.toRefOpt e = some step) (hr : keyCreateRule s e t) :
    goodNoCrypto s.toRef step := by
  exact refGood_to_noCrypto (refGood_of_match he (coreConcGuaranteeGood BName.keyCreate s t e hr))

example (name : BName) (s t : BaseSystem) (e : Option BaseEvent) (hr : securityRules.rule name s e t) :
    GroupRuleGuarantee goodNoCrypto (securityRules.rule name) := by
  intro s' t' e' hr'
  cases he : BaseEvent.toRefOpt e' with
  | none => simp only [he]
  | some step =>
      simp only [he]
      cases name <;>
        simp only [securityRules, keyCreateRules, nonceCreateRules, wrapRules, measureRules,
          attestRules, eraseHighRules, GroupRules.rule, noRule] at hr' ⊢
      all_goals first
        | exact refGood_to_noCrypto (refGood_of_match he (coreConcGuaranteeGood BName.keyCreate s' t' e' hr'))
        | exact refGood_to_noCrypto (refGood_of_match he (coreConcGuaranteeGood BName.nonceCreate s' t' e' hr'))
        | exfalso; exact hr'

end Gabbro.Core.Base.Impl
