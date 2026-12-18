module

public import Core.Trusted.Proofs.K3.Goal.FreeInoutGuaranteesA
public import Core.Trusted.Proofs.K3.M1.Conc.Session.GuaranteesA
public import Core.Trusted.Proofs.K3.M1.Conc.Session.Rows

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Inout

/-!
  The free-start A guarantees at `p_sessA` and `p_sessB`: both bodies are the ask-once
  body at base `4`, so the session facts convert field by field into ask-once facts at
  base `4` (the two extra ask-once fields are the device list and the fault-free rows
  fact of the session texts), and the ask-once free-start theorem applies verbatim.
-/

/-- The ask-once facts of `p_sessA` at base `4`, from its session facts. -/
theorem inoutFacts_p_sessA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    InoutFacts M p_sessA 4 :=
  { codeEq := (sessFacts_p_sessA hE).codeEq
    entryEq := (sessFacts_p_sessA hE).entryEq
    instrAsk := (sessFacts_p_sessA hE).instrAsk
    instrTake := (sessFacts_p_sessA hE).instrTake
    instrMsg := (sessFacts_p_sessA hE).instrMsg
    instrSend := (sessFacts_p_sessA hE).instrSend
    instrJump := (sessFacts_p_sessA hE).instrJump
    instrCases := (sessFacts_p_sessA hE).instrCases
    instrNoneAbove := (sessFacts_p_sessA hE).instrNoneAbove
    instrNoneBelow := (sessFacts_p_sessA hE).instrNoneBelow
    outsideF := (sessFacts_p_sessA hE).outsideF
    qlabelF := (sessFacts_p_sessA hE).qlabelF
    protocolF := (sessFacts_p_sessA hE).protocolF
    reachF := (sessFacts_p_sessA hE).reachF
    budgetF := (sessFacts_p_sessA hE).budgetF
    memLimitF := (sessFacts_p_sessA hE).memLimitF
    holdLimitF := (sessFacts_p_sessA hE).holdLimitF
    recoverF := (sessFacts_p_sessA hE).recoverF
    constDurationF := (sessFacts_p_sessA hE).constDurationF
    deterministicF := (sessFacts_p_sessA hE).deterministicF
    faultsF := (sessFacts_p_sessA hE).faultsF
    randomF := (sessFacts_p_sessA hE).randomF
    endsF := (sessFacts_p_sessA hE).endsF
    terminatesF := (sessFacts_p_sessA hE).terminatesF
    expectedF := (sessFacts_p_sessA hE).expectedF
    privacyF := (sessFacts_p_sessA hE).privacyF
    guessF := (sessFacts_p_sessA hE).guessF
    shareF := (sessFacts_p_sessA hE).shareF
    domainsF := (sessFacts_p_sessA hE).domainsF
    durableF := (sessFacts_p_sessA hE).durableF
    devicesF := pSessA_devices
    rowsFF := fun h hr => pSessA_rowsHold_faultfree hE hr }

/-- The ask-once facts of `p_sessB` at base `4`, from its session facts. -/
theorem inoutFacts_p_sessB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    InoutFacts M p_sessB 4 :=
  { codeEq := (sessFacts_p_sessB hE).codeEq
    entryEq := (sessFacts_p_sessB hE).entryEq
    instrAsk := (sessFacts_p_sessB hE).instrAsk
    instrTake := (sessFacts_p_sessB hE).instrTake
    instrMsg := (sessFacts_p_sessB hE).instrMsg
    instrSend := (sessFacts_p_sessB hE).instrSend
    instrJump := (sessFacts_p_sessB hE).instrJump
    instrCases := (sessFacts_p_sessB hE).instrCases
    instrNoneAbove := (sessFacts_p_sessB hE).instrNoneAbove
    instrNoneBelow := (sessFacts_p_sessB hE).instrNoneBelow
    outsideF := (sessFacts_p_sessB hE).outsideF
    qlabelF := (sessFacts_p_sessB hE).qlabelF
    protocolF := (sessFacts_p_sessB hE).protocolF
    reachF := (sessFacts_p_sessB hE).reachF
    budgetF := (sessFacts_p_sessB hE).budgetF
    memLimitF := (sessFacts_p_sessB hE).memLimitF
    holdLimitF := (sessFacts_p_sessB hE).holdLimitF
    recoverF := (sessFacts_p_sessB hE).recoverF
    constDurationF := (sessFacts_p_sessB hE).constDurationF
    deterministicF := (sessFacts_p_sessB hE).deterministicF
    faultsF := (sessFacts_p_sessB hE).faultsF
    randomF := (sessFacts_p_sessB hE).randomF
    endsF := (sessFacts_p_sessB hE).endsF
    terminatesF := (sessFacts_p_sessB hE).terminatesF
    expectedF := (sessFacts_p_sessB hE).expectedF
    privacyF := (sessFacts_p_sessB hE).privacyF
    guessF := (sessFacts_p_sessB hE).guessF
    shareF := (sessFacts_p_sessB hE).shareF
    domainsF := (sessFacts_p_sessB hE).domainsF
    durableF := (sessFacts_p_sessB hE).durableF
    devicesF := pSessB_devices
    rowsFF := fun h hr => pSessB_rowsHold_faultfree hE hr }

/-- The free-start A guarantees conjunct at `p_sessA`. -/
theorem k3m1_sessA_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessA h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_sessA →
      s.durRegion = durableOfText p_sessA → AdmissibleCtl (M.code p_sessA) ctl →
    ∀ {es u}, ReachesBy (M.step p_sessA h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_sessA h s es :=
  k3m1_inoutFam_aGuaranteesFree (inoutFacts_p_sessA hE)

/-- The free-start A guarantees conjunct at `p_sessB`. -/
theorem k3m1_sessB_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessB h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_sessB →
      s.durRegion = durableOfText p_sessB → AdmissibleCtl (M.code p_sessB) ctl →
    ∀ {es u}, ReachesBy (M.step p_sessB h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_sessB h s es :=
  k3m1_inoutFam_aGuaranteesFree (inoutFacts_p_sessB hE)

end Gabbro.Core.Goal.M1.Session
