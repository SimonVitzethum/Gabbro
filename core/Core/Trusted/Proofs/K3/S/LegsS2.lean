module

public import Core.Trusted.Proofs.K3.S.LegsS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The assembly of the run guarantees of the image of `p0` on S (assignment A8): `Guarantees`,
  `Guarantees2` and every entry of `sRunList` hold for every run of the image.
-/

/-- All fifteen run guarantees of `Guarantees` for runs of the image of `p0`. -/
theorem k3_s_guarantees {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.Guarantees tr (M0.simage p0) hw s :=
  { memSafe := k3_s_memSafe hos hhw hrun
    disjoint := k3_s_disjoint hos hhw hrun
    raceFree := k3_s_raceFree hos hhw hrun
    lockDiscipline := k3_s_lockDiscipline hos hhw hrun
    lockExclusive := k3_s_lockExclusive hos hhw hrun
    confined := k3_s_confined hos hhw hrun
    noLeak := k3_s_noLeak hos hhw hrun
    erasure := k3_s_erasure hos hhw hrun
    memoryWithin := k3_s_memoryWithin hos hhw hrun
    noDownFlow := k3_s_noDownFlow hos hhw hrun
    clausesKept := k3_s_clausesKept hos hhw hrun
    required := k3_s_required hos hhw hrun
    askProvenance := k3_s_askProvenance hos hhw hrun
    ctxKnown := k3_s_ctxKnown hos hhw hrun
    typed := k3_s_typed hos hhw hrun }

/-- All fourteen further run guarantees of `Guarantees2` for runs of the image of `p0`. -/
theorem k3_s_guarantees2 {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.Guarantees2 tr (M0.simage p0) hw :=
  { current := k3_s_current hos hhw hrun
    cryptoHygiene := k3_s_cryptoHygiene hos hhw hrun
    constTime := k3_s_constTime hos hhw hrun
    budgetsMet := k3_s_budgetsMet hos hhw hrun
    holdWithin := k3_s_holdWithin hos hhw hrun
    crashConsistent := k3_s_crashConsistent hos hhw hrun
    protocolsKept := k3_s_protocolsKept hos hhw hrun
    reachKept := k3_s_reachKept hos hhw hrun
    releasesDeclared := k3_s_releasesDeclared hos hhw hrun
    oncePerStart := k3_s_oncePerStart hos hhw hrun
    switchesDeclared := k3_s_switchesDeclared hos hhw hrun
    storesWithinLabel := k3_s_storesWithinLabel hos hhw hrun
    answersCurrent := k3_s_answersCurrent hos hhw hrun
    sharedMarked := k3_s_sharedMarked hos hhw hrun }

/-- Every entry of `sRunList` for a run of the image of `p0`. -/
theorem k3_s_runList {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    ∀ x ∈ sRunList tr (M0.simage p0) hw s, x := by
  intro x hx
  simp only [sRunList, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact k3_s_memSafe hos hhw hrun
      | exact k3_s_disjoint hos hhw hrun
      | exact k3_s_raceFree hos hhw hrun
      | exact k3_s_lockDiscipline hos hhw hrun
      | exact k3_s_lockExclusive hos hhw hrun
      | exact k3_s_confined hos hhw hrun
      | exact k3_s_noLeak hos hhw hrun
      | exact k3_s_erasure hos hhw hrun
      | exact k3_s_memoryWithin hos hhw hrun
      | exact k3_s_noDownFlow hos hhw hrun
      | exact k3_s_clausesKept hos hhw hrun
      | exact k3_s_required hos hhw hrun
      | exact k3_s_askProvenance hos hhw hrun
      | exact k3_s_current hos hhw hrun
      | exact k3_s_cryptoHygiene hos hhw hrun
      | exact k3_s_constTime hos hhw hrun
      | exact k3_s_budgetsMet hos hhw hrun
      | exact k3_s_holdWithin hos hhw hrun
      | exact k3_s_crashConsistent hos hhw hrun
      | exact k3_s_protocolsKept hos hhw hrun
      | exact k3_s_reachKept hos hhw hrun
      | exact k3_s_releasesDeclared hos hhw hrun
      | exact k3_s_oncePerStart hos hhw hrun
      | exact k3_s_ctxKnown hos hhw hrun
      | exact k3_s_switchesDeclared hos hhw hrun
      | exact k3_s_storesWithinLabel hos hhw hrun
      | exact k3_s_answersCurrent hos hhw hrun
      | exact k3_s_typed hos hhw hrun
      | exact k3_s_sharedMarked hos hhw hrun

end Gabbro.Core.Goal
