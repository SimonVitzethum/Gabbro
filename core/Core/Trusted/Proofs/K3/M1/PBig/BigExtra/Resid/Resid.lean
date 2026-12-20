module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.Resid.ResidWrapClause

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The residual run conditions of `p_big` over a reachable run, assembled
  from the wrap-convergence, mark-order and lock-order clauses.
-/

/-- The residual run conditions of `p_big` over a reachable run. -/
theorem pBigRunOkResid_of_invR {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0) (hmark0 : u0.ref.marked = [])
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_big h) u0 es u) :
    PBigRunOkResid u0.ref (emitted CEv.emit es) :=
  ⟨fun i j c0 key0 dest0 c1 via0 ev auth0 dur0 hiwrap hjacc hij hloc hkind =>
      pBig_wrap_access_resid hM hc hf hpw hu0 hr i j c0 key0 dest0 c1 via0 ev auth0 dur0 hij
        hiwrap hjacc hloc hkind,
    fun i j c0 key0 dest0 c2 a0 b0 d1 hiwrap hjct hij hdisj =>
      pBig_wrap_ctEq_resid hM hc hf hpw hu0 hr i j c0 key0 dest0 c2 a0 b0 d1 hij hiwrap hjct
        hdisj,
    fun i j c0 key0 dest0 c2 via0 hiwrap hjpers hij hloc =>
      pBig_wrap_persist_resid hM hc hf hpw hu0 hr i j c0 key0 dest0 c2 via0 hij hiwrap
        hjpers hloc,
    pBig_mark_before_require hM hc hf hpw hu0 hmark0 hr,
    pBig_lock_release_or_crash hM hc hf hpw hu0 hr⟩

end Gabbro.Core.Goal.M1
