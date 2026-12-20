module

public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.GuaranteesFree
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Guarantees

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The reachable-state strengthening of the invariant at `p_big`: the canonical
  `PBigInv` together with the state fields the residual extra facts read and
  the canonical invariant does not constrain — no secret writes (every store
  label is `0`), every non-freed cell created in this start, locks, tickets
  and lock ranks only ever touched at lock `0` (the only lock `p_big` uses),
  and no held handles after the second domain switch (the switch clears them
  and the remaining segments allocate nothing). The canonical step
  classification is stated over `PBigInv` alone, so the residual hypothesis
  `PBigExtraOk` (quantified over all `PBigInv` states, including ones with
  arbitrary `secretWrites` or `sinceStart`) is not provable as stated; over
  reachable states it is, and that is what is proved in this folder.
-/

/-- The reachable-state invariant at `p_big`. -/
structure PBigInvR (u : CSys) : Prop where
  inv : PBigInv u
  secretWrites : u.ref.secretWrites = []
  sinceStart : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
    b ∈ u.ref.sinceStart
  locksNe : ∀ l, l ≠ 0 → u.ref.locks l = none
  lockRank0 : u.ref.lockRank 0 = none ∨ u.ref.lockRank 0 = some 0
  ticketNe : ∀ l, l ≠ 0 → u.ref.ticket 0 l = none
  heldTail : pBigBase + 143 ≤ (u.ctl 0).pc → u.ref.held 0 = []

/-- The start state of `p_big` keeps the reachable invariant. -/
theorem pBigInvR_init {M : CodeModel} (hM : M.elaborate = elaborateText) :
    PBigInvR (M.init p_big) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdomains, hdurable, -⟩ := pBig_declAt
  have hinit : M.init p_big =
      codeInit (elaborateText p_big) (domainsOfText p_big) none := by
    simp only [CodeModel.init, pBig_code_eq hM, CodeModel.initDom, hdurable]
  have hentryElab : ∀ c, (elaborateText p_big).entry c = pBigBase := by
    intro c
    rw [← pBig_code_eq hM]
    exact pBig_entry hM c
  have hinv := pBigInv_init hM
  rw [hinit] at hinv
  rw [hinit]
  refine ⟨hinv, rfl, ?_, ?_, Or.inl rfl, ?_, ?_⟩
  · intro b cell hb _
    cases hb
  · intro l _
    rfl
  · intro l _
    rfl
  · intro h
    have hpc : ((codeInit (elaborateText p_big) (domainsOfText p_big) none).ctl 0).pc =
        pBigBase := by
      simp only [codeInit, Ctl.init]
      exact hentryElab 0
    rw [hpc] at h
    exact absurd h (by omega)

end Gabbro.Core.Goal.M1
