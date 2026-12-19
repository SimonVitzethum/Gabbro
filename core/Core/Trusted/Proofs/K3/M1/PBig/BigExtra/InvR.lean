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
  have hinv := pBigInv_init hM
  refine ⟨hinv, rfl, ?_, ?_, Or.inl rfl, ?_, ?_⟩
  · intro b cell hb _
    cases hb
  · intro l _
    rfl
  · intro l _
    rfl
  · intro h
    have hpcEq : ((M.init p_big).ctl 0).pc = pBigBase := by
      show ((codeInit (M.code p_big) (M.initDom p_big) (durableOfText p_big)).ctl 0).pc = pBigBase
      simp only [codeInit, Ctl.init]
      exact pBig_entry hM 0
    rw [hpcEq] at h
    omega

/-- The free start state of `p_big` keeps the reachable invariant. -/
theorem pBigInvR_init_free {M : CodeModel} (hM : M.elaborate = elaborateText)
    {s : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart s)
    (hdom : s.dom = M.initDom p_big) (hdurr : s.durRegion = durableOfText p_big)
    (hctl : AdmissibleCtl (M.code p_big) ctl) :
    PBigInvR ⟨s, ctl, fun _ => 0, []⟩ := by
  obtain ⟨hcells, -, -, -, -, -, -, -, -, hlocks, -, -, -, -, -, -, -, -, hlockRank, hsecret, -,
    -, -, -, -, -, -, hticket, -, -, -, -, -, -, hshapeLab, -, -, -⟩ := hs
  have hinv : PBigInv ⟨s, ctl, fun _ => 0, []⟩ := by
    have hfree : PBigInvFree ⟨s, ctl, fun _ => 0, []⟩ :=
      pBigInvFree_init hM hs hdom hdurr hctl
    have hpc : (ctl 0).pc = pBigBase := (hctl 0).1.trans (pBig_entry hM 0)
    exact ⟨hfree.started, hfree.ended, hfree.pcRange, hfree.dom, hfree.startDom, hfree.cells,
      hfree.disjoint, hfree.support, hfree.durRegion, hfree.labs, hfree.rel,
      ⟨fun h => by
        rcases h with h | h | h
        · rw [hpc] at h
          exact absurd h (by omega)
        · exact hfree.reg0.1 (Or.inl h)
        · exact hfree.reg0.1 (Or.inr h), hfree.reg0.2.1, hfree.reg0.2.2⟩, hfree.regVals,
      hfree.capLive1, hfree.capDistinct, hfree.content, hfree.marked, hfree.askedCount,
      hfree.noncesWeak, hfree.noncesStrict, hfree.keysUsedWeak, hfree.keysUsedStrict,
      hfree.keysOnceWeak, hfree.keysOnceStrict, hfree.ticketLocks, hfree.received,
      hfree.msgFacts, hfree.failCase, hfree.shapeLab, hfree.devPending⟩
  refine ⟨hinv, hsecret, ?_, ?_, Or.inl ?_, ?_, ?_⟩
  · intro b cell hb _
    rw [congrFun hcells b] at hb
    cases hb
  · intro l _
    exact congrFun hlocks l
  · exact congrFun hlockRank 0
  · intro l _
    exact congrFun (congrFun hticket 0) l
  · intro h
    have hpc : (ctl 0).pc = pBigBase := (hctl 0).1.trans (pBig_entry hM 0)
    rw [hpc] at h
    omega

end Gabbro.Core.Goal.M1
