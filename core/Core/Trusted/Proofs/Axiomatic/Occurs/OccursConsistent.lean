module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursLive
import Mathlib.Tactic.IntervalCases

/-
  The witness run is consistent: it is well formed and satisfies every single-run guarantee. Most
  guarantees hold because the run avoids the events or parameters they speak about; the positive ones
  (ownership, liveness, provenance, discipline, barriers, jumps, wraps) follow from the lemmas about
  the run. In addition, consistency is equivalent to holding all entries of the guarantee list.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- No handle is ever given to context 2. -/
theorem occursNoGives2 : ∀ h s, ¬ occursX.Gives 2 h s := by
  intro h s hg
  rcases hg with hg | hg | hg
  · obtain ⟨size, owner, label, kind, purpose, dur, hev, _⟩ := hg
    have hA := allocCases s 2 h.base size h.gen owner label kind purpose dur hev
    obtain ⟨hc, _, _, _, _, _, _⟩ := hA
    exact absurd hc (by decide)
  · obtain ⟨d, a, hev⟩ := hg
    obtain ⟨_, _, hd, _, _⟩ := uniqGrant s d 2 h a hev
    exact absurd hd (by decide)
  · obtain ⟨h0, hev, _, _, _⟩ := hg
    obtain ⟨_, hc, _, _⟩ := uniqProtect s 2 h0 h.rights hev
    exact absurd hc (by decide)

/-- No handle is ever given to context 99. -/
theorem occursNoGives99 : ∀ h s, ¬ occursX.Gives 99 h s := by
  intro h s hg
  rcases hg with hg | hg | hg
  · obtain ⟨size, owner, label, kind, purpose, dur, hev, _⟩ := hg
    have hA := allocCases s 99 h.base size h.gen owner label kind purpose dur hev
    obtain ⟨hc, _, _, _, _, _, _⟩ := hA
    exact absurd hc (by decide)
  · obtain ⟨d, a, hev⟩ := hg
    obtain ⟨_, _, hd, _, _⟩ := uniqGrant s d 99 h a hev
    exact absurd hd (by decide)
  · obtain ⟨h0, hev, _, _, _⟩ := hg
    obtain ⟨_, hc, _, _⟩ := uniqProtect s 99 h0 h.rights hev
    exact absurd hc (by decide)

theorem occursSpatial : Spatial occursX := by
  intro i h e a d hev
  obtain ⟨rfl, rfl, rfl, _, _⟩ := uniqAccess i h e a d hev
  refine ⟨?_, ?_⟩
  · intro hw
    exact absurd hw (by decide)
  · exact ⟨1, 1, 0, 0, .data, 0, ⟨0, 0, rfl⟩, by decide, by decide⟩

theorem occursTemporal : Temporal occursX := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hev huses
    cases ev with
    | alloc _ _ _ _ _ _ _ _ _ => cases huses
    | free cf hf df =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree i cf hf df hev
      subst h1
      subst h2
      exact ⟨holdsHfFree, liveHfAt20⟩
    | access hh ee aa dd =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := uniqAccess i hh ee aa dd hev
      subst h1
      subst h2
      exact ⟨holdsH0access, liveH0at11⟩
    | send _ _ _ _ _ => cases huses
    | recv _ _ => cases huses
    | grant _ _ _ _ => cases huses
    | quarantine cq hq =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine i cq hq hev
      subst h1
      subst h2
      exact ⟨holdsHqQuar, liveHqat19⟩
    | endCtx _ => cases huses
    | spawn _ _ _ => cases huses
    | join _ _ => cases huses
    | switchDomain _ _ => cases huses
    | clockRead _ _ => cases huses
    | crypto cc kk nn pp aa dd =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCrypto i cc kk nn pp aa dd hev
      subst h1
      subst h2
      exact ⟨holdsHkeyCrypto, liveHkeyAt16⟩
    | wrap cw kw dest =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqWrap i cw kw dest hev
      subst h1
      subst h2
      exact ⟨holdsHkeyWrap, liveHkeyAt15⟩
    | lockAcquire _ _ _ => cases huses
    | lockRelease _ _ => cases huses
    | ask _ _ => cases huses
    | devicePhase _ _ _ => cases huses
    | suspend _ => cases huses
    | resume _ _ => cases huses
    | stopCore _ _ => cases huses
    | persist cp hp =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl⟩ := uniqPersist i cp hp hev
      subst h1
      subst h2
      exact ⟨holdsH0persist, liveH0at12⟩
    | crash => cases huses
    | ctEq _ _ _ _ => cases huses
    | barrier _ _ _ => cases huses
    | arrive _ _ _ => cases huses
    | protect cpr hpr rpr =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqProtect i cpr hpr rpr hev
      subst h1
      subst h2
      exact ⟨holdsHpProtect, liveHpAt18⟩
    | declare _ _ => cases huses
    | jump _ _ => cases huses
    | fence _ _ => cases huses
    | revoke cr hr =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke i cr hr hev
      subst h1
      subst h2
      exact ⟨holdsHrRevoke, liveHrAt21⟩
    | erase ce he =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl⟩ := uniqErase i ce he hev
      subst h1
      subst h2
      exact ⟨holdsHeErase, liveHeAt13⟩
    | takeBack ct ht =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack i ct ht hev
      subst h1
      subst h2
      exact ⟨holdsHtbTakeBack, liveHtbAt22⟩
  · exact occursEndsOnce
  · exact occursCreatedOnce

theorem occursRaceFree : RaceFree occursX := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne hloc hw hna
  obtain ⟨rfl, _, rfl, _, _⟩ := uniqAccess i h1 e1 a1 d1 hi
  obtain ⟨rfl, _, rfl, _, _⟩ := uniqAccess j h2 e2 a2 d2 hj
  exact absurd rfl hne

theorem occursCurrent : Current occursX := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hev
    obtain ⟨_, _, _, ha, _⟩ := uniqAccess i h e (some a) d hev
    cases ha
  · intro i c m ch r a hev
    obtain ⟨_, _, _, _, _, ha⟩ := uniqSend i c m ch r (some a) hev
    cases ha
  · intro i c d h a hev
    obtain ⟨_, _, _, _, ha⟩ := uniqGrant i c d h (some a) hev
    cases ha

theorem occursNoLeak : NoLeak occursX := by
  intro i c h hev hh
  rcases uniqEndCtx i c hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨s, _, hg, _⟩ := hh
    exact absurd hg (occursNoGives2 h s)
  · obtain ⟨s, _, hg, _⟩ := hh
    exact absurd hg (occursNoGives99 h s)

theorem occursConfined : Confined occursX := by
  intro i c d h a hev
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := uniqGrant i c d h a hev
  exact ⟨holdsH1grant, liveH1at14⟩

theorem occursRightsShrink : RightsShrink occursX := by
  intro i c h r hev
  obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqProtect i c h r hev
  exact ⟨occursHp, holdsHpProtect, rfl, rfl, by decide⟩

theorem occursLockDiscipline : LockDiscipline occursX := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hev
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqLockAcquire i c l rank hev
    refine ⟨?_, ?_⟩
    · intro hlock
      obtain ⟨s, rk, hpo, hevs, _⟩ := hlock
      obtain ⟨rfl, _, _, _⟩ := uniqLockAcquire s 0 0 rk hevs
      obtain ⟨hlt, _⟩ := hpo
      exact absurd hlt (Nat.lt_irrefl 32)
    · intro s l' r' hpo hevs hhold
      obtain ⟨rfl, _, _, _⟩ := uniqLockAcquire s 0 l' r' hevs
      obtain ⟨s2, rk2, hpo2, hevs2, _⟩ := hhold
      obtain ⟨rfl, _, _, _⟩ := uniqLockAcquire s2 0 l' rk2 hevs2
      obtain ⟨hlt2, _⟩ := hpo2
      exact False.elim (Nat.lt_irrefl 32 hlt2)
  · intro i c l hev
    obtain ⟨rfl, rfl, rfl⟩ := uniqLockRelease i c l hev
    unfold Execution.HoldsLock
    refine ⟨32, 5, ?_, ?_, ?_⟩
    · exact ⟨by decide, _, _, rfl, rfl, rfl⟩
    · rfl
    · intro t h1 h2 hcon
      obtain ⟨rfl, _, _⟩ := uniqLockRelease t 0 0 hcon
      obtain ⟨hlt2, _⟩ := h2
      exact absurd hlt2 (Nat.lt_irrefl 33)

theorem occursAskProvenance : AskProvenance occursX := by
  intro i c m hev
  obtain ⟨rfl, rfl, rfl⟩ := uniqRecv i c m hev
  exact ⟨24, 0, rfl, Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, 1, ⟨11, 0, 0⟩, 11, rfl, rfl, rfl⟩))))⟩

theorem occursDevicePhase : DevicePhase occursX := by
  intro i c dev phase hev
  obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqDevicePhase i c dev phase hev
  exact ⟨occursHdev, holdsHdevPhase, rfl, rfl, 10, 1, 0, 0, 0, ⟨0, 0, rfl⟩⟩

/-- Only the status events of context 6 run in context 6. -/
theorem ctx6Cases : ∀ (i : Nat) (e : Ev), occursEvs[i]? = some e → e.ctx = 6 →
    (∃ c, e = .suspend c) ∨ (∃ c k, e = .resume c k) ∨ (∃ c k, e = .stopCore c k) := by
  intro i e hev hc
  have hb := occursEvLt i _ hev
  interval_cases i <;> cases hev <;> cases hc
  · exact Or.inl ⟨6, rfl⟩
  · exact Or.inr (Or.inl ⟨6, 0, rfl⟩)
  · exact Or.inr (Or.inr ⟨6, 0, rfl⟩)

theorem occursActiveOnly : ActiveOnly occursX := by
  intro i e hev hin
  obtain ⟨s, hpo, hs, _⟩ := hin
  have hectx : e.ctx = 6 := by
    rcases hs with hs | ⟨k, hs⟩
    · obtain ⟨_, hc⟩ := uniqSuspend s e.ctx hs
      exact hc
    · obtain ⟨_, hc, _⟩ := uniqStopCore s e.ctx k hs
      exact hc
  have hcases := ctx6Cases i e hev hectx
  rcases hcases with h | h | h
  · obtain ⟨c, hc⟩ := h
    exact Or.inl ⟨c, hc⟩
  · obtain ⟨c, k, hc⟩ := h
    exact Or.inr (Or.inl ⟨c, k, hc⟩)
  · obtain ⟨c, k, hc⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨c, k, hc⟩))

theorem occursCrashConsistent : CrashConsistent occursX := by
  intro i hev w l _ hhb
  have hi0 : i = 0 := uniqCrash i hev
  subst hi0
  exact absurd (occursHbForward w 0 hhb) (Nat.not_lt_zero w)

theorem occursConstTime : ConstTime occursX 0 := by
  intro i c a b dur hev
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := uniqCtEq i c a b dur hev
  rfl

theorem occursBarrierComplete : BarrierComplete occursX := by
  refine ⟨fun i c g k hev => ?_, fun i c g k hev => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqBarrier i c g k hev
    refine ⟨?_, ?_⟩
    · show (5 : Ctx) ∈ occursMembers 7
      rw [occursMembers7]
      exact List.mem_singleton_self 5
    · intro c' hm hne
      have hm' : c' ∈ occursMembers 7 := hm
      rw [occursMembers7] at hm'
      have hc' : c' = 5 := List.eq_of_mem_singleton hm'
      subst hc'
      exact absurd rfl hne
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqArrive i c g k hev
    show (5 : Ctx) ∈ occursMembers 7
    rw [occursMembers7]
    exact List.mem_singleton_self 5

theorem occursJumpDeclared : JumpDeclared occursX := by
  intro i c s hev
  obtain ⟨rfl, rfl, rfl⟩ := uniqJump i c s hev
  exact ⟨36, 0, rfl, Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩⟩

theorem occursNoDownFlow : NoDownFlow occursX := by
  intro i c m ch r a hev
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqSend i c m ch r a hev
  exact Or.inr (by decide)

theorem occursCryptoHygiene : CryptoHygiene occursX := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hev n size owner label purpose hc
    obtain ⟨rfl, rfl, rfl, _, _⟩ := uniqAccess i h e a d hev
    obtain ⟨c, dur, ha⟩ := hc
    have hA := allocCases n c 100 size 0 owner label .key purpose dur ha
    obtain ⟨_, _, _, _, _, _, hOr⟩ := hA
    rcases hOr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
    · obtain ⟨_, _, hkk, _⟩ := h'
      cases hkk
    · obtain ⟨_, hbb, _, _⟩ := h'
      cases hbb
    · obtain ⟨_, hbb, _, _⟩ := h'
      cases hbb
    · obtain ⟨_, hbb, _, _⟩ := h'
      cases hbb
    · obtain ⟨_, hbb, _, _⟩ := h'
      cases hbb
    · obtain ⟨_, hbb, _, _⟩ := h'
      cases hbb
    · obtain ⟨_, hbb, _, _⟩ := h'
      cases hbb
    · obtain ⟨_, hbb, _, _⟩ := h'
      cases hbb
    · obtain ⟨_, hbb, _, _⟩ := h'
      cases hbb
    · obtain ⟨_, hbb, _, _⟩ := h'
      cases hbb
  · intro i c key nonce purpose algo d hev
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCrypto i c key nonce purpose algo d hev
    have hC9 : occursX.Created 9 300 1 0 0 0 .key 5 := ⟨0, 0, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨9, 1, 0, 0, hC9⟩
    · rfl
    · intro nl v hn
      cases hn
  · intro i c key dest hev
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqWrap i c key dest hev
    have hC9w : occursX.Created 9 300 1 0 0 0 .key 5 := ⟨0, 0, rfl⟩
    have hD1 : occursX.Created 1 100 1 0 0 0 .data 0 := ⟨0, 0, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨9, 1, 0, 0, 5, hC9w⟩
    · exact ⟨100, 1, 0, 0, 0, .data, 0, 1, hD1, by decide, by decide, liveH0at15⟩

theorem occursErasure : Erasure occursX := by
  intro i c d' _ d _ n base size gen label kind purpose hc hlabel _
  obtain ⟨c0, dur, ha⟩ := hc
  have hA := allocCases n c0 base size gen d label kind purpose dur ha
  obtain ⟨_, _, _, _, hl0, _, _⟩ := hA
  subst hl0
  exact absurd hlabel (Nat.lt_irrefl 0)

theorem occursTakeBackOrder : TakeBackOrder occursX := by
  intro i c h hev n size owner label kind purpose hc hlabel
  obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack i c h hev
  obtain ⟨c0, dur, ha⟩ := hc
  have hA := allocCases n c0 occursHtb.base size occursHtb.gen owner label kind purpose dur ha
  obtain ⟨_, _, _, _, hl0, _, _⟩ := hA
  subst hl0
  exact absurd hlabel (Nat.lt_irrefl 0)

theorem occursBudgetsMet : BudgetsMet occursX (fun _ => none) := by
  intro d b hb is hnod hdom
  have hb' : (none : Option Nat) = some b := hb
  cases hb'

/-- The witness run is consistent. -/
theorem occursConsistent : Consistent occursX 0 (fun _ => none) :=
  ⟨occursWf, occursSpatial, occursTemporal, occursDisjoint, occursRaceFree, occursCurrent,
    occursNoLeak, occursConfined, occursRightsShrink, occursLockDiscipline, occursAskProvenance,
    occursDevicePhase, occursActiveOnly, occursCrashConsistent, occursConstTime,
    occursBarrierComplete, occursJumpDeclared, occursNoDownFlow, occursCryptoHygiene,
    occursErasure, occursTakeBackOrder, occursBudgetsMet⟩

/-- Consistency holds exactly when every entry of the guarantee list holds. -/
theorem consistent_iff_list (x : Execution) (d : Nat) (budget : Nat → Option Nat) :
    Consistent x d budget ↔ ∀ j, j < guaranteeCount → (GuaranteeList x d budget)[j]! := by
  constructor
  · intro h j hj
    have hj22 : j < 22 := hj
    interval_cases j
    · exact h.wellFormed
    · exact h.spatial
    · exact h.temporal
    · exact h.disjoint
    · exact h.raceFree
    · exact h.current
    · exact h.noLeak
    · exact h.confined
    · exact h.rightsShrink
    · exact h.lockDiscipline
    · exact h.askProvenance
    · exact h.devicePhase
    · exact h.activeOnly
    · exact h.crashConsistent
    · exact h.constTime
    · exact h.barrierComplete
    · exact h.jumpDeclared
    · exact h.noDownFlow
    · exact h.cryptoHygiene
    · exact h.erasure
    · exact h.takeBackOrder
    · exact h.budgetsMet
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h 0 (by decide)
    · exact h 1 (by decide)
    · exact h 2 (by decide)
    · exact h 3 (by decide)
    · exact h 4 (by decide)
    · exact h 5 (by decide)
    · exact h 6 (by decide)
    · exact h 7 (by decide)
    · exact h 8 (by decide)
    · exact h 9 (by decide)
    · exact h 10 (by decide)
    · exact h 11 (by decide)
    · exact h 12 (by decide)
    · exact h 13 (by decide)
    · exact h 14 (by decide)
    · exact h 15 (by decide)
    · exact h 16 (by decide)
    · exact h 17 (by decide)
    · exact h 18 (by decide)
    · exact h 19 (by decide)
    · exact h 20 (by decide)
    · exact h 21 (by decide)

end Gabbro.Core.Axiomatic
