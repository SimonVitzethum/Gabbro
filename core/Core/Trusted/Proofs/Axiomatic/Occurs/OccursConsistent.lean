module

public import Core.Trusted.Proofs.Axiomatic.NoRf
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

theorem occursNoGives2 : ∀ h s, ¬ occursX.Gives 2 h s := by
  intro h s hg
  rcases hg with hg | hg | hg | hg | hg | hg
  · obtain ⟨size, owner, label, kind, purpose, dur, _, _, hev, _⟩ := hg
    have hA := allocCases s 2 h.base size h.gen owner label kind purpose dur _ _ hev
    obtain ⟨hc, _, _, _, _, _, _⟩ := hA
    exact absurd hc (by decide)
  · obtain ⟨size, owner, label, kind, purpose, dur, _, _, _, hev, _⟩ := hg
    exact (allocFreshCases s 2 h.base size h.gen owner label kind purpose dur _ _ _ hev).elim
  · obtain ⟨d, a, shp, hev⟩ := hg
    obtain ⟨_, _, hd, _, _, _⟩ := uniqGrant s d 2 h a shp hev
    exact absurd hd (by decide)
  · obtain ⟨d, shp, hev⟩ := hg
    exact absurd hev (occursNoShare s d 2 h shp)
  · obtain ⟨h0, hev, _, _, _⟩ := hg
    obtain ⟨_, hc, _⟩ := uniqProtect s 2 h0 hev
    exact absurd hc (by decide)
  · obtain ⟨_, _, hev, _⟩ := hg
    exact absurd (uniqPreempt _ _ _ _ hev).2.1 (by decide)

/-- No handle is ever given to context 99. -/
theorem occursNoGives99 : ∀ h s, ¬ occursX.Gives 99 h s := by
  intro h s hg
  rcases hg with hg | hg | hg | hg | hg | hg
  · obtain ⟨size, owner, label, kind, purpose, dur, _, _, hev, _⟩ := hg
    have hA := allocCases s 99 h.base size h.gen owner label kind purpose dur _ _ hev
    obtain ⟨hc, _, _, _, _, _, _⟩ := hA
    exact absurd hc (by decide)
  · obtain ⟨size, owner, label, kind, purpose, dur, _, _, _, hev, _⟩ := hg
    exact (allocFreshCases s 99 h.base size h.gen owner label kind purpose dur _ _ _ hev).elim
  · obtain ⟨d, a, shp, hev⟩ := hg
    obtain ⟨_, _, hd, _, _, _⟩ := uniqGrant s d 99 h a shp hev
    exact absurd hd (by decide)
  · obtain ⟨d, shp, hev⟩ := hg
    exact absurd hev (occursNoShare s d 99 h shp)
  · obtain ⟨h0, hev, _, _, _⟩ := hg
    obtain ⟨_, hc, _⟩ := uniqProtect s 99 h0 hev
    exact absurd hc (by decide)
  · obtain ⟨_, _, hev, _⟩ := hg
    exact absurd (uniqPreempt _ _ _ _ hev).2.1 (by decide)

theorem occursNoDevWrite {i : Nat} {h : Handle} {e : Event}
    (hev : occursX.event i = some (Ev.devWrite h e)) : False := by
  have hev2 : occursEvs[i]? = some (Ev.devWrite h e) := hev
  have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
    simp only [occursEvs, List.length_cons, List.length_nil]; omega)
  interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at hev2 <;> cases hev2

theorem occursNoDrain {i : Nat} {l : Nat}
    (hev : occursX.event i = some (Ev.drainDev l)) : False := by
  have hev2 : occursEvs[i]? = some (Ev.drainDev l) := hev
  have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
    simp only [occursEvs, List.length_cons, List.length_nil]; omega)
  interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at hev2 <;> cases hev2

theorem occursSpatial : Spatial occursX := by
  refine ⟨?_, fun i cc aa bb dd fa fb hev h hh => ?_⟩
  swap
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCtEq i cc aa bb dd fa fb hev
    rcases hh with rfl | rfl <;> exact ⟨1, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, by decide⟩
  refine ⟨⟨?_, ?_⟩, fun i cc aa bb dd fa fb hev h hh => ?_⟩
  intro i h e a d hev
  obtain ⟨rfl, rfl, rfl, _, _⟩ := uniqAccess i h e a d hev
  refine ⟨?_, ?_, ?_⟩
  · intro hw
    exact absurd hw (by decide)
  · show (100 : Nat) < 2 ^ 64
    omega
  · exact ⟨1, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, by decide, by decide, by omega, by show (100 : Nat) + 1 ≤ 2 ^ 64; omega, fun _ h => by cases h⟩
  · exact ⟨1, 1, 0, 0, .data, 0, ⟨0, 0, _, _, rfl⟩, by decide, by decide, by omega, by show (100 : Nat) + 1 ≤ 2 ^ 64; omega, fun _ h => by cases h⟩
  · intro i h e hev
    exact (occursNoDevWrite hev).elim
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCtEq i cc aa bb dd fa fb hev
    rcases hh with rfl | rfl <;> exact ⟨1, 1, 0, 0, .data, 0, ⟨0, 0, _, _, rfl⟩, by decide⟩

theorem occursTemporal : Temporal occursX := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hev huses
    cases ev with
    | alloc _ _ _ _ _ _ _ _ _ shp => cases huses
    | allocFail _ _ _ _ _ _ _ _ => cases huses
    | fault _ _ => cases huses
    | lockWait _ _ => cases huses
    | tick _ _ => cases huses
    | touch _ _ _ => cases huses
    | spec _ _ _ _ _ => cases huses
    | noise _ => cases huses
    | writeBack _ => cases huses
    | glitch _ _ _ _ _ => cases huses
    | clockJump => cases huses
    | resetDev _ => cases huses
    | allocFresh _ _ _ _ _ _ _ _ _ _ _ _ => cases huses
    | preempt _ _ _ => cases huses
    | undRead _ => cases huses
    | undWrite _ _ => cases huses
    | undSet _ _ _ _ _ _ => cases huses
    | copyOut _ => cases huses
    | physObs _ => cases huses
    | restore => cases huses
    | devWrite _ _ => exact (occursNoDevWrite hev).elim
    | drainDev _ => cases huses
    | flushDev _ _ _ => cases huses
    | free cf hf df shp =>
      obtain ⟨h1, h2⟩ := huses
      rcases uniqFree i cf hf df shp hev with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · subst h1
        subst h2
        exact ⟨holdsHfFree, liveHfAt20⟩
      · subst h1
        subst h2
        exact ⟨holdsH0free, liveH0at42⟩
      · subst h1
        subst h2
        exact ⟨holdsH1free, liveH1at43⟩
      · subst h1
        subst h2
        exact ⟨holdsHeFree, liveHeAt44⟩
      · subst h1
        subst h2
        exact ⟨holdsH196free, liveH196at45⟩
      · subst h1
        subst h2
        exact ⟨holdsHkeyFree, liveHkeyAt47⟩
      · subst h1
        subst h2
        exact ⟨holdsH500free, liveH500at48⟩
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
      rcases uniqQuarantine i cq hq hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · subst h1
        subst h2
        exact ⟨holdsHqQuar, liveHqat19⟩
      · subst h1
        subst h2
        exact ⟨holdsHpRquar, liveHpAt46⟩
    | endCtx _ => cases huses
    | spawn _ _ _ => cases huses
    | join _ _ => cases huses
    | switchDomain _ _ => cases huses
    | clockRead _ _ => cases huses
    | crypto cc kk nn pp aa dd ff =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCrypto i cc kk nn pp aa dd ff hev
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
    | ctEq cc aa bb dd fa fb =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCtEq i cc aa bb dd fa fb hev
      subst h1
      rcases h2 with rfl | rfl <;> exact ⟨holdsH0ctEq, liveH0at34⟩
    | protect cpr hpr =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl⟩ := uniqProtect i cpr hpr hev
      subst h1
      subst h2
      exact ⟨holdsHpProtect, liveHpAt18⟩
    | fence _ _ => cases huses
    | mark _ _ => cases huses
    | persist cp hp =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl⟩ := uniqPersist i cp hp hev
      subst h1
      subst h2
      exact ⟨holdsH0persist, liveH0at12⟩
    | crash => cases huses
    | require _ _ => cases huses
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
    | clause _ _ => cases huses
    | share _ _ _ => cases huses
  · intro i c key dest hev
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqWrap i c key dest hev
    exact ⟨occursH0, holdsH0wrap, rfl, rfl, liveH0at15⟩
  · intro i c key nl v purpose algo dur nf hev
    obtain ⟨rfl, rfl, rfl, hnonce, rfl, rfl, rfl, rfl⟩ := uniqCrypto i c key (some (nl, v)) purpose algo dur nf hev
    cases hnonce
  · exact occursEndsOnce
  · exact occursCreatedOnce
  · intro i l w h e hi hnew
    exact (occursNoDevWrite hnew.1).elim

theorem occursRaceFree : RaceFree occursX := by
  refine ⟨?_, ?_, ?_⟩
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne hloc hw hna
  obtain ⟨rfl, _, rfl, _, _⟩ := uniqAccess i h1 e1 a1 d1 hi
  obtain ⟨rfl, _, rfl, _, _⟩ := uniqAccess j h2 e2 a2 d2 hj
  exact absurd rfl hne
  · intro i j h e a d l w hh ee _ hdrain _ _ _
    exact (occursNoDrain hdrain).elim
  · intro i j l w hh ee h e a d hdrain _ _ _
    exact (occursNoDrain hdrain).elim

theorem occursCurrent : Current occursX := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hev
    obtain ⟨_, _, _, ha, _⟩ := uniqAccess i h e (some a) d hev
    cases ha
  · intro i c m ch r a hev
    obtain ⟨_, _, _, _, _, ha⟩ := uniqSend i c m ch r (some a) hev
    cases ha
  · intro i c d h a shp hev
    obtain ⟨_, _, _, _, ha, _⟩ := uniqGrant i c d h (some a) shp hev
    cases ha

theorem occursNoLeak : NoLeak occursX := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h hev hh
    rcases uniqEndCtx i c hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨s, _, hg, _⟩ := hh
      exact absurd hg (occursNoGives2 h s)
    · obtain ⟨s, _, hg, _⟩ := hh
      exact absurd hg (occursNoGives99 h s)
  · intro i c l r hev
    refine ⟨?_, ?_⟩
    · intro a ha hai
      obtain ⟨ha32, -, -, -⟩ := uniqLockAcquire a c l r ha
      have hf := occursHbForward _ _ hai
      rcases uniqEndCtx i c hev with ⟨hi, -⟩ | ⟨hi, -⟩ <;> omega
    · intro w hw hwi
      have hf := occursHbForward _ _ hwi
      have hwlt := occursEvLt w _ hw
      rcases uniqEndCtx i c hev with ⟨hi, -⟩ | ⟨hi, -⟩ <;> interval_cases w <;> cases hw <;> omega
  · exact occursNoLeakSwitch.1
  · exact occursNoLeakSwitch.2
  · intro i c₀ c hsx l r hev
    refine ⟨?_, ?_⟩
    · intro a ha hai
      obtain ⟨-, hac, -, -⟩ := uniqLockAcquire a c l r ha
      obtain ⟨-, -, hpc, -⟩ := uniqPreempt i c₀ c hsx hev
      rw [hac] at hpc
      cases hpc
    · intro w hw hwi
      obtain ⟨-, -, hpc, -⟩ := uniqPreempt i c₀ c hsx hev
      have hwlt := occursEvLt w _ hw
      interval_cases w <;> cases hw <;> cases hpc

theorem occursConfined : Confined occursX := by
  intro i c d h a shp hev
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqGrant i c d h a shp hev
  exact ⟨holdsH1grant, liveH1at14⟩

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
    refine ⟨32, 5, ?_, ?_, ?_, ?_⟩
    · exact ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
    · rfl
    · rintro ⟨k, hk, hb, _⟩
      have hk0 := uniqCrash k hk
      subst hk0
      exact absurd (occursHbForward 32 0 hb) (by decide)
    · intro t h1 h2 hcon
      obtain ⟨rfl, _, _⟩ := uniqLockRelease t 0 0 hcon
      obtain ⟨hlt2, _⟩ := h2
      exact absurd hlt2 (Nat.lt_irrefl 33)

theorem occursAskProvenance : AskProvenance occursX := by
  intro i e a c m hev hcite _
  have hall : occursEvs.all (fun e => e.cites.isNone) = true := rfl
  have h := List.all_eq_true.mp hall e (List.mem_of_getElem? (hev : occursEvs[i]? = some e))
  rw [hcite] at h
  cases h

theorem occursConstTime : ConstTime occursX (some 0) := by
  intro i c a b dur fa fb n hev hn
  cases hn
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCtEq i c a b dur fa fb hev
  rfl

theorem occursNoDownFlow : NoDownFlow occursX := by
  intro i c m ch r a hev
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqSend i c m ch r a hev
  exact (by decide)

theorem occursCryptoHygiene : CryptoHygiene occursX := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h e a d hev n size owner label purpose hc
    obtain ⟨rfl, rfl, rfl, _, _⟩ := uniqAccess i h e a d hev
    have ha' : ∃ c dur ly shp, occursX.event n =
        some (.alloc c 100 size 0 owner label .key purpose dur ly shp) := by
      rcases hc with ⟨c, dur, ly, shp, ha⟩ | ⟨c, dur, ly, shp, content, ha⟩
      · exact ⟨c, dur, ly, shp, ha⟩
      · exact (allocFreshCases n c 100 size 0 owner label .key purpose dur _ _ _ ha).elim
    obtain ⟨c, dur, _, _, ha⟩ := ha'
    have hA := allocCases n c 100 size 0 owner label .key purpose dur _ _ ha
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
  · intro i c key nonce purpose algo d nf hev
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCrypto i c key nonce purpose algo d nf hev
    have hC9 : occursX.Created 9 300 1 0 0 0 .key 5 := Or.inl ⟨0, 0, _, _, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨9, 1, 0, 0, hC9, by decide⟩
    · rfl
    · intro _ j c' key' nonce' purpose' algo' d' nf' hne hej
      exact Or.inl fun _ => hne (uniqCrypto j c' key' nonce' purpose' algo' d' nf' hej).1
    · intro nl v hn
      cases hn
  · intro i c key dest hev
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqWrap i c key dest hev
    have hC9w : occursX.Created 9 300 1 0 0 0 .key 5 := Or.inl ⟨0, 0, _, _, rfl⟩
    have hD1 : occursX.Created 1 100 1 0 0 0 .data 0 := Or.inl ⟨0, 0, _, _, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨9, 1, 0, 0, 5, hC9w, by decide⟩
    · exact ⟨100, 1, 0, 0, 0, .data, 0, 1, hD1, by decide, by decide, liveH0at15, by decide, occursH0, holdsH0wrap,
        rfl, rfl, rfl⟩
    · exact True.intro
  · intro i c a b dur fa fb hev
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCtEq i c a b dur fa fb hev
    constructor <;> intro n size owner label purpose hc
    · have ha' : ∃ c dur ly shp, occursX.event n =
        some (.alloc c 100 size 0 owner label .key purpose dur ly shp) := by
        rcases hc with ⟨c, dur, ly, shp, ha⟩ | ⟨c, dur, ly, shp, content, ha⟩
        · exact ⟨c, dur, ly, shp, ha⟩
        · exact (allocFreshCases n c 100 size 0 owner label .key purpose dur _ _ _ ha).elim
      obtain ⟨c, dur, _, _, ha⟩ := ha'
      have hA := allocCases n c 100 size 0 owner label .key purpose dur _ _ ha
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
    · have ha' : ∃ c dur ly shp, occursX.event n =
        some (.alloc c 100 size 0 owner label .key purpose dur ly shp) := by
        rcases hc with ⟨c, dur, ly, shp, ha⟩ | ⟨c, dur, ly, shp, content, ha⟩
        · exact ⟨c, dur, ly, shp, ha⟩
        · exact (allocFreshCases n c 100 size 0 owner label .key purpose dur _ _ _ ha).elim
      obtain ⟨c, dur, _, _, ha⟩ := ha'
      have hA := allocCases n c 100 size 0 owner label .key purpose dur _ _ ha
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
  · intro i c key dest j h e a d hi hj hb _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqWrap i c key dest hi
    obtain ⟨rfl, rfl, rfl, _, _⟩ := uniqAccess j h e a d hj
    exact absurd hb (by omega)
  · intro i c key dest j c' a b dur fa fb hi hj _ hor
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqWrap i c key dest hi
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCtEq j c' a b dur fa fb hj
    rcases hor with ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact (hne rfl).elim
  · refine ⟨?_, ?_⟩
    · intro i c key dest j c' hh hi hj hb _
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqWrap i c key dest hi
      obtain ⟨rfl, rfl, rfl⟩ := uniqPersist j c' hh hj
      exact absurd hb (by omega)
    · intro i hi
      have hev2 : occursEvs[i]? = some (Ev.restore) := hi
      have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
        simp only [occursEvs, List.length_cons, List.length_nil]; omega)
      interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hev2 <;> cases hev2

theorem occursErasure : Erasure occursX (fun _ => false) := by
  refine ⟨fun i c d' _ d _ w h e a dur hw hwr _ _ _ => ?_, fun i c d' _ d _ w h e a dur hw hwr _ _ _ _ => ?_⟩
  all_goals
    obtain ⟨_, _, he, _, _⟩ := uniqAccess w h e a dur hw
    subst he
    cases hwr

/-- The witness run acquires its lock once, so mutual exclusion holds. -/
theorem occursLockExclusive : LockExclusive occursX := by
  intro i j c c' l r r' hi hj hne
  obtain ⟨rfl, _⟩ := uniqLockAcquire i c l r hi
  obtain ⟨rfl, _⟩ := uniqLockAcquire j c' l r' hj
  exact absurd rfl hne

/-- Under the recovery invariant that admits every durable contents, every crash is consistent. -/
theorem occursCrashConsistent : CrashConsistent occursX (fun _ => true) :=
  fun _ _ _ _ => rfl

/-- The one requirement of the witness run follows its mark in program order. -/
theorem occursRequired : Required occursX := by
  intro i c p hev
  obtain ⟨rfl, rfl, rfl⟩ := uniqRequire i c p hev
  refine ⟨39, 0, rfl, Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨k, _, h1, h2⟩
  have := occursHbForward _ _ h1
  have := occursHbForward _ _ h2
  omega

theorem occursBudgetsMet : BudgetsMet occursX (fun _ => none) := by
  intro d b hb is hnod hdom
  have hb' : (none : Option Nat) = some b := hb
  cases hb'

/-- The witness run is consistent. -/
theorem occursConsistent : Consistent occursX (some 0) (fun _ => none) (fun _ => true) (fun _ => false) :=
  ⟨occursWf, occursSpatial, occursTemporal, occursDisjoint, occursRaceFree, occursCurrent,
    occursNoLeak, occursConfined, occursLockDiscipline, occursAskProvenance,
    occursConstTime, occursNoDownFlow, occursCryptoHygiene, occursErasure, occursBudgetsMet,
    occursRequired, occursCrashConsistent, occursLockExclusive, readsFromReal_ofList _ _ rfl⟩


end Gabbro.Core.Axiomatic
