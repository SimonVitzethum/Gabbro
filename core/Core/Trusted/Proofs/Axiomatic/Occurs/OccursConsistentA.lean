module

public import Core.Trusted.Proofs.Memory.Bytes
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
  · obtain ⟨h0, shp, hev, _, _⟩ := hg
    obtain ⟨_, hc, _⟩ := uniqProtect s 2 h0 shp hev
    exact absurd hc (by decide)
  · obtain ⟨_, _, _shp, hev, _⟩ := hg
    exact absurd (uniqPreempt _ _ _ _ _ hev).2.1 (by decide)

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
  · obtain ⟨h0, shp, hev, _, _⟩ := hg
    obtain ⟨_, hc, _⟩ := uniqProtect s 99 h0 shp hev
    exact absurd hc (by decide)
  · obtain ⟨_, _, _shp, hev, _⟩ := hg
    exact absurd (uniqPreempt _ _ _ _ _ hev).2.1 (by decide)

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

theorem occursNoDrainTo {i : Nat} {h : Handle} {e : Event} {v : Nat}
    (hev : occursX.event i = some (Ev.drainDevTo h e v)) : False := by
  have hev2 : occursEvs[i]? = some (Ev.drainDevTo h e v) := hev
  have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
    simp only [occursEvs, List.length_cons, List.length_nil]; omega)
  interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at hev2 <;> cases hev2

theorem occursSpatial : Spatial occursX := by
  refine ⟨?_, fun i cc aa bb dd fa fb told hev h hh => ?_⟩
  swap
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCtEq i cc aa bb dd fa fb _ hev
    rcases hh with rfl | rfl <;> exact ⟨1, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, by decide⟩
  refine ⟨?_, ?_⟩
  · intro i h e a d hev
    obtain ⟨rfl, rfl, rfl, _, _⟩ := uniqAccess i h e a d hev
    refine ⟨?_, ?_, ?_⟩
    · intro hw
      exact absurd hw (by decide)
    · show (100 : Nat) < 2 ^ 64
      omega
    · exact ⟨1, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, by decide, by decide, by omega,
        by show (100 : Nat) + 1 ≤ 2 ^ 64; omega, fun _ h => (by cases h), Bytes.ok_whole⟩
  · intro i h e hev
    exact (occursNoDevWrite hev).elim

theorem occursTemporal : Temporal occursX := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    refine Or.inl ?_
    cases ev with
    | alloc _ _ _ _ _ _ _ _ _ shp => cases huses
    | allocFail _ _ _ _ _ _ _ _ _ _ => cases huses
    | fault _ _ => cases huses
    | lockWait _ _ => cases huses
    | tick _ _ => cases huses
    | touch _ _ _ => cases huses
    | spec _ _ _ _ _ => cases huses
    | noise _ => cases huses
    | writeBack _ => cases huses
    | glitch _ _ _ _ _ => cases huses
    | clockJump => cases huses
    | crashWarm => cases huses
    | resetDev _ => cases huses
    | allocFresh _ _ _ _ _ _ _ _ _ _ _ _ => cases huses
    | preempt _ _ _ => cases huses
    | undRead _ => cases huses
    | undWrite _ _ => cases huses
    | undSet _ _ _ _ _ _ => cases huses
    | copyOut _ => cases huses
    | physObs _ => cases huses
    | restore => cases huses
    | undRegRead _ _ _ => cases huses
    | aliasPage _ _ _ => cases huses
    | physObsCF _ _ _ => cases huses
    | hwFlip _ _ => cases huses
    | fork => cases huses
    | glitchPc _ _ _ _ _ _ => cases huses
    | devWrite _ _ => exact (occursNoDevWrite hev).elim
    | drainDev _ => cases huses
    | drainDevTo _ _ _ => cases huses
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
    | quarantine cq hq shp =>
      obtain ⟨h1, h2⟩ := huses
      rcases uniqQuarantine i cq hq shp hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · subst h1
        subst h2
        exact ⟨holdsHqQuar, liveHqat19⟩
      · subst h1
        subst h2
        exact ⟨holdsHpRquar, liveHpAt46⟩
    | endCtx _ => cases huses
    | spawn _ _ _ => cases huses
    | spawnFail _ _ _ => cases huses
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
    | ctEq cc aa bb dd fa fb t =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCtEq i cc aa bb dd fa fb _ hev
      subst h1
      rcases h2 with rfl | rfl <;> exact ⟨holdsH0ctEq, liveH0at34⟩
    | protect cpr hpr shp =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl⟩ := uniqProtect i cpr hpr shp hev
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
    | revoke cr hr shp =>
      obtain ⟨h1, h2⟩ := huses
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke i cr hr shp hev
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
  · intro i l hi
    exact (occursNoDrain hi).elim
  · intro i h e v hi
    exact (occursNoDrainTo hi).elim
  · intro i h e v w hi _
    exact (occursNoDrainTo hi).elim

theorem occursRaceFree : RaceFree occursX := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne hloc hw hna
  obtain ⟨rfl, _, rfl, _, _⟩ := uniqAccess i h1 e1 a1 d1 hi
  obtain ⟨rfl, _, rfl, _, _⟩ := uniqAccess j h2 e2 a2 d2 hj
  exact absurd rfl hne
  · intro i j h e a d l w hh ee _ hdrain _ _ _
    exact (occursNoDrain hdrain).elim
  · intro i j l w hh ee h e a d hdrain _ _ _
    exact (occursNoDrain hdrain).elim
  · intro i j h e a d h' e' v w hi hdrain _ _ _
    exact (occursNoDrainTo hdrain).elim
  · intro i j h' e' v w h e a d hdrain _ _ _ _
    exact (occursNoDrainTo hdrain).elim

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
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hev hh
    rcases uniqEndCtx i c shp hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨s, _, hg, _⟩ := hh
      exact absurd hg (occursNoGives2 h s)
    · obtain ⟨s, _, hg, _⟩ := hh
      exact absurd hg (occursNoGives99 h s)
  · intro i c l r shp hev
    refine ⟨?_, ?_⟩
    · intro a ha hai
      obtain ⟨ha32, -, -, -⟩ := uniqLockAcquire a c l r ha
      have hf := occursHbForward _ _ hai
      rcases uniqEndCtx i c shp hev with ⟨hi, -⟩ | ⟨hi, -⟩ <;> omega
    · intro w hw hwi
      have hf := occursHbForward _ _ hwi
      have hwlt := occursEvLt w _ hw
      rcases uniqEndCtx i c shp hev with ⟨hi, -⟩ | ⟨hi, -⟩ <;> interval_cases w <;> cases hw <;> omega
  · exact occursNoLeakSwitch.1
  · exact occursNoLeakSwitch.2
  · intro i c₀ c hsx l r shp hev
    refine ⟨?_, ?_⟩
    · intro a ha hai
      obtain ⟨-, hac, -, -⟩ := uniqLockAcquire a c l r ha
      obtain ⟨-, -, hpc, -⟩ := uniqPreempt i c₀ c hsx _ hev
      rw [hac] at hpc
      cases hpc
    · intro w hw hwi
      obtain ⟨-, -, hpc, -⟩ := uniqPreempt i c₀ c hsx _ hev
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
      rcases hk with hk | hk
      · have hk0 := uniqCrash k hk
        subst hk0
        exact absurd (occursHbForward 32 0 hb) (by decide)
      · have hk0 := uniqCrashWarm k hk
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
  intro i c a b dur fa fb told n hev hn
  cases hn
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqCtEq i c a b dur fa fb told hev
  rfl

theorem occursNoDownFlow : NoDownFlow occursX (fun ch => ch) := by
  intro i c m ch r a hev
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := uniqSend i c m ch r a hev
  exact (by decide)

end Gabbro.Core.Axiomatic
