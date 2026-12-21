module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursLive
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursConsistentA

/-
  The witness run is consistent: it is well formed and satisfies every single-run guarantee. Most
  guarantees hold because the run avoids the events or parameters they speak about; the positive ones
  (ownership, liveness, provenance, discipline, barriers, jumps, wraps) follow from the lemmas about
  the run. In addition, consistency is equivalent to holding all entries of the guarantee list.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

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
  · refine ⟨⟨?_, ?_⟩, ?_⟩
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
    · intro i hi
      have hev2 : occursEvs[i]? = some (Ev.fork) := hi
      have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
        simp only [occursEvs, List.length_cons, List.length_nil]; omega)
      interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hev2 <;> cases hev2

theorem occursErasure : Erasure occursX (fun _ => false) := by
  refine ⟨fun i c d' _ _ _ _ w h e a dur hw hwr _ _ _ => ?_, fun i c d' _ _ _ _ w h e a dur hw hwr _ _ _ _ => ?_,
    fun i h hend _ _ _ _ _ _ _ _ _ _ _ => ?_, fun i h hend _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
  · obtain ⟨_, _, he, _, _⟩ := uniqAccess w h e a dur hw
    subst he
    cases hwr
  · obtain ⟨_, _, he, _, _⟩ := uniqAccess w h e a dur hw
    subst he
    cases hwr
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    · have hev2 : occursEvs[i]? = some (.free c h dur shp) := he
      have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
        simp only [occursEvs, List.length_cons, List.length_nil]; omega)
      interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hev2 <;> cases hev2
    · have hev2 : occursEvs[i]? = some (.quarantine c h shp) := he
      have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
        simp only [occursEvs, List.length_cons, List.length_nil]; omega)
      interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hev2 <;> cases hev2
    · have hev2 : occursEvs[i]? = some (.revoke c h shp) := he
      have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
        simp only [occursEvs, List.length_cons, List.length_nil]; omega)
      interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hev2 <;> cases hev2
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    · have hev2 : occursEvs[i]? = some (.free c h dur shp) := he
      have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
        simp only [occursEvs, List.length_cons, List.length_nil]; omega)
      interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hev2 <;> cases hev2
    · have hev2 : occursEvs[i]? = some (.quarantine c h shp) := he
      have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
        simp only [occursEvs, List.length_cons, List.length_nil]; omega)
      interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hev2 <;> cases hev2
    · have hev2 : occursEvs[i]? = some (.revoke c h shp) := he
      have hlt : i < 100 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hev2).1 (by
        simp only [occursEvs, List.length_cons, List.length_nil]; omega)
      interval_cases i <;> simp only [occursEvs, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hev2 <;> cases hev2

/-- The witness run acquires its lock once, so mutual exclusion holds. -/
theorem occursLockExclusive : LockExclusive occursX := by
  intro i j c c' l r r' hi hj hne
  obtain ⟨rfl, _⟩ := uniqLockAcquire i c l r hi
  obtain ⟨rfl, _⟩ := uniqLockAcquire j c' l r' hj
  exact absurd rfl hne

/-- Under the recovery invariant that admits every durable contents, every crash is consistent. -/
theorem occursCrashConsistent : CrashConsistent occursX (fun _ => true) true :=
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
theorem occursConsistent : Consistent occursX (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true :=
  ⟨occursWf, occursSpatial, occursTemporal, occursDisjoint, occursRaceFree, occursCurrent,
    occursNoLeak, occursConfined, occursLockDiscipline, occursAskProvenance,
    occursConstTime, occursNoDownFlow, occursCryptoHygiene, occursErasure, occursBudgetsMet,
    occursRequired, occursCrashConsistent, occursLockExclusive, readsFromReal_ofList _ _ rfl⟩


end Gabbro.Core.Axiomatic
