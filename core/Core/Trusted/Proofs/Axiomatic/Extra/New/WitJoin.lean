module

public import Core.Trusted.Proofs.Axiomatic.Extra.Lock
import Mathlib.Tactic.IntervalCases

/-
  Two of the further legs of B, each broken by a one-event execution that keeps every other leg of the
  goal: a join of a context that never ended breaks `JoinEnded`, and an acquisition that no wait precedes
  breaks `LockFifo`.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A join of context `1` by context `0`, with no end before it. -/
def evsJoin : List Ev := [.join 0 1]

def xJoin : Execution := Execution.ofList evsJoin (fun _ => 0)

def PJoin : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

/-- Every event of the join run is its only entry. -/
theorem xJoin_cases : ∀ i (e : Ev), xJoin.event i = some e → i = 0 ∧ e = .join 0 1 := by
  intro i e h
  have h' : ([.join 0 1] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- Every event of the join run is its only entry, read off the list. -/
theorem xJoin_cases' {i : Nat} {e : Ev} (h : (fun k => evsJoin[k]?) i = some e) : i = 0 ∧ e = .join 0 1 :=
  xJoin_cases i e h

/-- The join run has no synchronisation. -/
theorem xJoin_noSw : ∀ i j, ¬ Sw xJoin i j := by
  intro i j hs
  rcases hs with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, _⟩ | ⟨_, hh⟩ | ⟨c, c', d, e, _, hi, hj, hc, _⟩ |
    ⟨c, c', _shp, hi, _⟩ | ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · rcases hh with ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ |
      ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩
    · obtain ⟨_, heq⟩ := xJoin_cases' hi; cases heq
    · obtain ⟨_, heq⟩ := xJoin_cases' hi; cases heq
    · rcases hi with hi | hi <;> (obtain ⟨_, heq⟩ := xJoin_cases' hi; cases heq)

    · obtain ⟨_, heq⟩ := xJoin_cases' hi; cases heq
    · obtain ⟨_, heq⟩ := xJoin_cases' hi; cases heq
    · obtain ⟨_, heq⟩ := xJoin_cases' hi; cases heq
    · rcases hi with hi | hi <;> (obtain ⟨_, heq⟩ := xJoin_cases' hi; cases heq)

    · obtain ⟨_, heq⟩ := xJoin_cases' hi; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hp.1; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq

/-- The join run is well formed. -/
theorem xJoin_wf : xJoin.WellFormed := ofList_wellFormed _ _ xJoin_noSw

/-- The join run keeps every one of the nineteen guarantees of B. -/
theorem xJoin_guarantees {o : Gabbro.Core.Ref.Ctx → Bool} : ∀ j, j < guaranteeCount →
    (GuaranteeList xJoin (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) o true)[j]! := by
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · exact xJoin_wf
  · refine ⟨⟨fun i h e a d hi => ?_, fun i h e hi => ?_⟩, fun i c a b d fa fb told hi => ?_⟩ <;>
      (obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i ev c h hi hu
      obtain ⟨_, rfl⟩ := xJoin_cases _ _ hi
      exact (hu : False).elim
    · intro i c key dest hi
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i c key nl v purpose algo dur nf hi
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro f g base gen hf _
      rcases hf with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
        (obtain ⟨_, heq2⟩ := xJoin_cases _ _ heq; cases heq2)
    · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca _
      rcases hca with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (obtain ⟨_, heq2⟩ := xJoin_cases _ _ heq; cases heq2)
    · intro i l w h e hi _
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i l hi
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i h e v hi
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i h e v w hi _
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · refine ⟨?_, ?_⟩
    · intro a b s g o l k p ha
      rcases ha with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (obtain ⟨_, heq2⟩ := xJoin_cases _ _ heq; cases heq2)
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha _
      rcases ha with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (obtain ⟨_, heq2⟩ := xJoin_cases _ _ heq; cases heq2)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hdrain; cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hdrain; cases heq
    · intro i j h e a d h' e' v w _ hdrain _ _
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hdrain; cases heq
    · intro i j h' e' v w h e a d hdrain _ _ _
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hdrain; cases heq
  · refine ⟨fun i h e a d hi => ?_, fun i c m ch r a hi => ?_, fun i c d h a shp hi => ?_⟩ <;>
      (obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi _
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i c l r shp hi
      refine ⟨fun a ha _ => ?_, fun w hw _ => ?_⟩ <;>
        (obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq)
    · intro i c d h shp hi _
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i c d l r shp hi
      refine ⟨fun a ha _ => ?_, fun w hw _ => ?_⟩ <;>
        (obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq)
    · intro i c₀ c hsx l r shp hi
      refine ⟨fun a ha _ => ?_, fun w hw _ => ?_⟩ <;>
        (obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq)
  · intro i c d h a shp hi
    obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩ <;>
      (obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq)
  · intro i e a c m he hcite _
    obtain ⟨_, rfl⟩ := xJoin_cases _ _ he
    cases hcite
  · intro i c a b dur fa fb told n hi _
    obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · intro i c m ch r a hi
    obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      rcases hc with ⟨c, dur, _, _, hn⟩ | ⟨c, dur, _, _, _, hn⟩ <;>
        (obtain ⟨_, heq⟩ := xJoin_cases _ _ hn; cases heq)
    · intro i c key nonce purpose algo d nf hi
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i c key dest hi
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i c a b dur fa fb told hct
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hct; cases heq
    · intro i c key dest hi
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i hi
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · intro i hi
      obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hi => ?_,
      fun i h hi => ?_⟩
    · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;> (obtain ⟨_, heq⟩ := xJoin_cases _ _ he; cases heq)
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;> (obtain ⟨_, heq⟩ := xJoin_cases _ _ he; cases heq)
  · intro d b hb
    cases hb
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact exclusive_ofList _ _ rfl
  · exact readsFromReal_ofList _ _ rfl

/-- The join run keeps every further leg but its join leg and the legs beyond the nineteen. -/
theorem xJoin_faithfulLockSilent : FaithfulB xJoin ∧ LockFifo xJoin ∧ PreemptSilent xJoin (fun _ => false) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j h e a d hj
    obtain ⟨_, heq⟩ := xJoin_cases _ _ hj; cases heq
  · intro j h e a d w hj
    obtain ⟨_, heq⟩ := xJoin_cases _ _ hj; cases heq
  · intro i j c c' l hi
    obtain ⟨_, heq⟩ := xJoin_cases _ _ hi; cases heq
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ h1
    obtain ⟨_, heq⟩ := xJoin_cases _ _ h1; cases heq
  · intro a c l r ha
    obtain ⟨_, heq⟩ := xJoin_cases _ _ ha; cases heq
  · intro w₁ w₂ c l h1
    obtain ⟨_, heq⟩ := xJoin_cases _ _ h1; cases heq
  · intro c _
    by_cases hc0 : c = 0
    · subst hc0
      refine ⟨[(0, .join 0 1)], ⟨?_, ?_, List.pairwise_singleton _ _⟩,
        fun j c₀ hs shp hj p _ _ => ?_, fun j c₀ hs shp hj p _ _ _ => ?_⟩
      · intro i e hi _
        obtain ⟨rfl, rfl⟩ := xJoin_cases i e hi
        exact List.mem_singleton_self _
      · intro p hp
        rw [List.mem_singleton] at hp
        obtain rfl := hp
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨_, heq⟩ := xJoin_cases _ _ hj; cases heq
      · obtain ⟨_, heq⟩ := xJoin_cases _ _ hj; cases heq
    · refine ⟨[], ⟨?_, ?_, List.Pairwise.nil⟩,
        fun j c₀ hs shp hj p _ _ => ?_, fun j c₀ hs shp hj p _ _ _ => ?_⟩
      · intro i e hi hctx
        obtain ⟨_, rfl⟩ := xJoin_cases i e hi
        rcases hctx with ⟨h1, _⟩ | h1 | h1
        · exact (hc0 h1.symm).elim
        · cases h1
        · cases h1
      · intro p hp
        cases hp
      · obtain ⟨_, heq⟩ := xJoin_cases _ _ hj; cases heq
      · obtain ⟨_, heq⟩ := xJoin_cases _ _ hj; cases heq

/-- The join run breaks `JoinEnded` and keeps every other leg of the goal over B. -/
theorem indepJoin : (∀ j, j < 19 → (GuaranteeList xJoin (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
      (fun _ => false) true)[j]!) ∧
    (∀ j, j < 16 → (bExtraList xJoin PJoin).getD j True) ∧
    FaithfulB xJoin ∧ LockFifo xJoin ∧ PreemptSilent xJoin (fun _ => false) ∧ ¬ JoinEnded xJoin := by
  refine ⟨xJoin_guarantees, ?_, xJoin_faithfulLockSilent.1, xJoin_faithfulLockSilent.2.1,
    xJoin_faithfulLockSilent.2.2, fun h => ?_⟩
  · intro j hj
    interval_cases j <;> first
      | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
      | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
      | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
      | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
      | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
      | exact switchesDeclared_of rfl
  · obtain ⟨e, shp, he, _, _⟩ := h 0 0 1 rfl
    rcases he with he | ⟨c₀, hs, shp, he⟩ <;>
      (obtain ⟨_, heq⟩ := xJoin_cases _ _ he; cases heq)

/-- An acquisition of lock `0` at rank `1` by context `0`, with no wait before it. -/
def evsLock : List Ev := [.lockAcquire 0 0 1]

def xLock : Execution := Execution.ofList evsLock (fun _ => 0)

def PLock : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

/-- Every event of the lock run is its only entry. -/
theorem xLock_cases : ∀ i (e : Ev), xLock.event i = some e → i = 0 ∧ e = .lockAcquire 0 0 1 := by
  intro i e h
  have h' : ([.lockAcquire 0 0 1] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- Every event of the lock run is its only entry, read off the list. -/
theorem xLock_cases' {i : Nat} {e : Ev} (h : (fun k => evsLock[k]?) i = some e) : i = 0 ∧ e = .lockAcquire 0 0 1 :=
  xLock_cases i e h

/-- The lock run has no synchronisation. -/
theorem xLock_noSw : ∀ i j, ¬ Sw xLock i j := by
  intro i j hs
  rcases hs with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, _⟩ | ⟨_, hh⟩ | ⟨c, c', d, e, _, hi, hj, hc, _⟩ |
    ⟨c, c', _shp, hi, _⟩ | ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq
  · rcases hh with ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ |
      ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩
    · obtain ⟨_, heq⟩ := xLock_cases' hi; cases heq
    · obtain ⟨_, heq⟩ := xLock_cases' hi; cases heq
    · rcases hi with hi | hi <;> (obtain ⟨_, heq⟩ := xLock_cases' hi; cases heq)

    · obtain ⟨_, heq⟩ := xLock_cases' hi; cases heq
    · obtain ⟨_, heq⟩ := xLock_cases' hi; cases heq
    · obtain ⟨_, heq⟩ := xLock_cases' hi; cases heq
    · rcases hi with hi | hi <;> (obtain ⟨_, heq⟩ := xLock_cases' hi; cases heq)

    · obtain ⟨_, heq⟩ := xLock_cases' hi; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hp.1; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq
  · obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq

/-- The lock run is well formed. -/
theorem xLock_wf : xLock.WellFormed := ofList_wellFormed _ _ xLock_noSw

/-- The lock run keeps the lock discipline: one acquisition, held by nobody before it. -/
theorem xLock_lockDiscipline : LockDiscipline xLock := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hi
    obtain ⟨rfl, heq⟩ := xLock_cases _ _ hi
    simp only [Ev.lockAcquire.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    refine ⟨?_, fun s l' r' hpo _ _ => ?_⟩
    · rintro ⟨s, _, hpo, _, _⟩
      exact absurd hpo.1 (by omega)
    · exact absurd hpo.1 (by omega)
  · intro i c l hi
    obtain ⟨_, heq⟩ := xLock_cases _ _ hi; cases heq

/-- The lock run keeps mutual exclusion: one acquisition only. -/
theorem xLock_lockExclusive : LockExclusive xLock := by
  intro i j c c' l r r' hi hj hij
  obtain ⟨hi0, _⟩ := xLock_cases _ _ hi
  obtain ⟨hj0, _⟩ := xLock_cases _ _ hj
  exact (hij (hi0.trans hj0.symm)).elim

/-- The lock run keeps every one of the nineteen guarantees of B. -/
theorem xLock_guarantees : ∀ j, j < guaranteeCount →
    (GuaranteeList xLock (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]! :=
  lockish_guarantees rfl _ _ rfl xLock_wf xLock_lockDiscipline xLock_lockExclusive

/-- The lock run keeps every further leg but its ticket leg and the legs beyond the nineteen. -/
theorem xLock_faithfulJoinSilent : FaithfulB xLock ∧ JoinEnded xLock ∧ PreemptSilent xLock (fun _ => false) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro j h e a d hj
    obtain ⟨_, heq⟩ := xLock_cases _ _ hj; cases heq
  · intro j h e a d w hj
    obtain ⟨_, heq⟩ := xLock_cases _ _ hj; cases heq
  · intro j c c' hj
    obtain ⟨_, heq⟩ := xLock_cases _ _ hj; cases heq
  · intro c _
    by_cases hc0 : c = 0
    · subst hc0
      refine ⟨[(0, .lockAcquire 0 0 1)], ⟨?_, ?_, List.pairwise_singleton _ _⟩,
        fun j c₀ hs shp hj p _ _ => ?_, fun j c₀ hs shp hj p _ _ _ => ?_⟩
      · intro i e hi _
        obtain ⟨rfl, rfl⟩ := xLock_cases i e hi
        exact List.mem_singleton_self _
      · intro p hp
        rw [List.mem_singleton] at hp
        obtain rfl := hp
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨_, heq⟩ := xLock_cases _ _ hj; cases heq
      · obtain ⟨_, heq⟩ := xLock_cases _ _ hj; cases heq
    · refine ⟨[], ⟨?_, ?_, List.Pairwise.nil⟩,
        fun j c₀ hs shp hj p _ _ => ?_, fun j c₀ hs shp hj p _ _ _ => ?_⟩
      · intro i e hi hctx
        obtain ⟨_, rfl⟩ := xLock_cases i e hi
        rcases hctx with ⟨h1, _⟩ | h1 | h1
        · exact (hc0 h1.symm).elim
        · cases h1
        · cases h1
      · intro p hp
        cases hp
      · obtain ⟨_, heq⟩ := xLock_cases _ _ hj; cases heq
      · obtain ⟨_, heq⟩ := xLock_cases _ _ hj; cases heq

/-- The lock run breaks `LockFifo` and keeps every other leg of the goal over B. -/
theorem indepLock : (∀ j, j < 19 → (GuaranteeList xLock (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
      (fun _ => false) true)[j]!) ∧
    (∀ j, j < 16 → (bExtraList xLock PLock).getD j True) ∧
    FaithfulB xLock ∧ JoinEnded xLock ∧ PreemptSilent xLock (fun _ => false) ∧ ¬ LockFifo xLock := by
  refine ⟨xLock_guarantees, ?_, xLock_faithfulJoinSilent.1, xLock_faithfulJoinSilent.2.1,
    xLock_faithfulJoinSilent.2.2, fun h => ?_⟩
  · intro j hj
    interval_cases j <;> first
      | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
      | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
      | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
      | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
      | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
      | exact switchesDeclared_of rfl
  · obtain ⟨w, hw, _, _⟩ := h.2.2.1 0 0 0 1 rfl
    obtain ⟨_, heq⟩ := xLock_cases _ _ hw
    cases heq

end Gabbro.Core.Axiomatic
