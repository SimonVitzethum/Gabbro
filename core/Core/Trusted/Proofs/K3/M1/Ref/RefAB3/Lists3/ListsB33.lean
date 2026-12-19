module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB32
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  Runtime consistency of a classified execution with one allocation
  and writes reading no source; the `EventsOf` readings of the
  erasure-ordered execution; and the happens-before key lemma: the
  only context-`0` event that happens-before a context-`1` event at
  or after the spawn is the spawn itself.
-/

/-- Runtime consistency when the only allocation stands at index
    `k0` with positive size inside the address word, every access
    is a write with `rf = none`, and there is no crash, lock wait,
    join or lock acquisition. -/
theorem runtime_of_classified_alloc_access {x : Execution} {k0 : Nat} (hx : x.WellFormed)
    (hnoCrash : ∀ {k : Nat}, x.event k = some .crash → False)
    (hnoWait : ∀ {k c l : Nat}, x.event k = some (.lockWait c l) → False)
    (hnoJoin : ∀ {k c c' : Nat}, x.event k = some (.join c c') → False)
    (hnoAcq : ∀ {k c l r : Nat}, x.event k = some (.lockAcquire c l r) → False)
    (halloc : ∀ {k c base size gen owner label purpose du shp : Nat}
      {kind : CellKind} {ly : Nat → Option (Nat × Nat)},
      x.event k = some (.alloc c base size gen owner label kind purpose du ly shp) →
        k = k0 ∧ 0 < size ∧ base + size ≤ 2 ^ 64)
    (hacc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      x.event k = some (.access hh e a d) → e.rf = none ∧ e.kind = .write) :
    Runtime x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a b s g o l kd p hc
      obtain ⟨c, du, ly, _, ha⟩ := hc
      exact ⟨(halloc ha).2.1, (halloc ha).2.2⟩
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 hc2 hne _ _
      obtain ⟨c, du, ly, _, ha1⟩ := hc1
      obtain ⟨c', du', ly', _, ha2⟩ := hc2
      exact (hne ((halloc ha1).1.trans (halloc ha2).1.symm)).elim
  · intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ hne ha hb
    exact hne ((halloc ha).1.trans (halloc hb).1.symm)
  · intro j hh e a d w hj hw
    have hrf := (hacc hj).1
    rw [hrf] at hw
    cases hw
  · intro j hh e a d w hj hw
    have hrf := (hacc hj).1
    rw [hrf] at hw
    cases hw
  · intro i j c c' l r r' hi
    exact (hnoAcq hi).elim
  · intro j hh e a d hj hk _ _ _
    exact (hk (hacc hj).2).elim
  · intro k i hk
    exact (hnoCrash hk).elim
  · intro i j c c' l hi
    exact (hnoWait hi).elim
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ hw1
    exact (hnoWait hw1).elim
  · refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
      fun i j k h1 h2 => Nat.lt_trans h1 h2, ?_,
      fun i j _ _ hb => hx.hbForward i j hb, ?_⟩
    · intro i j _ _ hij
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact Or.inl h
      · exact absurd h hij
      · exact Or.inr h
    · intro j hh e a d w v hj _ hk hw
      have hrf := (hacc hj).1
      rw [hrf] at hw
      cases hw
  · intro j c c' hj
    exact (hnoJoin hj).elim
  · intro a c l r ha
    exact (hnoAcq ha).elim
  · intro w₁ w₂ c l hw1
    exact (hnoWait hw1).elim

/-- Every event of the erasure-ordered list is one of its seven
    distinct events. -/
theorem evsEraseB12_mem {i : Nat} {e : Ev} (h : evsEraseB12[i]? = some e) :
    e ∈ [tickEvN, touchEvN, allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11,
      touchEvB11] := by
  have hm := List.mem_of_getElem? h
  simp only [evsEraseB12, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      eq_self_iff_true, true_or, or_true, false_or]

/-- No fault stands in the erasure-ordered list. -/
theorem eraseB12_no_fault {i l v : Nat} (hi : evsEraseB12[i]? = some (.fault l v)) : False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No crash stands in the erasure-ordered list. -/
theorem eraseB12_no_crash {i : Nat} (hi : evsEraseB12[i]? = some .crash) : False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No noise stands in the erasure-ordered list. -/
theorem eraseB12_no_noise {i cell w : Nat} (hi : evsEraseB12[i]? = some (.noise cell w)) :
    False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No write-back stands in the erasure-ordered list. -/
theorem eraseB12_no_writeBack {i l : Nat} (hi : evsEraseB12[i]? = some (.writeBack l)) :
    False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

theorem eraseB12_no_drainDev {i l : Nat} (hi : evsEraseB12[i]? = some (.drainDev l)) :
    False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

theorem eraseB12_no_devWrite {i : Nat} {hh : Handle} {e : Event}
    (hi : evsEraseB12[i]? = some (.devWrite hh e)) :
    False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No forced exit stands in the erasure-ordered list. -/
theorem eraseB12_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsEraseB12[i]? = some (.preempt c c' hs shp)) : False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No lock wait stands in the erasure-ordered list. -/
theorem eraseB12_no_lockWait {i c l : Nat} (hi : evsEraseB12[i]? = some (.lockWait c l)) :
    False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No join stands in the erasure-ordered list. -/
theorem eraseB12_no_join {i c c' : Nat} (hi : evsEraseB12[i]? = some (.join c c')) : False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No lock acquisition stands in the erasure-ordered list. -/
theorem eraseB12_no_lockAcquire {i c l r : Nat}
    (hi : evsEraseB12[i]? = some (.lockAcquire c l r)) : False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No reception stands in the erasure-ordered list. -/
theorem eraseB12_no_recv {i c : Nat} {m : Message}
    (hi : evsEraseB12[i]? = some (.recv c m)) : False := by
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No domain switch stands in the erasure-ordered list. -/
theorem eraseB12_no_switch {i c d : Nat} : evsEraseB12[i]? ≠ some (Ev.switchDomain c d shp) := by
  intro hi
  have hm := evsEraseB12_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- The allocation of the erasure-ordered list stands at index `2`,
    `512` words at base `0`. -/
theorem eraseB12_allocEv {i c b s g o l p du : Nat} {kd : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evsEraseB12[i]? = some (.alloc c b s g o l kd p du ly shp)) :
    i = 2 ∧ s = 512 ∧ b = 0 := by
  have hc := evsEraseB12_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [allocEv16, Ev.alloc.injEq] at hcase
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcase
    exact ⟨rfl, rfl, rfl⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [spawnEvB11, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [storeEvB12, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [eraseEvB12, reduceCtorEq] at hcase
  · simp only [tickEvB11, reduceCtorEq] at hcase
  · simp only [touchEvB11, reduceCtorEq] at hcase

/-- The accesses of the erasure-ordered list are the store at index
    `10`: a write reading no source in context `0`. -/
theorem eraseB12_accessEv {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evsEraseB12[i]? = some (.access hh e a d)) :
    e.rf = none ∧ e.kind = .write ∧ e.ctx = 0 := by
  have hc := evsEraseB12_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [allocEv16, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [spawnEvB11, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [storeEvB12, Ev.access.injEq] at hcase
    obtain ⟨-, rfl, -, -⟩ := hcase
    exact ⟨rfl, rfl, rfl⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [eraseEvB12, reduceCtorEq] at hcase
  · simp only [tickEvB11, reduceCtorEq] at hcase
  · simp only [touchEvB11, reduceCtorEq] at hcase

/-- Context `0` is in domain `0` throughout the erasure-ordered
    execution. -/
theorem eraseB12_dom (i : Nat) : xEraseB12.DomainAt 0 i 0 := by
  refine Or.inr ⟨fun s d' _ hs => (eraseB12_no_switch hs).elim, Or.inr ⟨?_, rfl⟩⟩
  intro s c₀ d' hs
  have hsp := evsEraseB12_cases hs
  rcases hsp with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [allocEv16, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [spawnEvB11, Ev.spawn.injEq] at hcase
    obtain ⟨-, h01, -⟩ := hcase
    exact absurd h01 (by omega)
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [storeEvB12, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [eraseEvB12, reduceCtorEq] at hcase
  · simp only [tickEvB11, reduceCtorEq] at hcase
  · simp only [touchEvB11, reduceCtorEq] at hcase

/-- The events of context `0` in the erasure-ordered execution. -/
theorem heventsErase0 : xEraseB12.EventsOf 0
    ((idxFrom 0 [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
        spawnEvB11, tickEvN, touchEvN]) ++
      (idxFrom 12 [storeEvB12, tickEvN, touchEvN])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hc := evsEraseB12_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨0, tickEvN, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨1, touchEvN, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨2, allocEv16, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨3, tickEvN, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨4, touchEvN, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨5, tickEvN, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨6, touchEvN, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨7, tickEvN, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨8, touchEvN, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨9, spawnEvB11, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨10, tickEvN, hi, rfl⟩)
    · exact List.mem_append_left _ (mem_idxFrom.mpr ⟨11, touchEvN, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨0, storeEvB12, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨1, tickEvN, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨2, touchEvN, hi, rfl⟩)
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((1 : Nat) = 0)) hctx)
      · simp only [eraseEvB12, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((1 : Nat) = 0)) hctx)
      · simp only [tickEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((1 : Nat) = 0)) hctx)
      · simp only [touchEvB11, reduceCtorEq] at hcrash
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
      have hevm : e ∈ [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
          spawnEvB11, tickEvN, touchEvN] := List.mem_of_getElem? hj
      have hjlen : j < 12 := (List.getElem_of_getElem? hj).1
      refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
      · show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [storeEvB12, tickEvN, touchEvN] ++
          [eraseEvB12, tickEvB11, touchEvB11])[0 + j]? = some e
        have hb1 : 0 + j < 15 := by omega
        have hb2 : 0 + j < 12 := by omega
        rw [List.getElem?_append_left hb1, List.getElem?_append_left hb2]
        simpa only [Nat.zero_add] using hj
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
      have hevm : e ∈ [storeEvB12, tickEvN, touchEvN] := List.mem_of_getElem? hj
      refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
      · show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [storeEvB12, tickEvN, touchEvN] ++
          [eraseEvB12, tickEvB11, touchEvB11])[12 + j]? = some e
        have hb1 : 12 + j < 15 := by
          have hjlen : j < 3 := (List.getElem_of_getElem? hj).1
          omega
        have hb2 : 12 ≤ 12 + j := by omega
        rw [List.getElem?_append_left hb1, List.getElem?_append_right hb2]
        simpa only [List.length_append, List.length_cons, List.length_nil,
          Nat.add_sub_cancel_left] using hj
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl <;> rfl
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · have h := pairwise_idxFrom_hb_append (pre := []) (es :=
        [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN, spawnEvB11,
          tickEvN, touchEvN]) (post := [storeEvB12, tickEvN, touchEvN, eraseEvB12,
        tickEvB11, touchEvB11]) (dom := fun _ => 0) (dur := none)
        (fun e he => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        (fun e he => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      rw [show (([] ++ [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN]) ++ ([storeEvB12, tickEvN, touchEvN, eraseEvB12,
            tickEvB11, touchEvB11])) =
          [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN, spawnEvB11,
            tickEvN, touchEvN] ++ [storeEvB12, tickEvN, touchEvN, eraseEvB12, tickEvB11,
            touchEvB11] from by simp only [List.append_assoc, List.nil_append]] at h
      exact h
    · have h := pairwise_idxFrom_hb_append (pre :=
        [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN, spawnEvB11,
          tickEvN, touchEvN]) (es := [storeEvB12, tickEvN, touchEvN])
        (post := [eraseEvB12, tickEvB11, touchEvB11]) (dom := fun _ => 0) (dur := none)
        (fun e he => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> rfl)
        (fun e he => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> rfl)
      rw [show [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN].length = 12 from rfl] at h
      exact h
    · intro p hp q hq
      obtain ⟨j, ep, hjp, rfl⟩ := mem_idxFrom.mp hp
      obtain ⟨j2, eq, hjq, rfl⟩ := mem_idxFrom.mp hq
      have hjlen : j < 12 := (List.getElem_of_getElem? hjp).1
      have hj2len : j2 < 3 := (List.getElem_of_getElem? hjq).1
      have hemm : ep ∈ [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
          spawnEvB11, tickEvN, touchEvN] := List.mem_of_getElem? hjp
      have hemm2 : eq ∈ [storeEvB12, tickEvN, touchEvN] := List.mem_of_getElem? hjq
      have hepctx : ep.ctx = 0 := by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hemm
        rcases hemm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have heqctx : eq.ctx = 0 := by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hemm2
        rcases hemm2 with rfl | rfl | rfl <;> rfl
      have hepof : ep.ofHw = false := by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hemm
        rcases hemm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have heqof : eq.ofHw = false := by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hemm2
        rcases hemm2 with rfl | rfl | rfl <;> rfl
      have hevp : evsEraseB12[0 + j]? = some ep := by
        have hjlen : j < 12 := (List.getElem_of_getElem? hjp).1
        show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [storeEvB12, tickEvN, touchEvN] ++
          [eraseEvB12, tickEvB11, touchEvB11])[0 + j]? = some ep
        have hb1 : 0 + j < 15 := by omega
        have hb2 : 0 + j < 12 := by omega
        rw [List.getElem?_append_left hb1, List.getElem?_append_left hb2]
        simpa only [Nat.zero_add] using hjp
      have hevq : evsEraseB12[12 + j2]? = some eq := by
        have hj2len : j2 < 3 := (List.getElem_of_getElem? hjq).1
        show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [storeEvB12, tickEvN, touchEvN] ++
          [eraseEvB12, tickEvB11, touchEvB11])[12 + j2]? = some eq
        have hb1 : 12 + j2 < 15 := by omega
        have hb2 : 12 ≤ 12 + j2 := by omega
        rw [List.getElem?_append_left hb1, List.getElem?_append_right hb2]
        simpa only [List.length_append, List.length_cons, List.length_nil,
          Nat.add_sub_cancel_left] using hjq
      exact Hb.po ⟨by omega, ep, eq, hevp, hevq, hepctx.trans heqctx.symm, hepof, heqof⟩

end Gabbro.Core.Goal.M1.RefAB3
