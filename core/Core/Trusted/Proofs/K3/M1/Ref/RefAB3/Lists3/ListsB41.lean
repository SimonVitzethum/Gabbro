module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB40
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The absence, allocation, access, domain and `EventsOf` facts for
  the race execution.
-/
/-- Every event of the race list is one of its seven
    distinct events. -/
theorem evsRaceB14_mem {i : Nat} {e : Ev} (h : evsRaceB14[i]? = some e) :
    e ∈ [tickEvN, touchEvN, allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11,
      touchEvB11] := by
  have hm := List.mem_of_getElem? h
  simp only [evsRaceB14, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      eq_self_iff_true, true_or, or_true, false_or]

/-- No fault stands in the race list. -/
theorem raceB14_no_fault {i l v : Nat} (hi : evsRaceB14[i]? = some (.fault l v)) : False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No crash stands in the race list. -/
theorem raceB14_no_crash {i : Nat} (hi : evsRaceB14[i]? = some .crash) : False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No noise stands in the race list. -/
theorem raceB14_no_noise {i cell w : Nat} (hi : evsRaceB14[i]? = some (.noise cell w)) :
    False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No write-back stands in the race list. -/
theorem raceB14_no_writeBack {i l : Nat} (hi : evsRaceB14[i]? = some (.writeBack l)) :
    False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

theorem raceB14_no_drainDev {i l : Nat} (hi : evsRaceB14[i]? = some (.drainDev l)) :
    False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

theorem raceB14_no_devWrite {i : Nat} {hh : Handle} {e : Event}
    (hi : evsRaceB14[i]? = some (.devWrite hh e)) :
    False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No forced exit stands in the race list. -/
theorem raceB14_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsRaceB14[i]? = some (.preempt c c' hs shp)) : False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No lock wait stands in the race list. -/
theorem raceB14_no_lockWait {i c l : Nat} (hi : evsRaceB14[i]? = some (.lockWait c l)) :
    False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No join stands in the race list. -/
theorem raceB14_no_join {i c c' : Nat} (hi : evsRaceB14[i]? = some (.join c c')) : False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No lock acquisition stands in the race list. -/
theorem raceB14_no_lockAcquire {i c l r : Nat}
    (hi : evsRaceB14[i]? = some (.lockAcquire c l r)) : False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No reception stands in the race list. -/
theorem raceB14_no_recv {i c : Nat} {m : Message}
    (hi : evsRaceB14[i]? = some (.recv c m)) : False := by
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No domain switch stands in the race list. -/
theorem raceB14_no_switch {i c d : Nat} : evsRaceB14[i]? ≠ some (Ev.switchDomain c d shp) := by
  intro hi
  have hm := evsRaceB14_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- The allocation of the race list stands at index `2`,
    `512` words at base `0`. -/
theorem raceB14_allocEv {i c b s g o l p du : Nat} {kd : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evsRaceB14[i]? = some (.alloc c b s g o l kd p du ly shp)) :
    i = 2 ∧ s = 512 ∧ b = 0 := by
  have hc := evsRaceB14_cases hi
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
  · simp only [storeEvB14C0, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [storeEvB14, reduceCtorEq] at hcase
  · simp only [tickEvB11, reduceCtorEq] at hcase
  · simp only [touchEvB11, reduceCtorEq] at hcase

/-- The accesses of the race list are the store at index
    `10`: a write reading no source in context `0`. -/
theorem raceB14_accessEv {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evsRaceB14[i]? = some (.access hh e a d)) :
    e.rf = none ∧ e.kind = .write := by
  have hc := evsRaceB14_cases hi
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
  · simp only [storeEvB14C0, Ev.access.injEq] at hcase
    obtain ⟨-, rfl, -, -⟩ := hcase
    exact ⟨rfl, rfl⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [storeEvB14, Ev.access.injEq] at hcase
    obtain ⟨-, rfl, -, -⟩ := hcase
    exact ⟨rfl, rfl⟩
  · simp only [tickEvB11, reduceCtorEq] at hcase
  · simp only [touchEvB11, reduceCtorEq] at hcase

/-- Context `0` is in domain `0` throughout the race
    execution. -/
theorem raceB14_dom (i : Nat) : xRaceB14.DomainAt 0 i 0 := by
  refine Or.inr ⟨fun s d' _ hs => (raceB14_no_switch hs).elim, Or.inr ⟨?_, rfl⟩⟩
  intro s c₀ d' hs
  have hsp := evsRaceB14_cases hs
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
  · simp only [storeEvB14C0, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [storeEvB14, reduceCtorEq] at hcase
  · simp only [tickEvB11, reduceCtorEq] at hcase
  · simp only [touchEvB11, reduceCtorEq] at hcase

/-- The events of context `0` in the race execution. -/
theorem heventsRace0 : xRaceB14.EventsOf 0
    ((idxFrom 0 [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
        spawnEvB11, tickEvN, touchEvN]) ++
      (idxFrom 12 [storeEvB14C0, tickEvN, touchEvN])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hc := evsRaceB14_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨0, storeEvB14C0, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨1, tickEvN, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨2, touchEvN, hi, rfl⟩)
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((1 : Nat) = 0)) hctx)
      · simp only [storeEvB14, reduceCtorEq] at hcrash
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
            spawnEvB11, tickEvN, touchEvN] ++ [storeEvB14C0, tickEvN, touchEvN] ++
          [storeEvB14, tickEvB11, touchEvB11])[0 + j]? = some e
        have hb1 : 0 + j < 15 := by omega
        have hb2 : 0 + j < 12 := by omega
        rw [List.getElem?_append_left hb1, List.getElem?_append_left hb2]
        simpa only [Nat.zero_add] using hj
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
      have hevm : e ∈ [storeEvB14C0, tickEvN, touchEvN] := List.mem_of_getElem? hj
      refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
      · show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [storeEvB14C0, tickEvN, touchEvN] ++
          [storeEvB14, tickEvB11, touchEvB11])[12 + j]? = some e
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
          tickEvN, touchEvN]) (post := [storeEvB14C0, tickEvN, touchEvN, storeEvB14,
        tickEvB11, touchEvB11]) (dom := fun _ => 0) (dur := none)
        (fun e he => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        (fun e he => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      rw [show (([] ++ [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN]) ++ ([storeEvB14C0, tickEvN, touchEvN, storeEvB14,
            tickEvB11, touchEvB11])) =
          [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN, spawnEvB11,
            tickEvN, touchEvN] ++ [storeEvB14C0, tickEvN, touchEvN, storeEvB14, tickEvB11,
            touchEvB11] from by simp only [List.append_assoc, List.nil_append]] at h
      exact h
    · have h := pairwise_idxFrom_hb_append (pre :=
        [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN, spawnEvB11,
          tickEvN, touchEvN]) (es := [storeEvB14C0, tickEvN, touchEvN])
        (post := [storeEvB14, tickEvB11, touchEvB11]) (dom := fun _ => 0) (dur := none)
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
      have hemm2 : eq ∈ [storeEvB14C0, tickEvN, touchEvN] := List.mem_of_getElem? hjq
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
      have hevp : evsRaceB14[0 + j]? = some ep := by
        have hjlen : j < 12 := (List.getElem_of_getElem? hjp).1
        show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [storeEvB14C0, tickEvN, touchEvN] ++
          [storeEvB14, tickEvB11, touchEvB11])[0 + j]? = some ep
        have hb1 : 0 + j < 15 := by omega
        have hb2 : 0 + j < 12 := by omega
        rw [List.getElem?_append_left hb1, List.getElem?_append_left hb2]
        simpa only [Nat.zero_add] using hjp
      have hevq : evsRaceB14[12 + j2]? = some eq := by
        have hj2len : j2 < 3 := (List.getElem_of_getElem? hjq).1
        show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [storeEvB14C0, tickEvN, touchEvN] ++
          [storeEvB14, tickEvB11, touchEvB11])[12 + j2]? = some eq
        have hb1 : 12 + j2 < 15 := by omega
        have hb2 : 12 ≤ 12 + j2 := by omega
        rw [List.getElem?_append_left hb1, List.getElem?_append_right hb2]
        simpa only [List.length_append, List.length_cons, List.length_nil,
          Nat.add_sub_cancel_left] using hjq
      exact Hb.po ⟨by omega, ep, eq, hevp, hevq, hepctx.trans heqctx.symm, hepof, heqof⟩


/-- The events of context `1` in the race execution. -/
theorem heventsRace1 : xRaceB14.EventsOf 1 (idxFrom 15 [storeEvB14, tickEvB11, touchEvB11]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hc := evsRaceB14_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [allocEv16, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [spawnEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [storeEvB14C0, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · exact mem_idxFrom.mpr ⟨0, storeEvB14, hi, rfl⟩
    · exact mem_idxFrom.mpr ⟨1, tickEvB11, hi, rfl⟩
    · exact mem_idxFrom.mpr ⟨2, touchEvB11, hi, rfl⟩
  · intro p hp
    obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
    have hevm : e ∈ [storeEvB14, tickEvB11, touchEvB11] := List.mem_of_getElem? hj
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
          spawnEvB11, tickEvN, touchEvN] ++ [storeEvB14C0, tickEvN, touchEvN] ++
        [storeEvB14, tickEvB11, touchEvB11])[15 + j]? = some e
      have hbound : 15 ≤ 15 + j := by omega
      rw [List.getElem?_append_right hbound]
      simpa only [List.length_append, List.length_cons, List.length_nil,
        Nat.add_sub_cancel_left] using hj
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
      rcases hevm with rfl | rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
      rcases hevm with rfl | rfl | rfl <;> rfl
  · apply List.Pairwise.cons
    · intro p hp
      obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
      have hjlen : j < 2 := (List.getElem_of_getElem? hj).1
      interval_cases j
      · exact Hb.po ⟨by omega, storeEvB14, tickEvB11, rfl, rfl, rfl, rfl, rfl⟩
      · exact Hb.po ⟨by omega, storeEvB14, touchEvB11, rfl, rfl, rfl, rfl, rfl⟩
    · apply List.Pairwise.cons
      · intro p hp
        obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
        have hjlen : j < 1 := (List.getElem_of_getElem? hj).1
        interval_cases j
        exact Hb.po ⟨by omega, tickEvB11, touchEvB11, rfl, rfl, rfl, rfl, rfl⟩
      · apply List.Pairwise.cons
        · intro p hp
          exact absurd hp List.not_mem_nil
        · exact List.Pairwise.nil

end Gabbro.Core.Goal.M1.RefAB3
