module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB35

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The event list of `rB13` classified: its only allocation is at `2`, its only access
  at `10` is a write reading no answer, and it contains no fault, crash, noise,
  write-back, preempt, lock wait, join, lock acquire or receipt.
-/

theorem evsEraseB13_allocInfo : ∀ {i : Nat} {c b s g o l p du shp : Nat} {kd : CellKind}
    {ly : Nat → Option (Nat × Nat)},
    evsEraseB13[i]? = some (.alloc c b s g o l kd p du ly shp) →
      i = 2 ∧ 0 < s ∧ b + s ≤ 2 ^ 64 := by
  intro i c b s g o l p du shp kd ly hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [allocEvB13, Ev.alloc.injEq] at hcase
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcase
    refine ⟨rfl, by omega, ?_⟩
    have h512 := pow64_ge_512
    omega
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [clockEvB13, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [storeEvB13, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [switchEvB13, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
theorem evsEraseB13_accessInfo : ∀ {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
    evsEraseB13[i]? = some (.access hh e a d) →
      e.rf = none ∧ e.kind = .write ∧ e.ctx = 0 := by
  intro i hh e a d hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [allocEvB13, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [clockEvB13, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [storeEvB13, Ev.access.injEq] at hcase
    obtain ⟨-, rfl, -, -⟩ := hcase
    exact ⟨rfl, rfl, rfl⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [switchEvB13, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
theorem evsEraseB13_noFault : ∀ {i l v : Nat}, evsEraseB13[i]? = some (.fault l v) → False := by
  intro i l v hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase
theorem evsEraseB13_noCrash : ∀ {i : Nat}, evsEraseB13[i]? = some .crash → False := by
  intro i hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase
theorem evsEraseB13_noNoise : ∀ {i cell w : Nat}, evsEraseB13[i]? = some (.noise cell w) → False := by
  intro i cell w hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase
theorem evsEraseB13_noWriteBack : ∀ {i l : Nat}, evsEraseB13[i]? = some (.writeBack l) → False := by
  intro i l hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase

theorem evsEraseB13_no_drainDev : ∀ {i l : Nat}, evsEraseB13[i]? = some (.drainDev l) → False := by
  intro i l hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase

theorem evsEraseB13_no_devWrite : ∀ {i : Nat} {hh : Handle} {e : Event}, evsEraseB13[i]? = some (.devWrite hh e) → False := by
  intro i hh e hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase
theorem evsEraseB13_noPreempt : ∀ {i c c' : Nat} {hs : List Handle} shp,
    evsEraseB13[i]? = some (.preempt c c' hs shp) → False := by
  intro i c c' hs hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase
theorem evsEraseB13_noLockWait : ∀ {i c l : Nat}, evsEraseB13[i]? = some (.lockWait c l) → False := by
  intro i c l hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase
theorem evsEraseB13_noJoin : ∀ {i c c' : Nat}, evsEraseB13[i]? = some (.join c c') → False := by
  intro i c c' hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase
theorem evsEraseB13_noLockAcquire : ∀ {i c l r : Nat},
    evsEraseB13[i]? = some (.lockAcquire c l r) → False := by
  intro i c l r hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase
theorem evsEraseB13_noRecv : ∀ {i c : Nat} {m : Message}, evsEraseB13[i]? = some (.recv c m) → False := by
  intro i c m hi
  have hc := evsEraseB13_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ <;>
    simp only [allocEvB13, clockEvB13, storeEvB13, switchEvB13, tickEvN, touchEvN,
      reduceCtorEq] at hcase
theorem evsEraseB13_ctxOf : ∀ e ∈ evsEraseB13, e.ctx = 0 ∧ e.ofHw = false := by
  intro e he
  simp only [evsEraseB13, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

end Gabbro.Core.Goal.M1.RefAB3
