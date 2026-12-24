module

public import Core.Trusted.Proofs.Axiomatic.Extra.Cell
public import Core.Trusted.Proofs.Axiomatic.Extra.CrashChecks
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.New.PreemptSilent

/-
  Three legs of B beyond the nineteen guarantees, each broken by a run of one cell that keeps every other leg:
  memory over a limit of zero, a store of data above the label of its cell, and an access to a cell whose layout
  declares no slot.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A cell under a memory limit of zero. -/
def PMem : BParams := { BParams.neutral (some 0) (fun _ => some 0) (fun _ => true) with limit := fun _ => some 0 }

theorem extraMem : ∀ j, j < 20 → j + 19 ≠ 19 → (bExtraList (xCell 0 0 (fun _ => some (0, 1))) PMem).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt xCell_wf rfl | exact (hne rfl).elim

theorem indepMem : (∀ j, j < bLegCount → j ≠ 19 → (bFullList (xCell 0 0 (fun _ => some (0, 1))) PMem).getD j True) ∧
    ¬ (bFullList (xCell 0 0 (fun _ => some (0, 1))) PMem).getD 19 True := by
  refine ⟨bFull_of (fun j hj _ => xCell_guarantees j hj) extraMem, fun h => ?_⟩
  have h' : MemoryWithin (xCell 0 0 (fun _ => some (0, 1))) (fun _ => some 0) := h
  have hd : (xCell 0 0 (fun _ => some (0, 1))).DomainAt 0 0 0 :=
    Or.inr ⟨fun s _ _ hpo _ => absurd hpo.1 (Nat.not_lt_zero s), Or.inr ⟨fun s c0 d' hs _ => (by
      rcases xCell_cases s _ hs with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq), rfl⟩⟩
  have hl : (xCell 0 0 (fun _ => some (0, 1))).LiveAt 1 0 0 :=
    ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xCell_po01, noCrashBetween_ofList rfl, fun f hf => (xCell_noEndsLoses.1 f 0 0 hf).elim⟩
  have hnc : ¬ (xCell 0 0 (fun _ => some (0, 1))).CrashBetween 0 1 := by
    rintro ⟨k, hk, _⟩
    rcases hk with hk | hk <;> rcases xCell_cases k _ hk with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  have := h' 1 0 0 rfl [0] (List.pairwise_singleton _ 0) (fun a ha => by
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨0, 0, 1, 0, 0, .data, 0, 0, _, _, Or.inl rfl, hd, Or.inl hl, hnc⟩)
  have h1 : ([0].map (xCell 0 0 (fun _ => some (0, 1))).allocSize).sum = 1 := rfl
  omega

/-- Data of label one stored into a cell of label zero. -/
def PLabel : BParams := BParams.neutral (some 0) (fun _ => some 0) (fun _ => true)

theorem extraLabel : ∀ j, j < 20 → j + 19 ≠ 20 → (bExtraList (xCell 0 1 (fun _ => some (0, 1))) PLabel).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt xCell_wf rfl | exact (hne rfl).elim

theorem indepLabel : (∀ j, j < bLegCount → j ≠ 20 → (bFullList (xCell 0 1 (fun _ => some (0, 1))) PLabel).getD j True) ∧
    ¬ (bFullList (xCell 0 1 (fun _ => some (0, 1))) PLabel).getD 20 True := by
  refine ⟨bFull_of (fun j hj _ => xCell_guarantees j hj) extraLabel, fun h => ?_⟩
  have h' : StoresWithinLabel (xCell 0 1 (fun _ => some (0, 1))) := h
  have := h'.1 1 hC (eW 1) none 0 rfl rfl 0
    (Or.inl ⟨0, 1, 0, .data, 0, CellState.live, Nat.succ_pos 0, Or.inl ⟨0, 0, _, _, rfl⟩, rfl, (by decide)⟩)
  exact absurd this (by decide)

/-- An access to a cell whose layout declares no slot. -/
def PTyped : BParams := BParams.neutral (some 0) (fun _ => some 0) (fun _ => true)

theorem extraTyped : ∀ j, j < 20 → j + 19 ≠ 26 → (bExtraList (xCell 0 0 (fun _ => none)) PTyped).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt xCell_wf rfl | exact (hne rfl).elim

theorem typed_erfuellbar : ∃ x : Execution, Typed x :=
  ⟨Execution.ofList [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .access ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0, {}, none, none⟩ none 0] (fun _ => 0), typed_of rfl⟩

theorem indepTyped : (∀ j, j < bLegCount → j ≠ 26 → (bFullList (xCell 0 0 (fun _ => none)) PTyped).getD j True) ∧
    ¬ (bFullList (xCell 0 0 (fun _ => none)) PTyped).getD 26 True := by
  refine ⟨bFull_of (fun j hj _ => xCell_guarantees j hj) extraTyped, fun h => ?_⟩
  have h' : Typed (xCell 0 0 (fun _ => none)) := h
  obtain ⟨n, c, size, owner, label, kind, purpose, dur, ly, shp, hn, _, _, hly, _⟩ := h'.1 1 hC (eW 0) none 0 rfl
  rcases hn with hn | ⟨cv, hn⟩
  · rcases xCell_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩
    · cases heq
      cases hly
    · cases heq
  · rcases xCell_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Satisfiable: a two-word cell under the total layout, written at offset one, is typed on B. -/
theorem totalLayoutTyped_erfuellbar :
    ∃ x : Execution, Typed x ∧
      x.event 0 = some (.alloc 0 0 2 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∧
      x.event 1 = some (.access hC ⟨0, .write, 1, .na, 7, none, 1, 0, 0, {}, none, none⟩ none 0) := by
  exact ⟨Execution.ofList
    [.alloc 0 0 2 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .access hC ⟨0, .write, 1, .na, 7, none, 1, 0, 0, {}, none,
        none⟩
        none 0]
    (fun _ => 0), typed_of rfl, rfl, rfl⟩

end Gabbro.Core.Axiomatic
