module

public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Axiomatic.Required
public import Core.Trusted.Properties2

/-
  The memory limit of machine B is not decoration: one live cell of one word in a domain whose limit is
  zero violates it.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A run that creates one cell of one word and then fences. -/
def xMem : Execution :=
  Execution.ofList [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0, .fence 0 .na] (fun _ => 0)

/-- Nothing ends a cell in the run. -/
theorem xMem_noEnds (f : Nat) : ¬ xMem.Ends f 0 0 := by
  intro hf
  rcases hf with ⟨c, h, d, shp, he, _⟩ | ⟨c, h, shp, he, _⟩ | ⟨c, h, shp, he, _⟩ <;>
  · have hm := List.mem_of_getElem? he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 <;> cases h1

/-- The cell is alive at the fence. -/
theorem xMem_live : xMem.LiveAt 1 0 0 :=
  ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po ⟨Nat.zero_lt_one, _, _, rfl, rfl, rfl, rfl, rfl⟩,
    noCrashBetween_ofList rfl, fun f hf => (xMem_noEnds f hf).elim⟩

/-- B's memory limit can be violated. -/
theorem memoryWithin_refutable : ∃ x limit, ¬ MemoryWithin x limit := by
  refine ⟨xMem, fun _ => some 0, fun h => ?_⟩
  have hw := h 1 0 0 rfl [0] (List.pairwise_singleton _ 0) (by
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    have hdom0 : xMem.DomainAt 0 0 0 :=
      Or.inr ⟨fun s d' shp hpo _ => absurd hpo.1 (Nat.not_lt_zero s), Or.inr ⟨fun s c0 d' hs _ => (by
        have hm := List.mem_of_getElem? hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h1 <;> cases h1), rfl⟩⟩
    exact ⟨0, 0, 1, 0, 0, .data, 0, 0, _, _, Or.inl rfl, hdom0, Or.inl xMem_live, noCrashBetween_ofList rfl⟩)
  have h1 : xMem.allocSize 0 = 1 := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1] at hw
  omega

/-- A run that writes data of label one into a cell of label zero. -/
def xStoreUp : Execution :=
  Execution.ofList [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0, .access ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 5, none,
      1, 0, 1, {}, none, none⟩ none 0]
    (fun _ => 0)

/-- B's label of stored data can be violated. -/
theorem storesWithinLabel_refutable : ∃ x, ¬ StoresWithinLabel x := by
  refine ⟨xStoreUp, fun h => ?_⟩
  have hl := h.1 1 ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 5, none, 1, 0, 1, {}, none, none⟩ none 0 rfl rfl 0
    (Or.inl ⟨0, 1, 0, .data, 0, CellState.live, Nat.succ_pos 0, Or.inl ⟨0, 0, _, _, rfl⟩, rfl, (by decide)⟩)
  exact absurd hl (by decide)

/-- A run that grants a cell of label one to context 1. -/
def xGrantUp : Execution :=
  Execution.ofList [.alloc 0 0 1 0 0 1 .data 0 0 (fun _ => none) 0, .grant 0 1 ⟨0, 0, true⟩ none 0] (fun _ => 0)

/-- B's outside clearance can be violated. -/
theorem outsideCleared_refutable (hw : Hw) : ∃ x outside clearance, ¬ OutsideCleared x hw outside clearance := by
  refine ⟨xGrantUp, fun c => decide (c = 1), fun _ => 0, fun h => ?_⟩
  have hl := ((h.1 1 0 1 ⟨0, 0, true⟩ (Or.inl ⟨none, 0, rfl⟩) rfl (Or.inl rfl)).2.1 1
    (Or.inl ⟨0, 1, 0, .data, 0, CellState.live, Nat.succ_pos 0, Or.inl ⟨0, 0, _, _, rfl⟩, rfl,
      (by intro hc; cases hc)⟩)).1 rfl
  unfold Flows at hl
  change (1 : Nat) &&& 0 = 1 at hl
  simp only [Nat.and_zero] at hl
  exact absurd hl (by omega)

/-- A run that switches context 1 into domain 0 and then grants it a cell of label one. -/
def xGrantDev : Execution :=
  Execution.ofList [.alloc 0 0 1 0 0 1 .data 0 0 (fun _ => none) 0, .switchDomain 1 0 0,
    .grant 0 1 ⟨0, 0, true⟩ none 0] (fun _ => 0)

/-- B's device clearance can be violated at the current domain: context 1 switched to domain 0
    before the grant, so a label-one cell does not clear to its level-0 domain (as on A). -/
theorem outsideCleared_device_refutable (hw : Hw) :
    ¬ OutsideCleared xGrantDev hw (fun _ => false) (fun _ => 1) (fun _ => true) id := by
  intro h
  have hl := ((h.1 2 0 1 ⟨0, 0, true⟩ (Or.inl ⟨none, 0, rfl⟩) rfl (Or.inr rfl)).2.1 1
    (Or.inl ⟨0, 1, 0, .data, 0, CellState.live, (by omega), Or.inl ⟨0, 0, _, _, rfl⟩, rfl,
      (by intro hc; cases hc)⟩)).2 rfl
  have hdom : xGrantDev.domainAtIdx 1 2 = 0 := rfl
  rw [hdom] at hl
  unfold Flows at hl
  simp only [Nat.and_zero, id_eq] at hl
  exact absurd hl (by omega)

/-- B's declared clauses can be violated: a run reaching a clause that does not hold. -/
theorem clausesKept_refutable : ∃ x, ¬ ClausesKept x := by
  refine ⟨Execution.ofList [.clause 0 false] (fun _ => 0), fun h => ?_⟩
  cases h 0 0 false rfl

/-- In an execution without domain switches and spawns every context is in its starting domain. -/
theorem domainAt_plain {evs : List Ev} {dom0 : Ctx → Nat}
    (hsw : ∀ (k c d : Nat) shp, evs[k]? ≠ some (Ev.switchDomain c d shp))
    (hsp : ∀ (k c0 c d : Nat), evs[k]? ≠ some (Ev.spawn c0 c d))
    (c i : Nat) : (Execution.ofList evs dom0).DomainAt c i (dom0 c) :=
  Or.inr ⟨fun s d' shp _ hs => absurd hs (hsw s c d' shp), Or.inr ⟨fun s c0 d' hs => absurd hs (hsp s c0 c d'), rfl⟩⟩

/-- A run that takes a lock and then spends five time units holding it. -/
def xHold : Execution :=
  Execution.ofList [.lockAcquire 0 7 0, .tick 0 5 false] (fun _ => 0)

/-- B's hold-time limit can be violated. -/
theorem holdWithin_refutable : ∃ x holdLimit, ¬ HoldWithin x holdLimit := by
  refine ⟨xHold, fun _ => some 0, fun h => ?_⟩
  have hw := (h 0 0 7 0 0 rfl rfl).1 [1] (List.pairwise_singleton _ 1) (by
    intro k hk
    rw [List.mem_singleton] at hk
    subst hk
    have hsw : ∀ k c d shp, ([Ev.lockAcquire 0 7 0, .tick 0 5 false] : List Ev)[k]? ≠
        some (Ev.switchDomain c d shp) := fun k c d shp hk => by
      have hm := List.mem_of_getElem? hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 <;> cases h1
    have hsp : ∀ k c0 c d, ([Ev.lockAcquire 0 7 0, .tick 0 5 false] : List Ev)[k]? ≠
        some (Ev.spawn c0 c d) := fun k c0 c d hk => by
      have hm := List.mem_of_getElem? hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 <;> cases h1
    exact ⟨⟨_, _, rfl, domainAt_plain hsw hsp 0 0, domainAt_plain hsw hsp 0 1⟩, Nat.zero_lt_one,
      noCrashBetween_ofList rfl, fun j hj1 hj2 => by omega⟩)
  have h1 : (xHold.event 1).elim 0 Ev.archDuration = 5 := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1] at hw
  omega

end Gabbro.Core.Axiomatic
