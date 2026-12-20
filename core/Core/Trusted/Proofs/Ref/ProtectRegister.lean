module

public import Core.Trusted.Properties
public import Core.Trusted.Axiomatic.Memory

@[expose] public section

namespace Gabbro.Core.Ref

/-!
  After `protect`, the protected handle is read-only in the register as in the held list
  (`Ctl.protectNext` in A, `TCtl.protectNext` in B): a read through it is memory-safe, a
  write through it is not. The pair is stated on A (`memorySafeAt` of an access) and on B
  (the access component of `SpatialAccess`); both directions are realized on one state.
-/

/-- The live cell of the protect pair, at base `0` with generation `0`. -/
def protectCell : Cell where
  size := 1
  owner := 0
  gen := 0
  label := 0
  kind := Kind.data
  purpose := 0
  state := CellState.live
  layout := fun _ => some (0, 1)
  exec := false

/-- The read-only handle of the protect pair, held by context `1`. -/
def protectCap : Cap where
  loc := 0
  gen := 0
  write := false

/-- The state after the protect: the cell is live, the read-only copy is held. -/
def protectState : State :=
  { (State.empty fun _ => 0) with
    cells := upd (fun _ => none) 0 (some protectCell)
    held := upd (fun _ => []) 1 [protectCap] }

/-- A read event at the cell word. -/
def protectReadEv : Event where
  ctx := 1
  kind := AccessKind.read
  loc := 0
  order := Order.sc
  value := 0
  rf := none
  width := 1
  ty := 0

/-- A write event at the cell word. -/
def protectWriteEv : Event where
  ctx := 1
  kind := AccessKind.write
  loc := 0
  order := Order.sc
  value := 0
  rf := none
  width := 1
  ty := 0

theorem protectState_usable : Usable protectState 1 protectCap :=
  ⟨List.mem_cons_self, protectCell, rfl, rfl, rfl⟩

/-- After the protect, a read through the read-only register handle is memory-safe in A. -/
theorem protectState_read_memorySafeAt :
    memorySafeAt protectState (.access 1 protectCap protectReadEv none 0) := by
  refine ⟨protectState_usable, Nat.one_le_pow 64 2 (by omega), protectCell, rfl, Nat.le_refl _,
    Nat.zero_lt_one, ?_, rfl, ?_, Nat.le_refl _⟩
  · intro h
    cases h
  · intro h
    cases h

/-- After the protect, a write through the read-only register handle is not memory-safe in A. -/
theorem protectState_write_not_memorySafeAt :
    ¬ memorySafeAt protectState (.access 1 protectCap protectWriteEv none 0) := by
  rintro ⟨-, -, -, -, -, -, hw, -, -, -⟩
  have h1 := hw rfl
  cases h1

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- After the protect, a read through the read-only handle satisfies the access
    component of B's spatial safety. -/
theorem spatialAccess_read_component {x : Execution} {i : Nat} {h : Handle} {e : Event}
    {a : Option Nat} {d : Nat} (hw : e.kind.writes = false) (hloc : e.loc < 2 ^ 64)
    (hcr : ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
      h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
      (e.kind.writes = true → kind ≠ .code)) :
    (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
      ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
        h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
        (e.kind.writes = true → kind ≠ .code) :=
  ⟨(fun h1 => by rw [hw] at h1; cases h1), hloc, hcr⟩

/-- After the protect, a write through the read-only handle does not satisfy the access
    component of B's spatial safety. -/
theorem not_spatialAccess_write_component {x : Execution} {i : Nat} {h : Handle} {e : Event}
    (hwr : h.write = false) (hw : e.kind.writes = true) :
    ¬ ((e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
      ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
        h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
        (e.kind.writes = true → kind ≠ .code)) := by
  rintro ⟨hc, -, -⟩
  have h1 := hc hw
  rw [hwr] at h1
  cases h1

end Gabbro.Core.Axiomatic
