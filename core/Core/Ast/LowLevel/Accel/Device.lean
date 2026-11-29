module

public import Core.Ast.LowLevel.Mem.State
public import Core.Katalog.Rows.Gpu
public import Core.Katalog.Rows.Aussage

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Ast Katalog

/-- L19.1. The accelerator device value handed out by `device at a len n as <row> in io
    else not_owned`. It keeps the linear device-space window and the selected catalogue row;
    the row is the sole source of accelerator capabilities. There is no integer address in the
    value and no implicit row: both come from the held window and the catalogue. -/
structure AccelDevice where
  window : Strecke
  row : AcceleratorRow
  source : Nat
  deriving DecidableEq, Repr

/-- Every answer of the accelerator declaration is explicit: a device value or the else
    channel of `not_owned`. There is no third, halting outcome. -/
inductive AccelDeviceOutcome where
  | accel (device : AccelDevice)
  | notOwned (handler : Identifier)
  deriving DecidableEq

/-- The declaration scope resolves the written row name against the selected catalogue. -/
structure AccelScope where
  accelRow : Identifier → Option AcceleratorRow

def AccelScope.ofName (name : Identifier) (row : AcceleratorRow) : AccelScope :=
  ⟨fun candidate => if candidate.val == name.val then some row else none⟩

/-- Resolve a device value to its accelerator row. A missing or ill-formed row takes the
    else channel; a well-formed row yields the accelerator device value. -/
def elaborateAccelDevice (scope : AccelScope) (device : MemDevice) (handler : Identifier) :
    AccelDeviceOutcome :=
  match scope.accelRow device.layout with
  | none => .notOwned handler
  | some row => if row.gut then .accel ⟨device.window, row, device.source⟩ else .notOwned handler

/-- The meaning of the resolution: a held device value with a well-formed named row becomes
    one accelerator device value, and nothing else is produced. -/
def AccelDeviceMeaningAussage : Prop :=
  ∀ (scope : AccelScope) (device : MemDevice) (handler : Identifier),
    (∀ row, scope.accelRow device.layout = some row → row.gut) →
    elaborateAccelDevice scope device handler =
      match scope.accelRow device.layout with
      | some row => .accel ⟨device.window, row, device.source⟩
      | none => .notOwned handler

theorem accelDevice_meaning : AccelDeviceMeaningAussage := by
  intro scope device handler wellFormed
  cases lookup : scope.accelRow device.layout with
  | none => rfl
  | some row =>
      simp only [elaborateAccelDevice, lookup, if_pos (wellFormed row lookup)]

/-- A missing or malformed row keeps the else channel and invents no device value. -/
def AccelDeviceNotOwnedAussage : Prop :=
  ∀ (scope : AccelScope) (device : MemDevice) (handler : Identifier),
    ((∀ row, scope.accelRow device.layout ≠ some row) ∨
      (∃ row, scope.accelRow device.layout = some row ∧ ¬ row.gut)) →
    elaborateAccelDevice scope device handler = .notOwned handler

theorem accelDevice_notOwned : AccelDeviceNotOwnedAussage := by
  intro scope device handler reason
  rcases reason with missing | ⟨row, found, bad⟩
  · cases lookup : scope.accelRow device.layout with
    | none => rfl
    | some selected =>
        exact (missing selected lookup).elim
  · cases lookup : scope.accelRow device.layout with
    | none => rfl
    | some selected =>
        have same : selected = row := by
          apply Option.some.inj
          rw [lookup, found]
        subst selected
        simp only [elaborateAccelDevice, found, if_neg bad]

/-- A successful answer carries exactly the held window, the selected row and its source slot. -/
def AccelDeviceFrameAussage : Prop :=
  ∀ scope device handler row next,
    elaborateAccelDevice scope device handler = .accel next →
    scope.accelRow device.layout = some row ∧
    next.window = device.window ∧ next.row = row ∧ next.source = device.source

theorem accelDevice_frame : AccelDeviceFrameAussage := by
  intro scope device handler row next answer
  cases lookup : scope.accelRow device.layout with
  | none =>
      simp only [elaborateAccelDevice, lookup] at answer
      cases answer
  | some selected =>
      simp only [elaborateAccelDevice, lookup] at answer
      split at answer
      · rename_i wellFormed
        have nextEq : next = ⟨device.window, selected, device.source⟩ := Option.some.inj answer
        subst next
        exact ⟨rfl, rfl, rfl, rfl⟩
      · cases answer

private def gpuLayoutName : Identifier :=
  keywordName 'g' ['p', 'u'] (by decide) (by
    intro c member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide)

/-- Satisfiability of the success branch: the GPU row from the catalogue is well formed, so a
    named declaration with that row yields an accelerator device value. No compiler run is used. -/
def AccelDeviceSatisfiableAussage : Prop :=
  ∃ (scope : AccelScope) (device : MemDevice) (handler : Identifier) (device' : AccelDevice),
    scope.accelRow device.layout = some AcceleratorRow.m2Gpu ∧
    elaborateAccelDevice scope device handler = .accel device' ∧
    device'.window = device.window ∧ device'.row = AcceleratorRow.m2Gpu

theorem accelDevice_satisfiable : AccelDeviceSatisfiableAussage := by
  let device : MemDevice := ⟨⟨0, 4096⟩, gpuLayoutName, none, 1⟩
  let scope : AccelScope := AccelScope.ofName gpuLayoutName AcceleratorRow.m2Gpu
  refine ⟨scope, device, gpuLayoutName, ⟨device.window, AcceleratorRow.m2Gpu, device.source⟩, ?_, ?_, rfl, rfl⟩
  · simp only [AccelScope.ofName, gpuLayoutName]
    rw [if_pos rfl]
  · simp only [elaborateAccelDevice]
    have found : scope.accelRow device.layout = some AcceleratorRow.m2Gpu := by
      simp only [AccelScope.ofName, gpuLayoutName]
      rw [if_pos rfl]
    rw [found, if_pos m2Gpu_wellFormed]

/-- The else branch is jointly satisfiable too: an unnamed row never yields a device. -/
def AccelDeviceNotOwnedErfuellbarAussage : Prop :=
  ∃ (scope : AccelScope) (device : MemDevice) (handler : Identifier),
    (∀ row, scope.accelRow device.layout ≠ some row) ∧
    elaborateAccelDevice scope device handler = .notOwned handler

theorem accelDeviceNotOwned_erfuellbar : AccelDeviceNotOwnedErfuellbarAussage := by
  let device : MemDevice := ⟨⟨0, 4096⟩, gpuLayoutName, none, 1⟩
  let scope : AccelScope := ⟨fun _ => none⟩
  refine ⟨scope, device, gpuLayoutName, ?_, ?_⟩
  · intro row found
    cases found
  · rfl

def AccelDeviceAussage : Prop :=
  AccelDeviceMeaningAussage ∧ AccelDeviceNotOwnedAussage ∧ AccelDeviceFrameAussage ∧
    AccelDeviceSatisfiableAussage ∧ AccelDeviceNotOwnedErfuellbarAussage

theorem accelDevice_aussage : AccelDeviceAussage :=
  ⟨accelDevice_meaning, accelDevice_notOwned, accelDevice_frame,
    accelDevice_satisfiable, accelDeviceNotOwned_erfuellbar⟩

end Gabbro.Core.Ast.LowLevel
