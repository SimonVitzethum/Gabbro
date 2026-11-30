module

public import Core.Ast.LowLevel.Exec.DeviceCoherence.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence

/-- The ordered device/cache maintenance operations the machine issues for a region that the
    hardware does not keep coherent. They are machine operations, not source instructions. -/
inductive CoherenceOp where
  | clean
  | invalidate
  | fence
  deriving DecidableEq

/-- The coherence fragment of machine G: the CPU and device byte views of memory, whether the
    hardware keeps them coherent, and the maintenance operations already issued. -/
structure CoherenceMachine where
  cpuView : Nat → Nat
  deviceView : Nat → Nat
  coherent : Bool
  operations : List CoherenceOp := []

/-- The generated maintenance of the declared device: coherent hardware needs no operation and
    already presents one view; otherwise the machine cleans, invalidates and fences, after which
    the device sees the CPU's bytes. -/
def CoherenceMachine.maintain (m : CoherenceMachine) (addr : Nat) : CoherenceMachine :=
  match m.coherent with
  | true => m
  | false =>
      { m with
        deviceView := m.cpuView
        operations := [.clean, .invalidate, .fence] ++ m.operations }

/-- The machine view of a coherence declaration. A device recorded as maintained has hardware
    coherence; the declared mode decides this through the generated maintenance bookkeeping. -/
def CoherenceMachine.of (s : CoherenceState) (device : Nat)
    (cpuView deviceView : Nat → Nat) : CoherenceMachine :=
  { cpuView := cpuView
    deviceView := deviceView
    coherent := s.maintained.contains device
    operations := [] }

/-- Connection of the old rfl declaration statement: declaring a coherent device records it as
    hardware-maintained, so the machine view is coherent. -/
theorem coherenceMachine_declared_coherent (s : CoherenceState) (device : Nat)
    (retention : SuspendRetention) (cpuView deviceView : Nat → Nat) :
    (CoherenceMachine.of
      ({ s with
        pc := s.pc + 1,
        declarations := (device, .coherent, retention) :: s.declarations,
        maintained := device :: s.maintained } : CoherenceState)
      device cpuView deviceView).coherent = true := by
  simp only [CoherenceMachine.of, List.contains_cons, beq_self_eq_true, Bool.true_or]

/-- After maintenance the CPU and device views of the byte agree. Coherent hardware already has
    one view; non-coherent hardware is made to agree by the issued operations. -/
def CoherenceAfterMaintenanceAussage : Prop :=
  ∀ (m : CoherenceMachine) (addr : Nat),
    (m.coherent = true → m.cpuView addr = m.deviceView addr) →
    (m.maintain addr).deviceView addr = (m.maintain addr).cpuView addr

theorem coherenceAfterMaintenance : CoherenceAfterMaintenanceAussage := by
  intro m addr hcoh
  cases h : m.coherent with
  | true =>
      simp only [CoherenceMachine.maintain, h]
      exact (hcoh h).symm
  | false =>
      simp only [CoherenceMachine.maintain, h]

/-- Coherent hardware needs no maintenance: the machine issues no operation and keeps its view. -/
def CoherentNoOperationAussage : Prop :=
  ∀ (m : CoherenceMachine) (addr : Nat),
    m.coherent = true → (m.maintain addr).operations = m.operations

theorem coherentNoOperation : CoherentNoOperationAussage := by
  intro m addr h
  cases hc : m.coherent with
  | true =>
      simp only [CoherenceMachine.maintain, hc]
  | false =>
      rw [hc] at h
      cases h

/-- Non-coherent hardware issues the ordered clean/invalidate/fence operations and copies the CPU
    view to the device view. -/
def NonCoherentMaintenanceOpsAussage : Prop :=
  ∀ (m : CoherenceMachine) (addr : Nat),
    m.coherent = false →
      (m.maintain addr).operations = [.clean, .invalidate, .fence] ++ m.operations ∧
      (m.maintain addr).deviceView = m.cpuView

theorem nonCoherentMaintenanceOps : NonCoherentMaintenanceOpsAussage := by
  intro m addr h
  cases hc : m.coherent with
  | true =>
      rw [hc] at h
      cases h
  | false =>
      simp only [CoherenceMachine.maintain, hc]
      exact ⟨trivial, trivial⟩

/-- Maintenance leaves the CPU view and the coherence mode untouched. -/
def CoherenceMaintenanceFrameAussage : Prop :=
  ∀ (m : CoherenceMachine) (addr : Nat),
    (m.maintain addr).cpuView = m.cpuView ∧
    (m.maintain addr).coherent = m.coherent

theorem coherenceMaintenanceFrame : CoherenceMaintenanceFrameAussage := by
  intro m addr
  cases h : m.coherent with
  | true =>
      simp only [CoherenceMachine.maintain, h]
      exact ⟨trivial, trivial⟩
  | false =>
      simp only [CoherenceMachine.maintain, h]
      exact ⟨trivial, trivial⟩

/-- A non-degenerate instance of the maintenance premises: coherent hardware whose two views
    already agree at the byte. -/
theorem coherenceMachine_erfuellbar :
    ∃ (m : CoherenceMachine) (addr : Nat),
      (m.coherent = true → m.cpuView addr = m.deviceView addr) ∧
      m.coherent = true := by
  refine ⟨{ cpuView := fun _ => 0, deviceView := fun _ => 0, coherent := true }, 0, ?_, rfl⟩
  intro h
  rfl

/-- The machine-level coherence effect: views agree after maintenance, coherent hardware issues
    no operation, non-coherent hardware issues the ordered operations, and the CPU view is framed. -/
def CoherenceEffectAussage : Prop :=
  CoherenceAfterMaintenanceAussage ∧ CoherentNoOperationAussage ∧
    NonCoherentMaintenanceOpsAussage ∧ CoherenceMaintenanceFrameAussage

theorem coherenceEffect : CoherenceEffectAussage :=
  ⟨coherenceAfterMaintenance, coherentNoOperation, nonCoherentMaintenanceOps,
    coherenceMaintenanceFrame⟩

end Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence
