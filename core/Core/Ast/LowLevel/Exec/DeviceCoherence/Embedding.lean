module

public import Core.Ast.LowLevel.Exec.DeviceCoherence.Effect
public import Core.Maschine.Schritte.Niedrig

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence

open Gabbro.Core.Maschine
open Gabbro.Core.Maschine.Niedrig

/-- The machine's numeric maintenance codes, in issued order: clean, invalidate, fence. -/
def coherenceOpOfNat : Nat → CoherenceOp
  | 0 => .clean
  | 1 => .invalidate
  | _ => .fence

/-- The coherence fragment read from one context of the real machine. -/
def absCoherence {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund)
    (c : Kontext) : CoherenceMachine :=
  let f := s.lokal c
  { cpuView := f.cpuView
    deviceView := f.deviceView
    coherent := f.coherent
    operations := f.operations.map coherenceOpOfNat }

/-- The real maintenance step agrees with the focused maintenance operation. There is no refusal
    channel here: the generated maintenance applies on every machine state. -/
def CoherenceAbsMaintainSimAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (addr : Nat), absCoherence (maintain s c addr) c = (absCoherence s c).maintain addr

theorem coherenceAbsMaintainSim : CoherenceAbsMaintainSimAussage := by
  intro L Ort Wert Raum Grund s c addr
  cases h : (s.lokal c).coherent with
  | true =>
      simp only [Niedrig.maintain, h, absCoherence, CoherenceMachine.maintain]
  | false =>
      simp only [Niedrig.maintain, h, withFrame, absCoherence, Function.update_self,
        CoherenceMachine.maintain, List.map_append, List.map_cons, List.map_nil, coherenceOpOfNat]

/-- After real maintenance the CPU and device views of the byte agree. -/
def CoherenceGAfterMaintenanceAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (addr : Nat),
    ((absCoherence s c).coherent = true →
      (absCoherence s c).cpuView addr = (absCoherence s c).deviceView addr) →
    (absCoherence (maintain s c addr) c).deviceView addr =
      (absCoherence (maintain s c addr) c).cpuView addr

theorem coherenceGAfterMaintenance : CoherenceGAfterMaintenanceAussage := by
  intro L Ort Wert Raum Grund s c addr h
  rw [coherenceAbsMaintainSim s c addr]
  exact coherenceAfterMaintenance (absCoherence s c) addr h

/-- Coherent hardware on the real machine issues no maintenance operation. -/
def CoherentGNoOperationAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (addr : Nat), (absCoherence s c).coherent = true →
    (absCoherence (maintain s c addr) c).operations = (absCoherence s c).operations

theorem coherentGNoOperation : CoherentGNoOperationAussage := by
  intro L Ort Wert Raum Grund s c addr h
  rw [coherenceAbsMaintainSim s c addr]
  exact coherentNoOperation (absCoherence s c) addr h

/-- Non-coherent hardware on the real machine issues the ordered operations and copies the view. -/
def NonCoherentGMaintenanceOpsAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (addr : Nat), (absCoherence s c).coherent = false →
      (absCoherence (maintain s c addr) c).operations =
        [.clean, .invalidate, .fence] ++ (absCoherence s c).operations ∧
      (absCoherence (maintain s c addr) c).deviceView = (absCoherence s c).cpuView

theorem nonCoherentGMaintenanceOps : NonCoherentGMaintenanceOpsAussage := by
  intro L Ort Wert Raum Grund s c addr h
  rw [coherenceAbsMaintainSim s c addr]
  exact nonCoherentMaintenanceOps (absCoherence s c) addr h

/-- Real maintenance leaves the CPU view and the coherence mode untouched. -/
def CoherenceGMaintenanceFrameAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (addr : Nat),
    (absCoherence (maintain s c addr) c).cpuView = (absCoherence s c).cpuView ∧
    (absCoherence (maintain s c addr) c).coherent = (absCoherence s c).coherent

theorem coherenceGMaintenanceFrame : CoherenceGMaintenanceFrameAussage := by
  intro L Ort Wert Raum Grund s c addr
  rw [coherenceAbsMaintainSim s c addr]
  exact coherenceMaintenanceFrame (absCoherence s c) addr

/-- The coherent premise bundle is satisfiable on a real machine state. -/
theorem coherenceEmbedding_erfuellbarCoherent :
    ∃ (s : Zustand PUnit Nat UInt8 PUnit Frame PUnit) (c : Kontext) (addr : Nat),
      (absCoherence s c).coherent = true ∧
      (absCoherence s c).cpuView addr = (absCoherence s c).deviceView addr := by
  let f : Frame := { cpuView := fun _ => 0, deviceView := fun _ => 0, coherent := true }
  refine ⟨Niedrig.startFrame f, .faden 0, 0, ?_, ?_⟩
  · rfl
  · rfl

/-- The non-coherent premise bundle is satisfiable on a real machine state. -/
theorem coherenceEmbedding_erfuellbarNonCoherent :
    ∃ (s : Zustand PUnit Nat UInt8 PUnit Frame PUnit) (c : Kontext) (addr : Nat),
      (absCoherence s c).coherent = false := by
  let f : Frame := { cpuView := fun _ => 0, deviceView := fun _ => 1, coherent := false }
  refine ⟨Niedrig.startFrame f, .faden 0, 0, ?_⟩
  rfl

/-- The machine-level coherence effect of the real machine: the simulation and all four independent
    specifications of the focused machine. -/
def CoherenceEmbeddingEffectAussage : Prop :=
  CoherenceAbsMaintainSimAussage ∧ CoherenceGAfterMaintenanceAussage ∧
  CoherentGNoOperationAussage ∧ NonCoherentGMaintenanceOpsAussage ∧
  CoherenceGMaintenanceFrameAussage

theorem coherenceEmbeddingEffect : CoherenceEmbeddingEffectAussage :=
  ⟨coherenceAbsMaintainSim, coherenceGAfterMaintenance, coherentGNoOperation,
    nonCoherentGMaintenanceOps, coherenceGMaintenanceFrame⟩

end Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence
