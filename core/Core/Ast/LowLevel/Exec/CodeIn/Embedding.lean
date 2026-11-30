module

public import Core.Ast.LowLevel.Exec.CodeIn.Effect
public import Core.Maschine.Schritte.Niedrig

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CodeIn

open Gabbro.Core.Maschine
open Gabbro.Core.Maschine.Niedrig

/-- The executability fragment read from one context of the real machine: published authorities are
    the executable items and the alias table supplies the writable items. -/
def absCode {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund)
    (c : Kontext) : CodeExecMachine :=
  let f := s.lokal c
  { held := f.codeItems
    states := f.states
    writable := f.writable
    authorities := f.authorities.map (fun p => ⟨⟨p.1, 0⟩, true, p.2⟩) }

/-- The real placement step agrees with the focused placement operation on the abstracted machine. -/
def CodeAbsPlaceSimAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (code state : Nat), placeAdmissible (s.lokal c) code state = true →
    absCode (place s c code state) c = (absCode s c).place code state

theorem codeAbsPlaceSim : CodeAbsPlaceSimAussage := by
  intro L Ort Wert Raum Grund s c code state h
  simp only [place, h, Bool.true_eq_false, if_false, withFrame, absCode, Function.update_self,
    CodeExecMachine.place, List.map_cons]

/-- An inadmissible placement leaves the abstracted machine unchanged. -/
def CodeAbsPlaceElseAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (code state : Nat), placeAdmissible (s.lokal c) code state = false →
    absCode (place s c code state) c = absCode s c

theorem codeAbsPlaceElse : CodeAbsPlaceElseAussage := by
  intro L Ort Wert Raum Grund s c code state h
  simp only [place, h, if_true]

/-- Before an admitted placement no published authority covers the item. -/
def CodeGBeforeNotExecutableAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (code state : Nat), placeAdmissible (s.lokal c) code state = true →
    ¬ CodeExecMachine.executable (absCode s c) code

theorem codeGBeforeNotExecutable : CodeGBeforeNotExecutableAussage := by
  intro L Ort Wert Raum Grund s c code state h hex
  have hno : !((s.lokal c).authorities.any (fun p => p.1 == code)) = true :=
    (Bool.and_eq_true_iff.mp h).2
  rcases hex with ⟨a, ha, hbase, _⟩
  rcases List.mem_map.mp ha with ⟨p, hp, hfg⟩
  rw [← hfg] at hbase
  have hpbase : p.1 = code := hbase
  have hany : (s.lokal c).authorities.any (fun q => q.1 == code) = true :=
    List.any_eq_true.mpr ⟨p, hp, by simp only [hpbase, beq_self_eq_true]⟩
  rw [hany] at hno
  cases hno

/-- After an admitted placement the item is executable on the real machine. -/
def CodeGAfterExecutableAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (code state : Nat), placeAdmissible (s.lokal c) code state = true →
    CodeExecMachine.executable (absCode (place s c code state) c) code

theorem codeGAfterExecutable : CodeGAfterExecutableAussage := by
  intro L Ort Wert Raum Grund s c code state h
  rw [codeAbsPlaceSim s c code state h]
  exact codeAfterExecutable (absCode s c) code state

/-- A placement leaves every other item's executable and writable status alone. -/
def CodeGPlaceFrameAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (code state other : Nat), placeAdmissible (s.lokal c) code state = true →
    other ≠ code →
      (CodeExecMachine.executable (absCode (place s c code state) c) other ↔
          CodeExecMachine.executable (absCode s c) other) ∧
      (CodeExecMachine.writableCode (absCode (place s c code state) c) other ↔
          CodeExecMachine.writableCode (absCode s c) other)

theorem codeGPlaceFrame : CodeGPlaceFrameAussage := by
  intro L Ort Wert Raum Grund s c code state other h hne
  rw [codeAbsPlaceSim s c code state h]
  exact codePlaceFrame (absCode s c) code state other hne

/-- Placement preserves W^X on the real machine. -/
def CodeGWXPreservedAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (code state : Nat), placeAdmissible (s.lokal c) code state = true →
    CodeExecMachine.wx (absCode s c) → ¬ CodeExecMachine.writableCode (absCode s c) code →
      CodeExecMachine.wx (absCode (place s c code state) c)

theorem codeGWXPreserved : CodeGWXPreservedAussage := by
  intro L Ort Wert Raum Grund s c code state h hwx hnowrite
  rw [codeAbsPlaceSim s c code state h]
  exact codeWXPreserved (absCode s c) code state hwx hnowrite

/-- The placement premises are jointly satisfiable on a real machine state. -/
theorem codeEmbedding_erfuellbar :
    ∃ (s : Zustand PUnit Nat UInt8 PUnit Frame PUnit) (c : Kontext) (code state : Nat),
      placeAdmissible (s.lokal c) code state = true ∧
      CodeExecMachine.wx (absCode s c) ∧
      ¬ CodeExecMachine.writableCode (absCode s c) code := by
  let f : Frame := { codeItems := [0], states := [0], authorities := [], writable := [1] }
  refine ⟨Niedrig.startFrame f, .faden 0, 0, 0, ?_, ?_, ?_⟩
  · simp only [Niedrig.startFrame, Zustand.start, placeAdmissible, f, List.contains_cons,
      beq_self_eq_true, List.any_nil, Bool.true_or, Bool.and_true]
    rfl
  · intro k hwk hek
    rcases hek with ⟨a, ha, hbase, _⟩
    simp only [absCode, Niedrig.startFrame, Zustand.start, f, List.map_nil, List.not_mem_nil] at ha
  · intro hw
    have hmem : (0 : Nat) ∈ [1] := by
      simpa only [absCode, Niedrig.startFrame, Zustand.start, f, CodeExecMachine.writableCode] using hw
    simp only [List.mem_singleton] at hmem
    exact Nat.zero_ne_one hmem

/-- The machine-level placement effect of the real machine: the simulation in both channels and all
    four independent specifications of the focused machine, now stated over machine G. -/
def CodeEmbeddingEffectAussage : Prop :=
  CodeAbsPlaceSimAussage ∧ CodeAbsPlaceElseAussage ∧
  CodeGBeforeNotExecutableAussage ∧ CodeGAfterExecutableAussage ∧
  CodeGPlaceFrameAussage ∧ CodeGWXPreservedAussage

theorem codeEmbeddingEffect : CodeEmbeddingEffectAussage :=
  ⟨codeAbsPlaceSim, codeAbsPlaceElse, codeGBeforeNotExecutable, codeGAfterExecutable,
    codeGPlaceFrame, codeGWXPreserved⟩

end Gabbro.Core.Ast.LowLevel.CodeIn
