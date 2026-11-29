module

public import Stage0.Senke.Images.Correctness
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options}

/-- The mapped bytes establish the main stub directly in the view
    seen by the loader and by the first IR decode. -/
theorem Emitted.main_root_phase [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {memory : Mem} {history : List Ev}
    (unit : ImageModelUnit output E) (loaded : BytesAt memory Runner.Prog.IMG output.bytes) :
    ImageRootPhase output E history memory 0
      (.next ⟨BitVec.ofNat 64 codeBase, BitVec.ofNat 64 output.image.fp0⟩) (imageSourceStart E) := by
  obtain ⟨_, _, _, _, packed, _, _, _, stackMemory⟩ :=
    bild_initialized_loaded_u output.initialValid output.emission output.funktionen_voll loaded
  obtain ⟨_, _, _, _, _, _, entryWords, _⟩ :=
    bild_lage output.emission output.funktionen_voll
      (fun base bound => layU_in output.compiled.unit output.tor base bound)
      (fun base => layU_dis output.compiled.unit output.tor base)
      (fun base => by simp only [layU]; omega)
      (fun base => layU_sync output.compiled.unit output.tor base)
  obtain ⟨_, entryFrame, entryLoaded⟩ :=
    startStackBytes_frame packed output.image.fp0 stackMemory 0 (Nat.zero_lt_succ _)
  simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero, entryWords] at entryFrame entryLoaded
  have frame := bild_initialized_frames_u output.initialValid output.emission
    output.funktionen_voll loaded 0 (Nat.zero_le _)
  refine Or.inr ⟨⟨output.compiled.main, output.args⟩, by rw [unit.starts]; rfl,
    Or.inl rfl, output.loaded_code loaded, frame, ?_, ?_, ?_⟩
  · unfold startFrameBytes at entryFrame
    split at entryFrame
    · assumption
    · cases entryFrame
  · simpa only [Nat.mul_zero, Nat.add_zero] using startFrameBytes_read entryFrame entryLoaded
  · refine ⟨⟨BitVec.ofNat 64 codeBase, BitVec.ofNat 64 output.image.fp0⟩, ?_, Or.inl rfl⟩
    refine ⟨rfl, 0, Nat.zero_le _, ?_, rfl⟩
    simp only [ite_true, Nat.zero_add, startLen]
    omega

end Gabbro.Stage0
