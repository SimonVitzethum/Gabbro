/-
  File:      core/Core/Maschine/Schritte/LaeufeCoreNonEmpty.lean
  Subject:   M10, PERFECT-MODEL §2.4 — non-degeneracy at the level of runs. The environment
             of `hardwareCore_strict` breaks its answer row and still admits a maximal
             implementation run under `HardwareCore`.
-/
module

public import Core.Maschine.Schritte.LaeufeCore
public import Core.Katalog.Rows.HardwareCore.Proofs
public import Core.Annahme.Annahme

@[expose] public section

namespace Gabbro.Core.Katalog

/-- The empty grant is admissible under the hardware-only premise: only the positive core
    count of `HardwareCore` is used. -/
theorem zulStart_leer_erfuellbar_core {k h bild} (hw : HardwareCore k h)
    (image : bild.gueltig k.plattform.ziel) :
    ∃ s, ZulStart k h bild s ∧ s.regions = [] := by
  let assignment := fun i => if i < bild.entries.length then some 0 else none
  refine ⟨⟨0, assignment, [], fun _ => none, h.politik.sicht 0 []⟩,
    ⟨image, hw.kerne, ?_, ?_, .nil, ?_, ?_, rfl⟩, rfl⟩
  · intro i valid
    exact ⟨0, ite_eq_left valid⟩
  · intro i c assigned
    change (if i < bild.entries.length then some 0 else none) = some c at assigned
    split at assigned
    · rename_i valid
      cases assigned
      exact ⟨valid, hw.kerne⟩
    · cases assigned
  · intro r hr
    cases hr
  · intro a byte absent
    cases absent

end Gabbro.Core.Katalog

namespace Gabbro.Core.Maschine

open Gabbro.Core.Katalog

/-- The strictly non-conformant environment of `hardwareCore_strict` is not merely a
    satisfying assignment: it carries a maximal implementation run. The answer row is
    broken while the machine steps and the run's public projection stay well-defined. -/
theorem hardwareCore_strict_lauf :
    ∃ h : Umgebung, ∃ ρ : Lauf Annahme.trivialeEinheit,
      HardwareCore Annahme.trivialeEinheit.katalog h ∧
      ¬ Hardware Annahme.trivialeEinheit.katalog h ∧
      LaeufeCore Annahme.trivialeEinheit h ρ := by
  obtain ⟨h, core, fail⟩ := Katalog.hardwareCore_strict_x86
  have image : Annahme.trivialeEinheit.bild.gueltig
      Annahme.trivialeEinheit.katalog.plattform.ziel := by
    exact ⟨List.Mem.head _, (fun _ _ h => nomatch h), fun _ h => (List.not_mem_nil h).elim⟩
  obtain ⟨s, zul, leer⟩ := Katalog.zulStart_leer_erfuellbar_core core image
  obtain ⟨ρ, run, _⟩ := lauf_ab_start_core Annahme.trivialeEinheit core zul
    (startRegionVoll_leer _ leer)
  exact ⟨h, ρ, core, fail, run⟩

end Gabbro.Core.Maschine
