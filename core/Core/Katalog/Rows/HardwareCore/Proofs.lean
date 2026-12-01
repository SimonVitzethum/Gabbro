/-
  File:      core/Core/Katalog/Rows/HardwareCore/Proofs.lean
  Subject:   M10, PERFECT-MODEL §2.4 — the full hardware assumption implies the hardware core,
             the core is strictly weaker (an environment party breaks its row), and the core is
             satisfiable for the example catalogue. No witnesses run the compiler.
-/
module
public import Core.Katalog.Erfuellbar
public import Core.Katalog.Rows.HardwareCore.Form

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Forget the environment rows of a full hardware assumption. -/
theorem hardware_to_core {k : Katalog} {h : Umgebung} (hw : Hardware k h) : HardwareCore k h :=
  { katalog := hw.katalog
    ziel := hw.ziel
    abi := hw.abi
    kerne := hw.kerne
    float := hw.float
    lader := hw.lader
    mmu := hw.mmu
    pages := hw.pages
    interrupts := hw.interrupts
    persistence := hw.persistence }

/-- For every platform the hardware core is satisfiable by the reference environment, reusing
    the catalogue witness of `Core/Katalog/Erfuellbar.lean`. -/
theorem plattform_hardwareCore_nonempty (p : Plattform) : ∃ h, HardwareCore p.katalog h := by
  obtain ⟨_, h, _, hw, _⟩ := plattform_erfuellbar p
  exact ⟨h, hardware_to_core hw⟩

/-- The hardware core of the example catalogue is satisfiable. -/
theorem hardwareCore_nonempty : ∃ h, HardwareCore Plattform.x86_64.katalog h :=
  plattform_hardwareCore_nonempty .x86_64

/-- Non-degeneracy (§2.4): the reference environment satisfies every hardware row, but its
    outside policy refuses every answer. A hosted read whose row answer is an `antwort` is
    answered with `warten`, so the environment row of `Hardware` fails while `HardwareCore`
    holds. This is a concrete, small run-free counterexample. -/
theorem hardwareCore_strict_x86 :
    ∃ h, HardwareCore Plattform.x86_64.katalog h ∧ ¬ Hardware Plattform.x86_64.katalog h := by
  let k : Katalog := Plattform.x86_64.katalog
  obtain ⟨s, q, a, hqend, hqop, hatomar, hres⟩ := hosted_lesen_erfuellbar Plattform.x86_64 []
  let sicht : Nat → AussenVerlauf → AussenSicht := fun _ _ => s
  let h0 : Umgebung := Umgebung.referenz k 2 sicht
  let h : Umgebung := { h0 with politik := { h0.politik with antwort := fun _ _ _ => .warten } }
  refine ⟨h, ?_, ?_⟩
  · let hw := Umgebung.referenz_hardware k 2 sicht (Plattform.katalog_wohlgeformt .x86_64) (by decide)
    exact
      { katalog := hw.katalog
        ziel := hw.ziel
        abi := hw.abi
        kerne := hw.kerne
        float := hw.float
        lader := hw.lader
        mmu := hw.mmu
        pages := hw.pages
        interrupts := hw.interrupts
        persistence := hw.persistence }
  · intro hw
    have selected : k.enthaelt (.endpoint q.endpoint) := by
      rw [hqend]
      change Plattform.x86_64.katalog.enthaelt (.endpoint .hosted)
      apply List.mem_append_right
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_map_of_mem
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    have sel' : k.enthaelt (.endpoint .hosted) := hqend ▸ selected
    have fixiert : wirdFixiert k q := Or.inr ⟨hqend, Or.inr sel'⟩
    have eqn := hw.antwort 0 [] q fixiert
    have eqn' : Entscheidung.warten = atomar Plattform.x86_64 s q := by
      simpa only [h, h0, Umgebung.referenz, k, sicht, Plattform.katalog] using eqn
    rw [hatomar] at eqn'
    cases eqn'

/-- Non-degeneracy as a catalogue witness: the environment that breaks its row is named by a
    catalogue too, so it can be used as a premise of a run (see `hardwareCore_strict_lauf`). -/
theorem hardwareCore_strict : ∃ k h, HardwareCore k h ∧ ¬ Hardware k h := by
  obtain ⟨h, core, fail⟩ := hardwareCore_strict_x86
  exact ⟨Plattform.x86_64.katalog, h, core, fail⟩

end Gabbro.Core.Katalog
