/-
  File:      core/Core/Maschine/Schritte/LaeufeCore.lean
  Subject:   M10, PERFECT-MODEL §2.4/§4 — implementation runs under the hardware-only premise.
             `LaeufeCore` keeps every conjunct of `Laeufe` except the environment rows:
             the outside answers and DMA effects are the policy of a `HardwareCore`
             environment, so an environment party may break its own row. The machine
             step relation is unchanged; only the quantified premise is weaker.
-/
module

public import Core.Maschine.Schritte.StartBasis
public import Core.Katalog.Rows.HardwareCore.Proofs

@[expose] public section

namespace Gabbro.Core.Maschine

open Gabbro.Core.Katalog

variable {L Ort Wert Raum Lok Grund Bedingung Wahl ι : Type}
variable [DecidableEq L]
variable (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl ι)

/-- Maximal implementation runs whose hardware premise contains no environment row. The
    concrete steps select `h.politik` through `HwLauf.konform`; the answer and DMA rows of
    `Hardware` are not used by any step, so the run exists for arbitrary outside behaviour. -/
def LaeufeCore (h : Umgebung) (ρ : Lauf E) : Prop :=
  HardwareCore E.katalog h ∧ ρ.hw.konform E.katalog h ∧ E.ZulStart h ρ.start ∧
    ρ.zeit.zustand 0 = E.laden ρ.start (h.lade E.bild) ∧
    startRegionVoll E.schranken.speicher ρ.start = false

variable {E} in
/-- Every full run is a hardware-core run: weakening the premise keeps the old runs. -/
theorem Laeufe.core {h : Umgebung} {ρ : Lauf E} (lauf : Laeufe E h ρ) : LaeufeCore E h ρ :=
  ⟨hardware_to_core lauf.1, lauf.2.1, lauf.2.2.1, lauf.2.2.2.1, lauf.2.2.2.2⟩

variable {E} in
theorem LaeufeCore.anfang {h : Umgebung} {ρ : Lauf E} (lauf : LaeufeCore E h ρ) :
    ρ.zeit.zustand 0 = E.laden ρ.start (h.lade E.bild) :=
  lauf.2.2.2.1

variable {E} in
theorem LaeufeCore.start_erlaubt {h : Umgebung} {ρ : Lauf E} (lauf : LaeufeCore E h ρ) :
    startRegionVoll E.schranken.speicher ρ.start = false :=
  lauf.2.2.2.2

/-- The run constructor with the hardware-core premise. Its proof is the same maximal
    time lift as `lauf_mit_hw`; no environment row is consulted. -/
theorem lauf_mit_hw_core {h : Umgebung} {s : AussenStart} {hw : HwLauf}
    (hardware : HardwareCore E.katalog h) (start : E.ZulStart h s)
    (konform : hw.konform E.katalog h)
    (passt : startRegionVoll E.schranken.speicher s = false) :
    ∃ ρ, LaeufeCore E h ρ ∧ ρ.start = s ∧ ρ.hw = hw := by
  obtain ⟨zeit, init⟩ := Zeitlauf.existiert (Lauffolge E hw) (E.laden s (h.lade E.bild))
  exact ⟨⟨s, hw, zeit⟩, ⟨hardware, konform, start, init, passt⟩, rfl, rfl⟩

/-- A start with no grant is admitted under the hardware-core premise alone. -/
theorem lauf_ab_start_core {h : Umgebung} {s : AussenStart}
    (hardware : HardwareCore E.katalog h) (start : E.ZulStart h s)
    (passt : startRegionVoll E.schranken.speicher s = false) :
    ∃ ρ, LaeufeCore E h ρ ∧ ρ.start = s := by
  let hw : HwLauf := ⟨fun _ => ⟨none, fun _ => false, [], fun _ => false, false, false, 0⟩,
    h.politik, (fun _ => false)⟩
  have konform : hw.konform E.katalog h := by
    refine ⟨rfl, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact fun _ h => nomatch h
    · exact fun _ h => nomatch h
    · exact fun _ h => (List.not_mem_nil h).elim
    · exact fun _ h => nomatch h
    · exact fun h => h.elim (fun h => nomatch h) (fun h => nomatch h)
  obtain ⟨ρ, run, sameStart, _⟩ := lauf_mit_hw_core E hardware start konform passt
  exact ⟨ρ, run, sameStart⟩

end Gabbro.Core.Maschine
