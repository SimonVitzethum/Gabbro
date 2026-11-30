module

public import Core.Katalog.Ziel

@[expose] public section

namespace Gabbro.Core.Katalog

/-- An adversarial prediction for a branch, indirect target or store-to-load forwarding choice.
    The inputs are the site and the preceding sequence of speculative sites. -/
structure Praediktor where
  sprung : Nat → List Nat → Bool
  indirekt : Nat → List Nat → Nat
  weiterleitung : Nat → List Nat → Option Nat

/-- A finite window may be used only when it is covered by a catalogue assumption. -/
structure Spekulationshuelle where
  fenster : Option Nat

/-- No finite speculation window has been established for the current platform rows. -/
def Plattform.spekulationshuelle : Plattform → Spekulationshuelle
  | .x86_64 | .aarch64 | .riscv64 => ⟨none⟩

/-- One slot per speculative instruction, including instructions that touch no address. -/
def Spekulationshuelle.zugriffe (h : Spekulationshuelle) (ausfuehrung : List (Option Ort)) : List Ort :=
  (match h.fenster with
   | none => ausfuehrung
   | some n => ausfuehrung.take n).filterMap id

/-- Audit finding for the speculation envelope: no approved platform row claims a finite window.
    Vendor documentation leaves the transient-execution depth of Spectre (branch and indirect
    prediction) and Meltdown (fault-driven transient execution) classes unbounded, so a finite
    bound would be a hardware claim without a source. The row stays open on all three targets. -/
theorem plattform_spekulationshuelle_offen (p : Plattform) :
    (p.spekulationshuelle).fenster = none := by
  cases p <;> rfl

/-- With an open window every speculative access stays admitted. Nothing is narrowed by the
    envelope, so an access a vendor leaves possible is never excluded by this row. -/
theorem spekulationshuelle_offen_zugriffe (h : Spekulationshuelle)
    (offen : h.fenster = none) (ausfuehrung : List (Option Ort)) :
    h.zugriffe ausfuehrung = ausfuehrung.filterMap id := by
  simp only [Spekulationshuelle.zugriffe, offen]

/-- The envelope is non-vacuous: an open row admits a concrete access sequence with two sites. -/
theorem spekulationshuelle_offen_erfuellbar :
    ∃ (h : Spekulationshuelle) (spur : List (Option Nat)),
      h.fenster = none ∧ h.zugriffe spur = spur.filterMap id ∧
      (spur.filterMap id).length = 2 := by
  refine ⟨Plattform.x86_64.spekulationshuelle, [some 0, none, some 1], ?_, ?_, ?_⟩
  · exact plattform_spekulationshuelle_offen .x86_64
  · exact spekulationshuelle_offen_zugriffe _ (plattform_spekulationshuelle_offen .x86_64) _
  · simp only [List.filterMap_cons, Option.map_some, List.filterMap_nil, List.length_cons,
      List.length_nil]

end Gabbro.Core.Katalog
