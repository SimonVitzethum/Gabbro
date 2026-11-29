/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Erfuellbar.lean
  Subject:   Non-vacuity of the AArch64 hardware row: an execution with several contexts (the
             two threads of store buffering) that is consistent. No witness runs a compiler on a
             source text; the graph and its proof are the ones of Sb.lean.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Sb

@[expose] public section

namespace Gabbro.Core.Speicher

open SbEv

/-- **AArch64 consistency is satisfiable with several contexts.** There is a nonempty event
    type, a graph and extra relations that are consistent, and two events in distinct contexts. -/
def AArch64ErfuellbarAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    Nonempty E ∧ G.AArch64Konsistent Z ∧
      ∃ a b : E, Z.gleich a a ∧ Z.gleich b b ∧ ¬ Z.gleich a b

theorem aarch64_erfuellbar : AArch64ErfuellbarAussage := by
  refine ⟨SbEv, Bool, Nat, sbGraph, sbZ, ⟨wx⟩, sb_konsistent, wx, wy, ?_, ?_, ?_⟩
  · show sbZ.gleich wx wx
    decide
  · show sbZ.gleich wy wy
    decide
  · show ¬ sbZ.gleich wx wy
    decide

end Gabbro.Core.Speicher
