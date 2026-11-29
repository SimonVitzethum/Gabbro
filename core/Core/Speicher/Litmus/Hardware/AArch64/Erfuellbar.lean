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

open a64SbEv

/-- **AArch64 consistency is satisfiable with several contexts.** There is a nonempty event
    type, a graph and extra relations that are consistent, and two events in distinct contexts. -/
def a64AArch64ErfuellbarAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    Nonempty E ∧ G.a64AArch64Konsistent Z ∧
      ∃ a b : E, Z.gleich a a ∧ Z.gleich b b ∧ ¬ Z.gleich a b

theorem a64aarch64_erfuellbar : a64AArch64ErfuellbarAussage := by
  refine ⟨a64SbEv, Bool, Nat, a64sbGraph, a64sbZ, ⟨wx⟩, a64sb_konsistent, wx, wy, ?_, ?_, ?_⟩
  · simp only [a64sbZ]
    decide
  · simp only [a64sbZ]
    decide
  · simp only [a64sbZ]
    decide

end Gabbro.Core.Speicher
