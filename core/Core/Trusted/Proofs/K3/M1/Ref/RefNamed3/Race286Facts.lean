module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286States

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Started and ended facts for the two run chains of `r286race` (NV:286): context `0`
  is started throughout both traces and ended only at its final stop; context `1` is
  started from its spawn on and not ended before its stop.
-/

theorem r286raceA0_started0 {M : CodeModel} :
    (r286raceA0 (M := M)).ref.started 0 = true := by rfl

theorem r286raceA0_ended0 {M : CodeModel} :
    (r286raceA0 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceA0_ended1 {M : CodeModel} :
    (r286raceA0 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceB0_started0 {M : CodeModel} :
    (r286raceB0 (M := M)).ref.started 0 = true := by rfl

theorem r286raceB0_ended0 {M : CodeModel} :
    (r286raceB0 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceB0_ended1 {M : CodeModel} :
    (r286raceB0 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceA1_started0 {M : CodeModel} :
    (r286raceA1 (M := M)).ref.started 0 = true := by rfl

theorem r286raceA1_ended0 {M : CodeModel} :
    (r286raceA1 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceA2_started0 {M : CodeModel} :
    (r286raceA2 (M := M)).ref.started 0 = true := by rfl

theorem r286raceA2_ended0 {M : CodeModel} :
    (r286raceA2 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceA3_started0 {M : CodeModel} :
    (r286raceA3 (M := M)).ref.started 0 = true := by rfl

theorem r286raceA3_ended0 {M : CodeModel} :
    (r286raceA3 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceA4_started0 {M : CodeModel} :
    (r286raceA4 (M := M)).ref.started 0 = true := by rfl

theorem r286raceA4_ended0 {M : CodeModel} :
    (r286raceA4 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceA4_started1 {M : CodeModel} :
    (r286raceA4 (M := M)).ref.started 1 = true := by rfl

theorem r286raceA4_ended1 {M : CodeModel} :
    (r286raceA4 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceA5_ended1 {M : CodeModel} :
    (r286raceA5 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceA6_started1 {M : CodeModel} :
    (r286raceA6 (M := M)).ref.started 1 = true := by rfl

theorem r286raceA6_ended1 {M : CodeModel} :
    (r286raceA6 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceA7_ended1 {M : CodeModel} :
    (r286raceA7 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceA8_started1 {M : CodeModel} :
    (r286raceA8 (M := M)).ref.started 1 = true := by rfl

theorem r286raceA8_ended1 {M : CodeModel} :
    (r286raceA8 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceA9_started1 {M : CodeModel} :
    (r286raceA9 (M := M)).ref.started 1 = true := by rfl

theorem r286raceA9_ended1 {M : CodeModel} :
    (r286raceA9 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceA10_started1 {M : CodeModel} :
    (r286raceA10 (M := M)).ref.started 1 = true := by rfl

theorem r286raceA10_ended1 {M : CodeModel} :
    (r286raceA10 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceA11_started1 {M : CodeModel} :
    (r286raceA11 (M := M)).ref.started 1 = true := by rfl

theorem r286raceA11_ended1 {M : CodeModel} :
    (r286raceA11 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceA13_started0 {M : CodeModel} :
    (r286raceA13 (M := M)).ref.started 0 = true := by rfl

theorem r286raceA13_ended0 {M : CodeModel} :
    (r286raceA13 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceA14_started0 {M : CodeModel} :
    (r286raceA14 (M := M)).ref.started 0 = true := by rfl

theorem r286raceA14_ended0 {M : CodeModel} :
    (r286raceA14 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceA15_started0 {M : CodeModel} :
    (r286raceA15 (M := M)).ref.started 0 = true := by rfl

theorem r286raceA15_ended0 {M : CodeModel} :
    (r286raceA15 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceB1_started0 {M : CodeModel} :
    (r286raceB1 (M := M)).ref.started 0 = true := by rfl

theorem r286raceB1_ended0 {M : CodeModel} :
    (r286raceB1 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceB2_started0 {M : CodeModel} :
    (r286raceB2 (M := M)).ref.started 0 = true := by rfl

theorem r286raceB2_ended0 {M : CodeModel} :
    (r286raceB2 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceB3_started0 {M : CodeModel} :
    (r286raceB3 (M := M)).ref.started 0 = true := by rfl

theorem r286raceB3_ended0 {M : CodeModel} :
    (r286raceB3 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceB4_started0 {M : CodeModel} :
    (r286raceB4 (M := M)).ref.started 0 = true := by rfl

theorem r286raceB4_ended0 {M : CodeModel} :
    (r286raceB4 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceB5_started0 {M : CodeModel} :
    (r286raceB5 (M := M)).ref.started 0 = true := by rfl

theorem r286raceB5_ended0 {M : CodeModel} :
    (r286raceB5 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceB6_started0 {M : CodeModel} :
    (r286raceB6 (M := M)).ref.started 0 = true := by rfl

theorem r286raceB6_ended0 {M : CodeModel} :
    (r286raceB6 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceB7_started0 {M : CodeModel} :
    (r286raceB7 (M := M)).ref.started 0 = true := by rfl

theorem r286raceB7_ended0 {M : CodeModel} :
    (r286raceB7 (M := M)).ref.ended 0 = false := by rfl

theorem r286raceB8_started1 {M : CodeModel} :
    (r286raceB8 (M := M)).ref.started 1 = true := by rfl

theorem r286raceB8_ended1 {M : CodeModel} :
    (r286raceB8 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceB9_started1 {M : CodeModel} :
    (r286raceB9 (M := M)).ref.started 1 = true := by rfl

theorem r286raceB9_ended1 {M : CodeModel} :
    (r286raceB9 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceB10_started1 {M : CodeModel} :
    (r286raceB10 (M := M)).ref.started 1 = true := by rfl

theorem r286raceB10_ended1 {M : CodeModel} :
    (r286raceB10 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceB11_started1 {M : CodeModel} :
    (r286raceB11 (M := M)).ref.started 1 = true := by rfl

theorem r286raceB11_ended1 {M : CodeModel} :
    (r286raceB11 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceB12_started1 {M : CodeModel} :
    (r286raceB12 (M := M)).ref.started 1 = true := by rfl

theorem r286raceB12_ended1 {M : CodeModel} :
    (r286raceB12 (M := M)).ref.ended 1 = false := by rfl

theorem r286raceB13_started1 {M : CodeModel} :
    (r286raceB13 (M := M)).ref.started 1 = true := by rfl

theorem r286raceB13_ended1 {M : CodeModel} :
    (r286raceB13 (M := M)).ref.ended 1 = false := by rfl

end Gabbro.Core.Goal.M1.RefNamed
