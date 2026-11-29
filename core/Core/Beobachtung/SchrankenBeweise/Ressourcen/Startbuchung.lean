module

public import Core.Beobachtung.SchrankenBeweise.Ressourcen.StartByteHandoff

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Zustand ladeStartbuchung)

/-- A valid image with a grant above the memory ceiling produces a named refusal. -/
theorem ladeStartbuchung_regionVoll (p : Fragment) (P : Plattform)
    (a : AussenStart) (image : Ladung) {n : Nat}
    (bild : image.starts 0 = some 0 ∧ image.bytes 0 = some 0)
    (voll : n < handoffByteFootprint a.regions) :
    ladeStartbuchung p.eingang p.eintritte p.speicher P a image (some n)
      (p.oeffentlicheKanaele a) = .error .regionVoll := by
  rw [ladeStartbuchung, if_pos bild]
  simp only [startRegionVoll, Option.any, decide_eq_true voll, ite_true]

/-- A positive grant fits at its exact ceiling and fails at the next smaller ceiling. -/
theorem ladeStartbuchung_erfuellbar (p : Fragment) (P : Plattform) :
    ∃ (a : AussenStart) (image : Ladung),
      a.regions = [⟨0, 1⟩] ∧
      (∃ s : Zustand, ladeStartbuchung p.eingang p.eintritte p.speicher P a image (some 1) =
        .ok s ∧ (LebendeZellen s).encard = 1) ∧
      ladeStartbuchung p.eingang p.eintritte p.speicher P a image (some 0) = .error .regionVoll := by
  let a : AussenStart := ⟨0, fun i => if i = 0 then some 0 else none,
    [⟨0, 1⟩], fun _ => none, .leer⟩
  let image := Ast.Semantik.bild.lade
  let grenzen : Schrankendaten Nat Ast.Semantik.Rahmen := { speicher := some 1 }
  let s := (I.startzustand (p.einheit P grenzen) a).2
  have bild : image.starts 0 = some 0 ∧ image.bytes 0 = some 0 := ⟨rfl, rfl⟩
  have footprint : handoffByteFootprint a.regions = 1 := rfl
  have passt : ladeStartbuchung p.eingang p.eintritte p.speicher P a image (some 1) = .ok s := by
    rw [ladeStartbuchung, if_pos bild]
    simp only [startRegionVoll, Option.any, footprint,
      decide_eq_false (Nat.lt_irrefl 1), Bool.false_eq_true, ite_false]
    first | rfl | assumption
  exact ⟨a, image, rfl, ⟨s, passt, fragment_start_bytes p P grenzen a⟩,
    ladeStartbuchung_regionVoll p P a image bild (footprint.symm ▸ Nat.zero_lt_one)⟩

end Gabbro.Core.Beobachtung
