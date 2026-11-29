module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.SchleifenStartZeilen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every value admitted by the static counter predicate at a test address is
    bounded by the largest pass row recorded at that address. -/
theorem kostenGrenzen_zaehler_le_grenzenMax (u : Ast.Unit) {pc n : Nat}
    (admitted : (kostenGrenzen u).zaehler pc n) :
    n ≤ grenzenMax (programm u).schleifen pc := by
  unfold kostenGrenzen at admitted
  obtain ⟨bound, present, bounded⟩ := admitted
  exact bounded.trans (grenzenMax_mem present)

/-- A profile pass count that equals the largest recorded row discharges the
    pass premise required by the loop-start tick. -/
theorem schleifenStart_passBound_ausMax {u : Ast.Unit} {test passes : Nat}
    (equal : passes = grenzenMax (programm u).schleifen test) :
    ∀ n, (kostenGrenzen u).zaehler test n → n ≤ passes := by
  intro n admitted
  unfold kostenGrenzen at admitted
  rw [equal]
  exact kostenGrenzen_zaehler_le_grenzenMax u admitted

end Gabbro.Core.Beobachtung
