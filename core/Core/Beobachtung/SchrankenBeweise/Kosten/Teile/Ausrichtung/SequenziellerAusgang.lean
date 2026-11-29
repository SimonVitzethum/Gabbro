module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Einstiege
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SequentialBasics

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The last loader row is a counted sequential instruction. Its successor
    has no row because the instruction ends the frame. -/
theorem sequenziellerAusgang_keinNachfolger :
    ∃ (u : Ast.Unit) (depth pc : Nat),
      (programm u).code[pc]? = some .ende ∧ sequentialArt .ende ∧
      kostenRestAmOrt u depth pc none (fun _ => none) = some 1 ∧
      kostenRestAmOrt u depth (pc + 1) none (fun _ => none) = none := by
  obtain ⟨u, rows, profile, _⟩ := unitRestProfil_zeilenform_erfuellbar
  obtain ⟨_, _, _, _, computed, callee, _, _, _⟩ := unitRestProfil_zerlegung profile
  let pc := (unitBody u.2).code.length + 1
  obtain ⟨_, head, _, row⟩ := unitRestProfil_dispatch computed callee profile
  have atEnd : rows.length = pc + 1 := by
    rw [unitRestProfil_laenge profile]
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.length_append, List.length_singleton, pc]
  refine ⟨u, 1, pc, head, Or.inr (Or.inl rfl), ?_, ?_⟩
  · exact kostenRestAmOrt_ausZeile profile row rfl _
  · simp only [kostenRestAmOrt, profile, List.getElem?_eq_none (le_of_eq atEnd),
      Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.join_none]

end Gabbro.Core.Beobachtung
