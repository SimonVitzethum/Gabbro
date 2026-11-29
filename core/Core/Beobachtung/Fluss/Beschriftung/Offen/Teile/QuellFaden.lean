/-
  File:      core/Core/Beobachtung/Fluss/Beschriftung/Offen/Teile/QuellFaden.lean
  Subject:   THE SOURCE COMPARISON FOR THE LIFECYCLE FORM. Lifecycle instructions have no source form, so a
             head instruction read from an accepted source unit is always frame-only or an access. A lifecycle
             head therefore cannot occur, and its noninterference obligation holds without using the flow rule.
-/
module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellVergleich
public import Core.Annahme.Quellbindung
public import Core.Linken.Aussage
public import Core.Ast.Semantik.Runtime.Atom.Klassenrein
public import Core.Ast.Semantik.Runtime.Regeln

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Befehl Zustand Plan KlassenRein Klassengut)

namespace QuelleFaden

/-- Every source construction supplies a fragment whose code is frame-only or access. -/
theorem quellHerkunft_klassenrein {P : Plattform} {p : Fragment}
    (h : Annahme.Quelle.FragmentHerkunft P p) : p.KlassenRein := by
  cases h with
  | quelle P t => exact programm_klassenrein t
  | mitInvarianten P u => exact programm_klassenrein u.baum
  | verlinkt plan frag link => exact Linken.linke_klassenrein link

/-- The head of an accepted source unit is frame-only or an access: the binding reads the head from
    the code of a source construction, and the head instruction is an element of that code. -/
theorem quell_kopf_klassengut {E : Ast.Semantik.Einheit} (h : Annahme.Quelle.Akzeptiert E)
    {s : Ast.Semantik.Zustand} {c : Kontext} {b : Befehl}
    (kopfEq : E.system.kopf s c = some b) : b.Klassengut := by
  obtain ⟨P, p, herkunft, ideal, _⟩ := h.1.2
  have rein : p.KlassenRein := quellHerkunft_klassenrein herkunft
  rw [ideal.2.1] at kopfEq
  change Ast.Semantik.kopf p.code s c = some b at kopfEq
  have mem : b ∈ p.code := by
    unfold Ast.Semantik.kopf at kopfEq
    split at kopfEq
    · cases kopfEq
    · split at kopfEq
      · cases kopfEq
      · by_cases stopp : (s.lokal c).stopp.isNone
        · rw [if_pos stopp] at kopfEq
          exact List.mem_of_getElem? kopfEq
        · rw [if_neg stopp] at kopfEq
          cases kopfEq
    · cases kopfEq
  exact rein b mem

/-- A lifecycle instruction is neither frame-only nor an access. -/
theorem befehl_faden_nicht_klassengut (z : Ast.Semantik.Fadenform) :
    ¬ (Befehl.faden z).Klassengut := by
  intro gut
  rcases gut with priv | access
  · exact Befehl.privat_ne_faden_klasse (Befehl.faden z) priv z rfl
  · rcases access with ⟨z', eq⟩
    cases eq

/-- An accepted source unit never has a lifecycle head, so the noninterference obligation for a
    lifecycle instruction is discharged by contradiction; the flow premise is not needed. -/
theorem quellVergleichFaden : QuellVergleichFadenAussage := by
  intro p platform z accepted _
  intro h₁ h₂ ρ₁ ρ₂ vergleich predictor t c w spur vor vorEq kopfEq tick kopplung
  exact (befehl_faden_nicht_klassengut z (quell_kopf_klassengut accepted kopfEq)).elim

end QuelleFaden
end Gabbro.Core.Beobachtung
