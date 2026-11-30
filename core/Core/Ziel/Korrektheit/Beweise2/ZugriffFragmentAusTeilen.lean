/-
  THE ACCESS-FRAGMENT NONINTERFERENCE LEG from the run-level access coupling and the liveness of the
  memory model. The family dispatch uses `KlassenRein`: a form at the head of a step in an accepted
  fragment is frame-only or an access instruction, so `rahmenschritt_koppelt` and the proved
  concrete-form packet `Beobachtung.zugriffFormNI` cover all cases. The remaining premise is the
  proved liveness of every access form.
-/
module

public import Core.Beobachtung.Fluss.Beweise.Zugriff.Lauf
public import Core.Beobachtung.Fluss.Beweise.Zugriff.NI
public import Core.Ziel.Korrektheit.Beweise2.FragmentCore
public import Core.Ziel.Korrektheit.Beweise2.ZugriffNIFragment

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core
open Gabbro.Core.Beobachtung
open Katalog Maschine

/-- The hardware-core fragment NI leg, from the run-level access coupling and the liveness of the
    memory model. All obligations take `VergleichCore`, so no environment row is consulted. -/
theorem zugriffNichtinterferentCore
    (existiert : ZugriffSchrittExistiertAussage)
    (zugriff : Beobachtung.ZugriffFormNIAussage)
    (p : Ast.Semantik.Fragment) (plattform : Katalog.Plattform) (mitZugriff : p.MitZugriff)
    (akzeptiert : Annahme.Akzeptiert (p.einheit plattform)) :
    Beobachtung.NichtinterferentCore (p.einheit plattform) := by
  have klassenrein : p.KlassenRein := mitZugriff.1
  apply niAkzeptierterEinheitCore (p.einheit plattform) akzeptiert
  · exact fragmentStartNICore p plattform (Annahme.akzeptiert_fluss akzeptiert).1
  · intro f fluss h₁ h₂ ρ₁ ρ₂ vergleich predictor t c w spur vor zustand kopf tick kopplung
    have fmem : f ∈ p.code := Ast.Semantik.kopf_mem (code := p.code) kopf
    rcases klassenrein f fmem with hpriv | ⟨z, hz⟩
    · exact rahmenschritt_koppelt vergleich zustand kopf tick
        (Beobachtung.antwortNICore p plattform h₂ ρ₂ vergleich.rechts t · ·) hpriv fluss kopplung
    · subst f
      exact zugriff p plattform z fluss vergleich predictor t c w spur vor
        zustand kopf tick kopplung
  · intro h₁ h₂ ρ₁ ρ₂ v predictor t w spur tick protokoll kopplung
    cases w with
    | kontext _ _ => exact False.elim protokoll
    | antwort a => exact (Beobachtung.antwortNICore p plattform h₁ ρ₁ v.links t a spur tick).elim
    | interrupt _ => exact interruptNI p plattform v predictor t _ spur tick trivial kopplung
    | absturz => exact absturzNI p plattform v predictor t _ spur tick trivial kopplung
    | iommu _ _ => exact (Lauf.ohneIommu _ ρ₁ rfl tick).elim
  · intro h₁ h₂ ρ₁ ρ₂ v predictor t idle kopplung
    exact pause_klassenrein existiert p plattform klassenrein v predictor t idle kopplung

/-- The fragment NI leg, from the run-level access coupling and the liveness of the memory model. -/
theorem zugriffNIFragmentAusTeilen
    (existiert : ZugriffSchrittExistiertAussage)
    (zugriff : Beobachtung.ZugriffFormNIAussage) : ZugriffNIFragmentAussage := by
  intro p plattform mitZugriff akzeptiert
  exact nichtinterferentCore_zu_nichtinterferent (p.einheit plattform)
    (zugriffNichtinterferentCore existiert zugriff p plattform mitZugriff akzeptiert)

end Gabbro.Core.Ziel.Korrektheit
