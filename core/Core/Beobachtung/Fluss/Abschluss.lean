module

public import Core.Beobachtung.Fluss.Lader
public import Core.Beobachtung.Fluss.Skalar
public import Core.Beobachtung.Fluss.Kontrollfluss
public import Core.Beobachtung.Fluss.AufrufSchleife
public import Core.Beobachtung.Fluss.Aggregat
public import Core.Beobachtung.Fluss.Text
public import Core.Beobachtung.Fluss.Variante
public import Core.Beobachtung.Fluss.Beweise.Antwort
public import Core.Beobachtung.Fluss.Interrupt
public import Core.Ziel.Korrektheit.Beweise2.FragmentCore
public import Core.Beobachtung.Fluss.Absturz

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Annahme Katalog
open Ast.Semantik (Fragment Befehl)

structure FragmentNIBeweise : Prop where
  skalar : SkalarNIAussage
  kontrollfluss : KontrollflussNIAussage
  aufrufSchleife : AufrufSchleifeNIAussage
  aggregat : AggregatNIAussage
  text : TextNIAussage
  variante : VarianteNIAussage
  antwort : AntwortNIAussageCore
  interrupt : InterruptNIAussage
  absturz : AbsturzNIAussage
  pause : PauseNIAussage

/-- Every accepted fragment has the hardware-core NI conclusion once its instruction and
    protocol proof packets are filled. No environment row is used by any obligation. -/
theorem akzeptiertes_fragment_niCore (beweise : FragmentNIBeweise)
    (p : Fragment) (plattform : Plattform) (rein : ∀ b ∈ p.code, b.Privat)
    (h : Akzeptiert (p.einheit plattform)) :
    NichtinterferentCore (p.einheit plattform) := by
  apply niAkzeptierterEinheitCore (p.einheit plattform) h
  · exact fragmentStartNICore p plattform (akzeptiert_fluss h).1
  · intro f quelle
    cases familie : f.familie with
    | skalar => exact beweise.skalar p plattform f familie quelle
    | kontrollfluss => exact beweise.kontrollfluss p plattform f familie quelle
    | aufrufSchleife => exact beweise.aufrufSchleife p plattform f familie quelle
    | aggregat => exact beweise.aggregat p plattform f familie quelle
    | text => exact beweise.text p plattform f familie quelle
    | variante => exact beweise.variante p plattform f familie quelle
    | zugriff =>
      intro h₁ h₂ ρ₁ ρ₂ vergleich predictor t c w spur vor zustand kopf spurGlied kopplung
      exact (Befehl.privat_ne_zugriff (rein f (Ast.Semantik.kopf_mem (code := p.code) kopf)) familie).elim
  · intro h₁ h₂ ρ₁ ρ₂ v predictor t w spur tick protokoll kopplung
    cases w with
    | kontext _ _ => exact False.elim protokoll
    | antwort a => exact (beweise.antwort p plattform h₁ ρ₁ v.links t a spur tick).elim
    | interrupt _ => exact beweise.interrupt p plattform v predictor t _ spur tick trivial kopplung
    | absturz => exact beweise.absturz p plattform v predictor t _ spur tick trivial kopplung
    | iommu offer read => exact (Maschine.Lauf.ohneIommu (p.einheit plattform) ρ₁ rfl tick).elim
  · intro h₁ h₂ ρ₁ ρ₂ v predictor t idle kopplung
    exact beweise.pause p plattform rein v predictor t idle kopplung

/-- Every accepted fragment has the earlier full-premise NI conclusions too: a full comparison
    is a core comparison and a full run is a core run. -/
theorem akzeptiertes_fragment_ni (beweise : FragmentNIBeweise)
    (p : Fragment) (plattform : Plattform) (rein : ∀ b ∈ p.code, b.Privat)
    (h : Akzeptiert (p.einheit plattform)) :
    Nichtinterferent (p.einheit plattform) :=
  nichtinterferentCore_zu_nichtinterferent (p.einheit plattform) (akzeptiertes_fragment_niCore beweise p plattform rein h)

end Gabbro.Core.Beobachtung
