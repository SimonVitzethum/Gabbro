module

public import Core.Fortschritt.Beweise.AntwortBeiGelegenheit
public import Core.Beobachtung.Projektion

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine

/-- The source dispatcher gives the selected core the cut. At a cut
    without a selected core, the endpoint's delivery offer is eligible. -/
def quellAntwortAuswahl (angebot : Gelegenheit) (endpunkt : Endpunkt) : Bool :=
  angebot.core.isNone && angebot.delivery endpunkt

def QuellAntwortAuswahlAussage : Prop :=
  ∀ (angebot : Gelegenheit) endpunkt,
    quellAntwortAuswahl angebot endpunkt = true ↔
      angebot.core = none ∧ angebot.delivery endpunkt = true

theorem quellAntwortAuswahl_korrekt : QuellAntwortAuswahlAussage := by
  intro angebot endpunkt
  cases h : angebot.core with
  | none => simp only [quellAntwortAuswahl, h, Option.isNone_none, Bool.true_and, true_and]
  | some core => simp only [quellAntwortAuswahl, h, Option.isNone_some, Bool.false_and,
      Bool.false_eq_true, reduceCtorEq, false_and]

/-- A simultaneous delivery and live selected core occur in a conformant
    history. The source dispatcher reserves this cut for the core. -/
theorem quellAntwortAuswahl_erfuellbar (start : AussenStart)
    (g : SpeicherGraph Unit Unit) (bytes : List UInt8) :
    let run := Annahme.Hosted.hardware bytes
    let E := Fortschritt.wettbewerbEinheit
    let s := Fortschritt.fragendLebendig start g
    let a := Annahme.Hosted.angekommen start bytes
    run.konform E.katalog (Annahme.Hosted.umgebung bytes) ∧
      KannSchreiten run 2 Annahme.Hosted.kontext s ∧
      s.AntwortAngeboten E.katalog run 2 a ∧
      quellAntwortAuswahl (run.angebot 2) a.question.endpoint = false := by
  refine ⟨Annahme.Hosted.konform bytes, Fortschritt.wettbewerb_bereit start g bytes,
    Fortschritt.wettbewerb_antwort_angeboten start bytes g, rfl⟩

/-- Equal public offer projections select the same core, even when secret
    delivery opportunities differ. -/
theorem quellAntwortAuswahl_kern {Ort : Type} (label : Etiketten Ort) {left right : Gelegenheit}
    (gleich : angebotProjektion label left = angebotProjektion label right) :
    left.core = right.core :=
  congrArg Prod.fst gleich

/-- The reference schedule remains hardware-fair and can offer a core at
    every cut. Delivery fairness over offers alone does not imply a free cut. -/
theorem quellAntwortAuswahl_referenz (k : Katalog.Katalog) (cores : Nat)
    (sicht : Nat → AussenVerlauf → AussenSicht)
    (valid : KatalogWohlgeformt k) (positive : 0 < cores) :
    let run := Umgebung.referenzLauf k cores sicht
    FairLaeufe k (Umgebung.referenz k cores sicht) run ∧
      ∀ t endpunkt, quellAntwortAuswahl (run.angebot t) endpunkt = false :=
  ⟨Umgebung.referenz_fair k cores sicht valid positive, fun _ _ => rfl⟩

end Gabbro.Core.Beobachtung
