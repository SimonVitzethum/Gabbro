module

public import Core.Ast.Aggregate.InternalState.Ingress

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog Aussen

/-- A source instruction step has a non-question action: the question operand of
    `.aussen (.frage ..)` is `Operand.keiner`, so its rule takes the refusal branch. -/
private theorem fragment_ideal_still {p : Fragment} (platform : Plattform)
    {c : Kontext} {s u : Zustand} {plan : Plan}
    (step : (p.einheit platform).system.ISchritt c s () [plan] u) :
    plan.aktion.Still := by
  obtain ⟨b, head, rule⟩ := step
  change (b.form.mitStapelgrenze none).ideal c s () [plan] u at rule
  change b.form.ideal c s () [plan] u at rule
  exact Befehl.impl_aktion_still b (w := ()) (c := c) (s := s) (p := plan) (u := u) rule

/-- A protocol action that is not a question leaves both pending leders untouched. -/
private theorem fragment_fuehrt_aus_leer
    {L Ort Wert Raum Lok Grund Bedingung : Type} [DecidableEq L]
    (e : Einrichtung L Ort Wert Raum Lok Grund Bedingung)
    {t : Nat} {c : Kontext} {s u v : Zustand L Ort Wert Raum Lok Grund}
    {aktion : Aktion L Bedingung} {sperren : List (Speicher.Etikett Ort Wert)}
    {ereignisse : List Ereignis}
    (step : FuehrtAus e t c s u aktion sperren ereignisse v)
    (fragenLeer : u.fragen = []) (antwortenLeer : u.antworten = [])
    (keinFrage : ∀ q, aktion ≠ .frage q) :
    v.fragen = [] ∧ v.antworten = [] := by
  cases step with
  | frage q => exact (keinFrage q rfl).elim
  | intern | warte _ | sperre _ _ | verbrauche _ | rueckkehr | starte | verbinde _
    | beende | wechsle _ _ _ _ | maskiere _ _ | prioritaet _ | sende _ _ _
    | leite _ _ _ | ruecknahmeAbschliessen _ =>
    constructor <;> (first | exact fragenLeer | exact antwortenLeer)

/-- A canonical fragment ideal run never has a pending question or answer at any cut. -/
private theorem fragment_ideal_leer (p : Fragment) (platform : Plattform)
    {run : I.Lauf (p.einheit platform)} (lauf : I.Laeufe (p.einheit platform) run) :
    ∀ t, (run.zeit.zustand t).fragen = [] ∧ (run.zeit.zustand t).antworten = [] := by
  intro t
  induction t with
  | zero =>
      rw [lauf.2.2.2.1]
      constructor <;> rfl
  | succ t ih =>
      cases run.zeit.takt t with
      | wartet _ eq _ =>
          rw [eq]
          exact ih
      | schritt _ step =>
          cases step with
          | kontext _ _ regel aus =>
              rename_i uState p1 sp ctx wahl keinAbsturz bereit label
              have still : p1.aktion.Still := by
                obtain ⟨b, head, rule⟩ := regel
                change (b.form.mitStapelgrenze none).ideal ctx (run.zeit.zustand t) wahl [p1] uState at rule
                change b.form.ideal ctx (run.zeit.zustand t) wahl [p1] uState at rule
                exact Befehl.impl_aktion_still b (w := wahl) (c := ctx) (s := run.zeit.zustand t)
                  (p := p1) (u := uState) rule
              obtain ⟨rahmen, _, _, v, ausgefuehrt, _, ziel⟩ := aus
              have uFragen : uState.fragen = [] := rahmen.fragen.trans ih.1
              have uAntworten : uState.antworten = [] := rahmen.antworten.trans ih.2
              have keinFrage : ∀ q, p1.aktion ≠ .frage q := by
                intro q h
                rw [h] at still
                exact False.elim still
              have leer := fragment_fuehrt_aus_leer (p.einheit platform).einrichtung
                ausgefuehrt uFragen uAntworten keinFrage
              rw [ziel]
              exact leer
          | antwort _ arrives =>
              obtain ⟨angebot, _, _, _⟩ := arrives
              obtain ⟨q, qmem, _⟩ := angebot.2.2.2.1
              rw [ih.1] at qmem
              cases qmem
          | interrupt _ enters =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, ziel⟩ := enters
              rw [ziel]
              exact ih
          | iommu dma => rw [dma.frame]; exact ih
          | absturz crash =>
              obtain ⟨_, _, _, _, ziel⟩ := crash
              rw [ziel]
              exact ih

/-- The pinned satisfaction statement is false: a canonical fragment run never has a
    pending answer, because no source instruction issues a question. -/
theorem numericReplyTransferErfuellbar_widerlegt : ¬ NumericReplyTransferErfuellbarAussage := by
  rintro ⟨p, platform, run, cut, c, slot, ev, raw, number, lauf,
    head, pending, valid, uebersetzt, ganzzahl, erfolg, fehlschlag⟩
  have leer := (fragment_ideal_leer p platform lauf cut.val).2
  simp only [Zustand.naechsteAntwort, Zustand.angekommen, leer, List.filter_nil,
    List.getElem?_nil] at pending
  cases pending

end Gabbro.Core.Ast.InternalState
