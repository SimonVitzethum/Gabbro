/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/NumericReplyTransfer.lean
  Subject:   THE TRANSFER OF A VALIDATED NUMERIC REPLY INTO THE RECEIVING FRAME (S9).
              The consume transaction moves the input cursor of exactly the receiving context;
              the refined value, provenance and frame update follow the two outcomes of the
              numerical test. Proved from `verbrauch_lokal`, `validateInteger` and `narrow`.
              The deployment premise bundle over ideal fragment runs is empty: no fragment run
              ever holds a pending answer, so its negation is proved.
-/
module

public import Core.Ast.Aggregate.InternalState.Ingress
public import Core.Ast.Semantik.Runtime.Klasse.Beweise.FrageLaeufe
public import Core.Ast.Semantik.Runtime.Klasse.Schritt
public import Core.Ast.Semantik.Runtime.Faden.Erhalt

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

theorem numericReplyTransfer : NumericReplyTransferAussage := by
  intro c slot failure lo hi s ev pending valid raw translated number numeric
  have vl := Zustand.verbrauch_lokal s c
  simp only [consumeNumericReply]
  refine ⟨vl.2.1, vl.2.2, ?_⟩
  cases h : narrow lo hi number.zahl.wert with
  | none =>
    simp only [consumeNumericReply, validateInteger, h, Option.map_none, Aussen.ausAntwort,
      Zustand.verbrauche, Function.update_self, reduceCtorEq]
    exact ⟨trivial, trivial⟩
  | some refined =>
    have exactValue : refined.wert = number.zahl.wert := by
      unfold narrow at h
      split at h
      · cases h
        rfl
      · cases h
    simp only [consumeNumericReply, validateInteger, h, Option.map_some, Aussen.ausAntwort,
      Aussen.einzel, Zustand.verbrauche, Function.update_self,
      Rahmen.schreibe, reduceCtorEq]
    exact ⟨exactValue, trivial, trivial, trivial⟩

/-- An IOMMU step keeps the question and answer lists. -/
theorem iommuFragenAntworten {k : Katalog.Katalog} {run : HwLauf} {cut : Nat}
    {offer : IommuOffer} {read : Option UInt8} {s : Zustand} {spur : SchrittSpur Zelle Int}
    {next : Zustand} (h : IommuSchritt k run cut offer read s spur next) :
    next.fragen = s.fragen ∧ next.antworten = s.antworten := by
  obtain ⟨_, bus, _, _, _, _, action⟩ := h
  cases hact : offer.activity with
  | attempt _ =>
    simp only [hact] at action
    obtain ⟨_, _, _, rfl⟩ := action
    exact ⟨rfl, rfl⟩
  | complete _ _ =>
    simp only [hact] at action
    cases hres : bus.resolveCompletion _ _ _ with
    | none =>
      rw [hres] at action
      obtain ⟨_, _, rfl⟩ := action
      exact ⟨rfl, rfl⟩
    | some _ =>
      rw [hres] at action
      obtain ⟨_, _, _, heq⟩ := action
      rw [heq]
      exact ⟨rfl, rfl⟩
  | notify _ _ _ _ =>
    simp only [hact] at action
    obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := action
    rw [heq]
    exact ⟨rfl, rfl⟩

/-- Every cut of an ideal fragment run carries no questions and no answers. -/
theorem fragmentFragenAntwortenLeer (p : Fragment) (platform : Plattform)
    {rho : I.Lauf (p.einheit platform)}
    (lauf : I.Laeufe (p.einheit platform) rho) :
    ∀ t, (rho.zeit.zustand t).fragen = [] ∧ (rho.zeit.zustand t).antworten = [] := by
  intro t
  induction t with
  | zero =>
    rw [lauf.2.2.2.1]
    refine ⟨?_, ?_⟩ <;> simp only [I.startzustand, Fragment.einheit, startdaten, Zustand.start]
  | succ t ih =>
    cases htakt : rho.zeit.takt t with
    | wartet _ gleich _ =>
      rw [gleich]
      exact ih
    | schritt _ step =>
      cases step with
      | kontext _ _ regel aus =>
        have hstill :=
          fragment_aktion_still_ideal p platform lauf t _ _ _ _ _ rfl regel
        obtain ⟨b, _, transfer⟩ := regel
        obtain ⟨_, _, _, v, aktion, _, ziel⟩ := aus
        obtain ⟨_, _, _, _, _, _, hfragen, hantworten, _, _, _, _, _, _, _, _, _⟩ :=
          FuehrtAus.still_erhaelt aktion hstill
        cases hklasse : b.klasse with
        | lokal =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, rfl⟩
          rw [ziel]
          exact ⟨hfragen.trans (by simp only [Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.nach, ih.1, ih.2])⟩
        | ruf =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, rfl⟩
          rw [ziel]
          exact ⟨hfragen.trans (by simp only [Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.nach, ih.1, ih.2])⟩
        | lesen _ =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.verweigert, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.verweigert, ih.1, ih.2])⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.zugriffNach, Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.zugriffNach, Schrittform.nach, ih.1, ih.2])⟩
        | schreiben _ =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.verweigert, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.verweigert, ih.1, ih.2])⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.zugriffNach, Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.zugriffNach, Schrittform.nach, ih.1, ih.2])⟩
        | rmw _ =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.verweigert, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.verweigert, ih.1, ih.2])⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.zugriffNach, Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.zugriffNach, Schrittform.nach, ih.1, ih.2])⟩
        | zaun _ =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.verweigert, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.verweigert, ih.1, ih.2])⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.zugriffNach, Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.zugriffNach, Schrittform.nach, ih.1, ih.2])⟩
        | sperre _ =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.verweigert, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.verweigert, ih.1, ih.2])⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.zugriffNach, Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.zugriffNach, Schrittform.nach, ih.1, ih.2])⟩
        | frage =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, _, rfl⟩ | ⟨befugt, v, _, hplans, rfl⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.verweigert, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.verweigert, ih.1, ih.2])⟩
          · obtain ⟨q, hq, hbefugt⟩ := befugt
            have haussen := fragenBefugt_braucht_aussengriff hbefugt
            have hkein := fragment_ohne_aussengriff_ideal p platform lauf t
            exact False.elim (hkein _ _ _ haussen)
        | starte =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.verweigert, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.verweigert, ih.1, ih.2])⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.faedenNach, hklasse, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.faedenNach, hklasse, ih.1, ih.2])⟩
        | beende =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.verweigert, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.verweigert, ih.1, ih.2])⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.faedenNach, hklasse, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.faedenNach, hklasse, ih.1, ih.2])⟩
        | verbinde =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.verweigert, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.verweigert, ih.1, ih.2])⟩
          · rw [ziel]
            refine ⟨hfragen.trans ?_, hantworten.trans ?_⟩ <;>
              (simp only [Schrittform.faedenNach, hklasse] <;> split <;>
                simp only [ih.1, ih.2])
        | wechsle =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.verweigert, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.verweigert, ih.1, ih.2])⟩
          · rw [ziel]
            exact ⟨hfragen.trans (by simp only [Schrittform.faedenNach, hklasse, Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.faedenNach, hklasse, Schrittform.nach, ih.1, ih.2])⟩
        | verbrauche =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, rfl⟩
          rw [ziel]
          exact ⟨hfragen.trans (by simp only [Schrittform.verbraucheNach, Zustand.naechsteAntwort,
            Zustand.angekommen, List.filter_nil, List.getElem?_nil, Schrittform.nach, ih.1, ih.2]),
            hantworten.trans (by simp only [Schrittform.verbraucheNach, Zustand.naechsteAntwort,
            Zustand.angekommen, List.filter_nil, List.getElem?_nil, Schrittform.nach, ih.1, ih.2])⟩
        | maskiere =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, rfl⟩
          rw [ziel]
          exact ⟨hfragen.trans (by simp only [Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.nach, ih.1, ih.2])⟩
        | prioritaet =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, rfl⟩
          rw [ziel]
          exact ⟨hfragen.trans (by simp only [Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.nach, ih.1, ih.2])⟩
        | sendeUnterbrechung =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, rfl⟩
          rw [ziel]
          exact ⟨hfragen.trans (by simp only [Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.nach, ih.1, ih.2])⟩
        | leiteLeitung =>
          simp only [Fragment.einheit, system, Befehl.form, Schrittform.mitStapelgrenze,
            Schrittform.regel, Schrittform.ideal, hklasse, Gabbro.Core.Beobachtung.Schrankendaten.leer] at transfer
          rcases transfer with ⟨_, rfl⟩
          rw [ziel]
          exact ⟨hfragen.trans (by simp only [Schrittform.nach, ih.1, ih.2]), hantworten.trans (by simp only [Schrittform.nach, ih.1, ih.2])⟩
      | antwort _ h =>
        obtain ⟨q, mem, _, _, _, _, _⟩ := h.1.2.2.2.1
        rw [ih.1] at mem
        exact (List.not_mem_nil mem).elim
      | interrupt _ h =>
        obtain ⟨k, irq, c, nmi, _, _, _, _, _, _, heq⟩ := h
        rw [heq]
        simp only [Zustellzustand, Zustandseintritt]
        exact ih
      | absturz h =>
        rw [h.genau.2]
        simp only [Zustand.wiederanlauf]
        exact ih
      | iommu h =>
        have hkeep := iommuFragenAntworten h
        exact ⟨hkeep.1.trans ih.1, hkeep.2.trans ih.2⟩

/-- No fragment run ever holds a pending numeric answer: the transfer premise bundle is empty. -/
theorem numericReplyTransferErfuellbar_falsch : ¬ NumericReplyTransferErfuellbarAussage := by
  rintro ⟨p, platform, run, cut, c, slot, ev, raw, number, hrun, hkopf, hnext, _, _, _, _, _⟩
  have hleer := (fragmentFragenAntwortenLeer p platform hrun cut.val).2
  have hnone : (run.zeit.zustand cut.val).naechsteAntwort c = none := by
    simp only [Zustand.naechsteAntwort, Zustand.angekommen, hleer, List.filter_nil,
      List.getElem?_nil]
  rw [hnone] at hnext
  cases hnext

end Gabbro.Core.Ast.InternalState
