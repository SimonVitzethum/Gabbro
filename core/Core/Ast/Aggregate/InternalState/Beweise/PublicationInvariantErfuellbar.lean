/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/PublicationInvariantErfuellbar.lean
  Subject:   The pinned satisfiability statement `PublicationInvariantErfuellbarAussage`
             (`Core/Ast/Aggregate/InternalState/Exits.lean`) is proved by a concrete
             publishing run. The fragment runs one `ende` instruction from its entry
             context at the first tick; the memory plan is the empty one, and the
             declared invariant says that cell `(0,0)` starts at zero. The invariant is
             genuine: it rules out any other content of that cell, and it is preserved
             by every machine step because the content is immutable apart from a crash,
             whose restart plan satisfies it.
-/
module

public import Core.Ast.Aggregate.InternalState.Exits
public import Core.Ziel.Korrektheit.PrueferKlauseln
public import Core.Sicherheit.Praefix
public import Core.Katalog.Erfuellbar
public import Core.Ast.Semantik.Pflichten
public import Core.Ast.Semantik.Runtime.Klasse.Pflichten
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog Sicherheit Ziel.Korrektheit

/-- The declared representation predicate: cell `(0,0)` of the memory plan starts at zero. -/
def pubInvariantPredicate : Praedikat :=
  .vgl .eq (.zelle (.region 0 0)) (.konst 0)

/-- The declared invariant is not tautological: a state whose cell holds another value
    violates it. -/
theorem pubInvariantPredicate_nichtTrivial :
    ∃ s : Zustand, ¬ pubInvariantPredicate.gilt s := by
  refine ⟨{ Leerzustand with initial := fun _ => 5 }, ?_⟩
  simp only [Praedikat.gilt, pubInvariantPredicate, Praedikat.haelt,
    Vergleich.haelt, Ausdruck.wert]
  omega

/-- A unit fragment whose single command publishes to its caller and whose clause table
    declares one non-trivial invariant. -/
def pubInvariantFragment : Fragment :=
  { Fragment.einzel .ende with klauseln := ⟨[], [], [pubInvariantPredicate.gilt]⟩ }

/-- The decidable checker accepts the fragment: the empty plan satisfies the predicate,
    the restart plan satisfies it, and `ende` does not write the observed cell. -/
theorem pubInvariantFragment_akzeptiert (platform : Plattform) :
    pruefeEinheit pubInvariantFragment [pubInvariantPredicate] = true := rfl

/-- The clause table really declares the predicate, and the other two tables are empty. -/
theorem pubInvariantFragment_klauseln :
    pubInvariantFragment.klauseln.invariant = [pubInvariantPredicate].map Praedikat.gilt := by
    rfl

theorem pubInvariantFragment_voraus : pubInvariantFragment.klauseln.voraus = [] := rfl

theorem pubInvariantFragment_sicher : pubInvariantFragment.klauseln.sicher = [] := rfl

/-- A command step keeps the immutable memory content, hence every predicate over it. -/
theorem pubInvariant_kontext_erhaelt (platform : Plattform) {q : Praedikat}
    {s si s' : Zustand} {t : Nat} {c : Kontext}
    {plan : Plan} {spur : SchrittSpur Zelle Int}
    (haus : FuehrtSchrittAus (pubInvariantFragment.einheit platform).einrichtung
      t c s si plan spur s')
    (hq : q.gilt s) : q.gilt s' := by
  rcases haus with ⟨rahmen, _, sperren, v, action, memory, heq⟩
  have hv : v.initial = s.initial := FuehrtAus_initial rahmen action
  have hs : s'.initial = v.initial := by
    rw [heq]
  exact q.gilt_of_initial s s' (hs.trans hv).symm hq

/-- The declared predicate holds at every time of every ideal run of the fragment.
    The start installs the plan, pauses and non-command steps keep the content, command
    steps keep it by the machine framing, and a crash resets it to the restart plan. -/
theorem pubInvariant_gilt_immer (platform : Plattform)
    (ρ : I.Lauf (pubInvariantFragment.einheit platform))
    (hρ : I.Laeufe _ ρ) (t : Nat) :
    pubInvariantPredicate.gilt (ρ.zeit.zustand t) := by
  induction t with
  | zero =>
    rw [hρ.2.2.2.1]
    change pubInvariantPredicate.haelt pubInvariantFragment.speicher.initial
    rfl
  | succ t ih =>
    cases ρ.zeit.takt t with
    | wartet label _ _ =>
      rw [(ρ.zeit.wartet label).1]
      exact ih
    | schritt _ step =>
      cases step with
      | kontext _ _ _ haus =>
        exact pubInvariant_kontext_erhaelt platform haus ih
      | antwort _ h =>
        exact klauselnAntwortSchritt_erhaelt h _ ih
      | interrupt _ h =>
        exact klauselnInterruptSchritt_erhaelt h _ ih
      | iommu _ => exact (Bool.false_ne_true (by assumption)).elim
      | absturz h =>
        have hw0 : (pubInvariantFragment.einheit platform).einrichtung.wiederanlauf.initial =
            fun _ _ => 0 := rfl
        exact absturzSchritt_startet pubInvariantFragment [pubInvariantPredicate]
          (pubInvariantFragment_akzeptiert platform) h hw0 pubInvariantPredicate
          (List.mem_singleton.mpr rfl)

/-- The fragment satisfies its written clauses: requires and ensures are empty, and the
    invariant holds at every ideal cut. -/
theorem pubInvariantFragment_klauselnWahr (platform : Plattform) :
    Annahme.KlauselnWahr (pubInvariantFragment.einheit platform) := by
  intro ρ hρ
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [show (pubInvariantFragment.einheit platform).quelltabellen.klauseln.voraus = [] from rfl] at hp
    cases hp
  · intro t p hp
    have hlist : (pubInvariantFragment.einheit platform).quelltabellen.klauseln.invariant =
        [pubInvariantPredicate].map Praedikat.gilt := rfl
    rw [hlist] at hp
    obtain ⟨q, hqmem, rfl⟩ := List.mem_map.mp hp
    have qeq : q = pubInvariantPredicate := List.mem_singleton.mp hqmem
    subst q
    exact pubInvariant_gilt_immer platform ρ hρ t.val
  · intro t _ p hp
    rw [show (pubInvariantFragment.einheit platform).quelltabellen.klauseln.sicher = [] from rfl] at hp
    cases hp

/-- **The pinned satisfiability statement holds.** The witness is an entry-context `ende`
    step at the first tick of a crash-free reference run. -/
theorem publicationInvariantErfuellbar : PublicationInvariantErfuellbarAussage := by
  let platform : Plattform := .x86_64
  let p : Fragment := pubInvariantFragment
  let k : Katalog.Katalog := platform.katalog
  let sicht : Nat → AussenVerlauf → AussenSicht := fun _ _ => AussenSicht.leer
  let h : Katalog.Umgebung := Katalog.Umgebung.referenz k 1 sicht
  let hw : HwLauf := Umgebung.referenzLauf k 1 sicht
  let E : Einheit := p.einheit platform
  have fair : FairLaeufe k h hw :=
    Umgebung.referenz_fair k 1 sicht (Plattform.katalog_wohlgeformt platform) (Nat.zero_lt_succ 0)
  have hbild : E.bild.gueltig E.katalog.plattform.ziel := by
    change Semantik.bild.gueltig platform.ziel
    rcases Katalog.ziele_gut platform with ⟨_, _, _, _, _, _, _, _, _, helf⟩
    refine ⟨helf, ?_, ?_⟩
    · intro a byte present
      change (if a = 0 then some 0 else none) = some byte at present
      split at present
      · subst a
        exact Nat.pow_pos (Nat.zero_lt_succ _)
      · cases present
    · intro entry mem
      have entryZero : entry = 0 := List.mem_singleton.mp mem
      subst entry
      exact ⟨0, rfl⟩
  obtain ⟨start, zul, startLeer⟩ := zulStart_leer_erfuellbar fair.hardware hbild
  have passt : startRegionVoll E.schranken.speicher start = false :=
    startRegionVoll_leer E.schranken.speicher startLeer
  let s0 : Zustand := (I.startzustand E start).2
  have assignment0 : start.assignment 0 = some 0 := by
    obtain ⟨c, hc⟩ := zul.2.2.1 0 (by change 0 < (1 : Nat); exact Nat.zero_lt_succ 0)
    have bound : c < h.kernzahl := (zul.2.2.2.1 0 c hc).2
    have cZero : c = 0 := by
      change c < 1 at bound
      omega
    simpa [cZero] using hc
  have s0_status : s0.status eintritt = .laeuft := by
    simp only [s0, I.startzustand, E, p, pubInvariantFragment, Fragment.einheit,
      startdaten, Zustand.start, eintritt, startLeer, assignment0, ↓reduceIte]
  have s0_lokal_neu : (s0.lokal eintritt).pc = 0 ∧
      (s0.lokal eintritt).rueckgabe = none ∧ (s0.lokal eintritt).stopp = none := by
    simp only [s0, I.startzustand, E, p, pubInvariantFragment, Fragment.einheit,
      startdaten, Zustand.start, eintritt, startLeer, assignment0, Rahmen.start,
      ↓reduceIte, true_and, and_self]
  have s0_dispatch : (s0.kerne 0).laeuft = some eintritt := by
    simp only [s0, I.startzustand, E, p, pubInvariantFragment, Fragment.einheit,
      startdaten, Zustand.start, eintritt, startLeer, assignment0, ↓reduceIte]
  have head : E.system.kopf s0 eintritt = some .ende := by
    change kopf [.ende] s0 eintritt = some .ende
    rw [kopf_laufend s0_status s0_lokal_neu.2.1 s0_lokal_neu.2.2]
    rw [s0_lokal_neu.1]
    rfl
  let s1 : Zustand := Befehl.ende.nach eintritt s0
  let plan : Plan := Semantik.plan
  have ready : KannSchreiten hw 0 eintritt s0 := by
    refine ⟨0, ?_, s0_dispatch, s0_status⟩
    change (hw.angebot 0).core = some 0
    rfl
  have systemStep : E.system.ISchritt eintritt s0 () [plan] s1 := by
    refine ⟨.ende, head, ?_⟩
    change (Befehl.ende.form.ideal eintritt s0 () [plan] (Befehl.ende.form.nach eintritt s0 0))
    exact ⟨rfl, rfl⟩
  have execute : FuehrtSchrittAus E.einrichtung 0 eintritt s0 s1 plan ⟨[], []⟩ s1 := by
    have step := Befehl.vollzug E.einrichtung .ende 0 eintritt s0 (Or.inl rfl)
    rw [Befehl.plan_lokal_ruf .ende (Or.inl rfl) (s0.lokal eintritt) 0,
      Befehl.maschinennach_lokal_ruf .ende (Or.inl rfl)] at step
    exact step
  let event : SchrittWahl PUnit × SchrittSpur Zelle Int := (.kontext eintritt (), ⟨[], []⟩)
  have idealStep : I.Schritt E.einrichtung E.system E.katalog hw 0 s0 event s1 :=
    .kontext rfl ready systemStep execute
  obtain ⟨zeit, z0, zspur, z1⟩ := Sicherheit.schritt_erfuellbar idealStep
  have pause (t : Nat) (_state : Zustand)
      (_ : KeinSchritt (I.Schritt E.einrichtung E.system E.katalog hw) t _state) :
      ¬ AbsturzAngeboten E.katalog hw t := by
    simp only [AbsturzAngeboten, hw, Umgebung.referenzLauf, k, reduceCtorEq,
      and_false, not_false_eq_true]
  let run : I.Lauf E := ⟨start, h, hw, zeit.erlaubePausen pause, fun _ => none⟩
  have laeuft : I.Laeufe E run := by
    refine ⟨fair.hardware, fair.konform, zul, ?_, ?_, ?_, passt⟩
    · change zeit.zustand 0 = s0
      exact z0
    · exact zeit.erlaubePausen_maximal pause _ (fun _ => rfl)
    · intro t c marked
      cases marked
  let before : I.Schnitt E run := ⟨0, Or.inl rfl⟩
  let after : I.Schnitt E run := ⟨1, Or.inr ⟨0, event, by rfl, by
    change zeit.spur 0 = some event
    exact zspur⟩⟩
  refine ⟨p, platform, run, before, after, eintritt, .ende, [plan], ?_⟩
  refine ⟨laeuft, pubInvariantFragment_klauselnWahr platform, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [p, pubInvariantFragment] using
      (List.cons_ne_nil pubInvariantPredicate.gilt [])
  · rfl
  · change E.system.kopf (zeit.zustand 0) eintritt = some .ende
    simpa only [z0] using head
  · dsimp only [before, after]
    change E.system.ISchritt eintritt (zeit.zustand 0) () [plan] (zeit.zustand 1)
    simpa only [z0, z1] using systemStep
  · simp only [PublishesState]
    exact Or.inl trivial

end Gabbro.Core.Ast.InternalState
