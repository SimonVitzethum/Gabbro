/-
  File:      core/Core/Ast/Semantik/Runtime/Klasse/Beweise/FrageLaeufe.lean
  Subject:   FRAGMENT RUNS HAVE NO OUTSIDE AUTHORITY: SOURCE QUESTIONS ARE ALWAYS REFUSED (MK-06).
             The loader's start booking (`startbuchung`) grants no handle right on the outside ledger
             (`buchung.aussengriff`), and no step of a fragment run extends that ledger: a form
             books at most an address or a holding, the protocol actions touch no booking, and the
             machine steps (answer, interrupt, IOMMU, crash) leave `aussengriff` alone — a crash
             resets the booking to the empty one. Therefore every reachable state of a fragment run
             has no outside authority at all (`FragmentOhneAussengriff`), so the granted branch of
             the question rule, which needs `s.fragenBefugt c q` and hence a handle right, can
             never be taken: every source question takes the refusal branch and its action is still.
             The run statement `fragment_aktion_still_lauf` (and its ideal twin) replaces the old
             `Befehl.impl_aktion_still` for fragments that may contain question instructions.
-/
module

public import Core.Ast.Semantik.Runtime.Regeln
public import Core.Maschine.Schritte.LaeufeCore
public import Core.Ast.Semantik.Runtime.Klasse.Zugriff
public import Core.Ast.Semantik.Runtime.Faden.Erhalt
public import Core.Ast.Semantik.Runtime.Atom.Quelle
public import Core.Ast.Semantik.Runtime.Speicherplan.Loader
public import Core.Ast.Semantik.Elaborierung
public import Core.Maschine.Schritte
public import Core.Maschine.Schritte.Iommu
public import Core.Maschine.Absturz

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog
open Gabbro.Core.Sicherheit (Buchung)

/-- A state whose ledger grants no outside handle right to any context. -/
def FragmentOhneAussengriff (p : Fragment) (platform : Plattform) (s : Zustand) : Prop :=
  ∀ c g r, ¬ s.buchung.aussengriff c g r

/-- A granted question needs a handle right on the outside ledger: its question names its handle,
    and the zugriffe of a question always contain that handle. -/
theorem fragenBefugt_braucht_aussengriff {s : Zustand} {c : Kontext} {q : Frage}
    (h : s.fragenBefugt c q) : s.buchung.aussengriff c q.handle q.operation.required := by
  dsimp [Zustand.fragenBefugt, Zustand.aussenBefugt] at h
  exact h.1 ⟨q.handle, q.operation.required⟩
    (by simp only [Frage.zugriffe, List.mem_cons, eq_self_iff_true, true_or])

/-- Without outside authority the question class cannot be granted. -/
theorem kein_aussengriff_keine_frage {s : Zustand}
    (kein : ∀ c g r, ¬ s.buchung.aussengriff c g r)
    {c : Kontext} {o : Operand} : ¬ Wirkungsklasse.befugt .frage o s c := by
  rintro ⟨q, hq, bef⟩
  exact kein c q.handle q.operation.required (fragenBefugt_braucht_aussengriff bef)

/-- The post-state of a form keeps the outside ledger: a transfer, a refusal, an access, a
    lifecycle step and a consume step each change at most frames, status or the `haelt` or
    `adresse` part of the booking, never `aussengriff`. -/
private theorem schrittform_aussen_gleich (F : Schrittform) (c : Kontext) (s : Zustand) (v : Int) :
    (F.nach c s v).buchung.aussengriff = s.buchung.aussengriff ∧
    (F.verweigert c s).buchung.aussengriff = s.buchung.aussengriff ∧
    (F.zugriffNach c s v).buchung.aussengriff = s.buchung.aussengriff ∧
    (F.faedenNach c s).buchung.aussengriff = s.buchung.aussengriff ∧
    (F.verbraucheNach c s).buchung.aussengriff = s.buchung.aussengriff := by
  have hnach : (F.nach c s v).buchung.aussengriff = s.buchung.aussengriff := by
    simp only [Schrittform.nach]
  have hver : (F.verweigert c s).buchung.aussengriff = s.buchung.aussengriff := by
    simp only [Schrittform.verweigert]
  have hzug : (F.zugriffNach c s v).buchung.aussengriff = s.buchung.aussengriff := by
    cases hk : F.klasse <;> simp only [hk, Schrittform.zugriffNach, Schrittform.buchungNach]
  have hfaed : (F.faedenNach c s).buchung.aussengriff = s.buchung.aussengriff := by
    cases hk : F.klasse with
    | starte => simp only [hk, Schrittform.faedenNach]
    | beende => simp only [hk, Schrittform.faedenNach]
    | verbinde =>
        cases hs : s.status (.faden (F.operand (s.lokal c)).faden.kind) with
        | beendet w => cases w <;> simp only [hk, hs, Schrittform.faedenNach]
        | ruht => simp only [hk, hs, Schrittform.faedenNach]
        | laeuft => simp only [hk, hs, Schrittform.faedenNach]
    | _ =>
        simp only [hk, Schrittform.faedenNach]
        exact hnach
  have hverb : (F.verbraucheNach c s).buchung.aussengriff = s.buchung.aussengriff := by
    exact congrArg (fun b : Buchung Zelle => b.aussengriff) (F.verbraucheNach_buchung c s)
  exact ⟨hnach, hver, hzug, hfaed, hverb⟩

/-- The post-state of an instruction step keeps the outside ledger. -/
theorem Befehl.impl_aussen_gleich (b : Befehl) {c : Kontext} {s : Zustand} {w : PUnit}
    {plan : Plan} {u : Zustand} (impl : b.impl c s w [plan] u) :
    u.buchung.aussengriff = s.buchung.aussengriff := by
  by_cases hp : b.Privat
  · obtain ⟨_, uEq⟩ := (b.impl_privat hp c s w [plan] u).1 impl
    subst u
    exact (schrittform_aussen_gleich b.form c s 0).1
  · cases b with
    | zugriff z =>
        change (Befehl.zugriff z).ideal c s w [plan] u at impl
        have step := (Zugriffsform.ideal_iff z c s w [plan] u).1 impl
        rcases step with ⟨_, _, refused⟩ | ⟨_, v, _, _, granted⟩
        · subst u
          exact (schrittform_aussen_gleich _ c s 0).2.1
        · subst u
          exact (schrittform_aussen_gleich _ c s v).2.2.1
    | faden f =>
        cases f <;> rcases impl with ⟨_, _, refused⟩ | ⟨_, _, granted⟩ <;> first
          | subst u; exact (schrittform_aussen_gleich _ c s 0).2.1
          | subst u; exact (schrittform_aussen_gleich _ c s 0).2.2.2.1
    | aussen form =>
        cases form with
        | frage ziel umgebung slot operation =>
            simp only [Befehl.impl, Befehl.form, Schrittform.impl, Schrittform.ideal,
              AussenfrageformKlasse, Schrittform.zugriffsschritt] at impl
            rcases impl with ⟨_, _, refused⟩ | ⟨_, v, _, _, granted⟩
            · subst u
              exact (schrittform_aussen_gleich _ c s 0).2.1
            · subst u
              exact (schrittform_aussen_gleich _ c s v).2.2.1
        | verbrauche ziel elsePc =>
            simp only [Befehl.impl, Befehl.form, Schrittform.impl, Schrittform.ideal,
              AussenfrageformKlasse] at impl
            obtain ⟨_, uEq⟩ := impl
            subst u
            exact (schrittform_aussen_gleich _ c s 0).2.2.2.2
    | _ =>
        exact absurd (Befehl.privat_von_kein_zugriff (fun _ eq => by cases eq)
          (fun _ eq => by cases eq) (fun _ eq => by cases eq)) hp

/-- A protocol step leaves the booking of the form state alone. -/
private theorem FuehrtAus.buchung_gleich {a : Aktion Nat PUnit} {sperren ereignisse}
    (h : FuehrtAus e t c s u a sperren ereignisse v) : v.buchung = u.buchung := by
  cases h <;> rfl

/-- A context step preserves the invariant: the form keeps the outside ledger and the protocol
    action touches no booking; the graph update is disjoint from the booking. -/
theorem kontextSchritt_ohne_aussengriff (p : Fragment) (platform : Plattform)
    {t : Nat} {c : Kontext} {s u : Zustand} {w : PUnit} {plan : Plan}
    {spur : SchrittSpur Zelle Int} {s' : Zustand}
    (regel : (p.einheit platform).system.ImplSchritt c s w [plan] u)
    (aus : FuehrtSchrittAus (p.einheit platform).einrichtung t c s u plan spur s')
    (kein : FragmentOhneAussengriff p platform s) : FragmentOhneAussengriff p platform s' := by
  obtain ⟨b, head, transfer⟩ := regel
  obtain ⟨_, _, _, v, aktion, _, s'Eq⟩ := aus
  have haussen : u.buchung.aussengriff = s.buchung.aussengriff :=
    Befehl.impl_aussen_gleich b (w := w) (c := c) (s := s) (plan := plan) (u := u) transfer
  intro c0 g r hg
  rw [s'Eq] at hg
  have hvu := FuehrtAus.buchung_gleich aktion
  rw [hvu, haussen] at hg
  exact kein c0 g r hg

/-- An answer touches only the answers and the history; the outside ledger is unchanged. -/
theorem antwortSchritt_ohne_aussengriff {p : Fragment} {platform : Plattform}
    {k : Katalog.Katalog} {run : HwLauf} {t : Nat} {a : AntwortEreignis}
    {s s' : Zustand} {spur : SchrittSpur Zelle Int}
    (h : AntwortSchritt (p.einheit platform).einrichtung k run t a s spur s')
    (kein : FragmentOhneAussengriff p platform s) : FragmentOhneAussengriff p platform s' := by
  obtain ⟨_, _, _, stateEq⟩ := h
  rw [stateEq]
  intro c g r hg
  exact kein c g r hg

/-- An interrupt entry changes only cores, status and deliveries; the outside ledger is unchanged. -/
theorem unterbrechungsSchritt_ohne_aussengriff {p : Fragment} {platform : Plattform}
    {run : HwLauf} {t : Nat} {id : Nat × Nat}
    {s s' : Zustand} {spur : SchrittSpur Zelle Int}
    (h : UnterbrechungsSchritt (p.einheit platform).einrichtung run t id s spur s')
    (kein : FragmentOhneAussengriff p platform s) : FragmentOhneAussengriff p platform s' := by
  obtain ⟨k, irq, c, nmi, _, _, _, _, _, folge, stateEq⟩ := h
  rw [stateEq]
  intro c0 g r hg
  simpa only [Zustellzustand, Zustandseintritt] using kein c0 g r hg

/-- An IOMMU step issues or completes a byte; it changes at most the graph, the pending bytes
    and the booked address, never the outside ledger. -/
theorem iommuSchritt_ohne_aussengriff {p : Fragment} {platform : Plattform}
    {k : Katalog.Katalog} {run : HwLauf} {t : Nat} {offer : IommuOffer} {read : Option UInt8}
    {s s' : Zustand} {spur : SchrittSpur Zelle Int}
    (h : IommuSchritt k run t offer read s spur s')
    (kein : FragmentOhneAussengriff p platform s) : FragmentOhneAussengriff p platform s' := by
  intro c g r hg
  have hb := IommuSchritt.buchung h
  rw [hb] at hg
  exact kein c g r hg

/-- A crash resets the booking to the empty one, so the invariant holds afresh. -/
theorem absturzSchritt_ohne_aussengriff {p : Fragment} {platform : Plattform}
    {k : Katalog.Katalog} {run : HwLauf} {t : Nat}
    {s s' : Zustand} {spur : SchrittSpur Zelle Int}
    (h : AbsturzSchritt (p.einheit platform).einrichtung.persistenzRegion
      (p.einheit platform).einrichtung.wiederanlauf k run t s spur s') :
    FragmentOhneAussengriff p platform s' := by
  obtain ⟨_, _, p, crash, rfl⟩ := h
  unfold FragmentOhneAussengriff
  intro c g r hg
  simpa [Zustand.wiederanlauf, Zustand.start, Buchung.leer] using hg

/-- The loader's start state grants no outside authority. -/
private theorem startzustand_ohne_aussengriff (p : Fragment) (platform : Plattform)
    (start : AussenStart) : FragmentOhneAussengriff p platform
      (I.startzustand (p.einheit platform) start).2 := by
  unfold FragmentOhneAussengriff
  intro c g r hg
  simpa [I.startzustand, Fragment.einheit, startbuchung, Beobachtung.handoffBooking,
    Buchung.leer] using hg

/-- Every reachable state of a hardware-core fragment run has no outside authority. The loader row
    is already a `HardwareCore` row, so no environment row is used. -/
theorem fragment_ohne_aussengriff_lauf_core (p : Fragment) (platform : Plattform) {h : Katalog.Umgebung}
    {ρ : Lauf (p.einheit platform)} (lauf : LaeufeCore (p.einheit platform) h ρ) :
    ∀ t s, ρ.zeit.zustand t = some s → FragmentOhneAussengriff p platform s := by
  intro t
  induction t with
  | zero =>
      intro s atS
      have geladen := (p.laden_start platform .leer ((LaeufeCore.anfang lauf).symm.trans atS)).1
      rw [geladen]
      exact startzustand_ohne_aussengriff p platform ρ.start
  | succ t ih =>
      intro s atS
      cases hbefore : ρ.zeit.zustand t with
      | none =>
          have takt := ρ.zeit.takt t
          rw [hbefore] at takt
          rw [atS] at takt
          cases takt with
          | schritt _ step => cases step
          | wartet _ gleich _ => cases gleich
      | some vor =>
          have takt := ρ.zeit.takt t
          rw [hbefore] at takt
          rw [atS] at takt
          cases takt with
          | wartet _ gleich _ =>
              exact ih s (hbefore.trans gleich.symm)
          | schritt _ step =>
              cases step with
              | schritt impl =>
                  cases impl with
                  | kontext _ _ regel aus =>
                      exact kontextSchritt_ohne_aussengriff p platform regel aus (ih vor hbefore)
                  | antwort _ h =>
                      exact antwortSchritt_ohne_aussengriff h (ih vor hbefore)
                  | interrupt _ h =>
                      exact unterbrechungsSchritt_ohne_aussengriff h (ih vor hbefore)
                  | absturz h =>
                      exact absturzSchritt_ohne_aussengriff h
                  | iommu h =>
                      exact iommuSchritt_ohne_aussengriff h (ih vor hbefore)

/-- Full runs inherit the hardware-core conclusion. -/
theorem fragment_ohne_aussengriff_lauf (p : Fragment) (platform : Plattform) {h : Katalog.Umgebung}
    {ρ : Lauf (p.einheit platform)} (lauf : Laeufe (p.einheit platform) h ρ) :
    ∀ t s, ρ.zeit.zustand t = some s → FragmentOhneAussengriff p platform s :=
  fragment_ohne_aussengriff_lauf_core p platform lauf.core

/-- Every reachable state of an ideal run of a fragment has no outside authority. -/
theorem fragment_ohne_aussengriff_ideal (p : Fragment) (platform : Plattform)
    {ρ : Maschine.I.Lauf (p.einheit platform)} (lauf : Maschine.I.Laeufe (p.einheit platform) ρ) :
    ∀ t, FragmentOhneAussengriff p platform (ρ.zeit.zustand t) := by
  intro t
  induction t with
  | zero =>
      rw [lauf.2.2.2.1]
      exact startzustand_ohne_aussengriff p platform ρ.start
  | succ t ih =>
      cases ρ.zeit.takt t with
      | wartet _ gleich _ =>
          rw [gleich]
          exact ih
      | schritt _ step =>
          cases step with
          | kontext _ _ regel aus =>
              exact kontextSchritt_ohne_aussengriff p platform regel aus ih
          | antwort _ h =>
              exact antwortSchritt_ohne_aussengriff h ih
          | interrupt _ h =>
              exact unterbrechungsSchritt_ohne_aussengriff h ih
          | absturz h =>
              exact absturzSchritt_ohne_aussengriff h
          | iommu h =>
              exact iommuSchritt_ohne_aussengriff h ih

/-- A step of a state without outside authority plans a still action: the question class can
    never be granted, so every question takes the refusal branch. -/
theorem fragment_aktion_still_ohne_aussengriff (p : Fragment) (platform : Plattform)
    {s : Zustand} (kein : FragmentOhneAussengriff p platform s)
    {c : Kontext} {w : PUnit} {plan : Plan} {u : Zustand}
    (impl : (p.einheit platform).system.ImplSchritt c s w [plan] u) :
    plan.aktion.Still := by
  obtain ⟨b, head, transfer⟩ := impl
  change b.impl c s w [plan] u at transfer
  by_cases hp : b.Privat
  · have same := (b.impl_privat hp c s w [plan] u).1 transfer
    rw [(List.cons.inj same.1).1]
    exact (b.privat_still_leer hp (s.lokal c)).1
  · cases b with
    | zugriff z =>
        have hintern := Zugriffsform.ideal_aktion_intern z transfer
        rw [hintern]
        trivial
    | faden f =>
        cases f <;> rcases transfer with ⟨_, same, _⟩ | ⟨_, same, _⟩ <;>
          (have e := (List.cons.inj same).1
           subst e
           trivial)
    | aussen form =>
        cases form with
        | frage ziel umgebung slot operation =>
            simp only [Befehl.impl, Befehl.form, Schrittform.impl, Schrittform.ideal,
              AussenfrageformKlasse, Schrittform.zugriffsschritt, Schrittform.plan,
              Wirkungsklasse.plan, Befehl.operand, Operand.fragePlan] at transfer
            rcases transfer with ⟨_, same, _⟩ | ⟨bef, _, _, same, _⟩
            · have e := (List.cons.inj same).1
              subst e
              trivial
            · exfalso
              exact kein_aussengriff_keine_frage kein (by
                change Wirkungsklasse.befugt .frage
                  (Befehl.operand (Befehl.aussen (.frage ziel umgebung slot operation)) (s.lokal c)) s c
                exact bef)
        | verbrauche ziel elsePc =>
            simp only [Befehl.impl, Befehl.form, Schrittform.impl, Schrittform.ideal,
              AussenfrageformKlasse] at transfer
            obtain ⟨same, _⟩ := transfer
            have e := (List.cons.inj same).1
            subst e
            simp only [Semantik.plan, Aktion.Still]
    | _ =>
        exact absurd (Befehl.privat_von_kein_zugriff (fun _ eq => by cases eq)
          (fun _ eq => by cases eq) (fun _ eq => by cases eq)) hp

/-- Every context step of a hardware-core fragment run plans a still action. -/
theorem fragment_aktion_still_lauf_core (p : Fragment) (platform : Plattform) {h : Katalog.Umgebung}
    {ρ : Lauf (p.einheit platform)} (lauf : LaeufeCore (p.einheit platform) h ρ) :
    ∀ t : Nat, ∀ c : Kontext, ∀ s : Zustand, ∀ w : PUnit, ∀ plan : Plan, ∀ u : Zustand,
      ρ.zeit.zustand t = some s →
      (p.einheit platform).system.ImplSchritt c s w [plan] u → plan.aktion.Still := by
  intro t c s w plan u atS impl
  exact fragment_aktion_still_ohne_aussengriff p platform
    (fragment_ohne_aussengriff_lauf_core p platform lauf t s atS) impl

/-- Full runs inherit the hardware-core conclusion. -/
theorem fragment_aktion_still_lauf (p : Fragment) (platform : Plattform) {h : Katalog.Umgebung}
    {ρ : Lauf (p.einheit platform)} (lauf : Laeufe (p.einheit platform) h ρ) :
    ∀ t : Nat, ∀ c : Kontext, ∀ s : Zustand, ∀ w : PUnit, ∀ plan : Plan, ∀ u : Zustand,
      ρ.zeit.zustand t = some s →
      (p.einheit platform).system.ImplSchritt c s w [plan] u → plan.aktion.Still :=
  fragment_aktion_still_lauf_core p platform lauf.core

/-- Every context step of an ideal run of a fragment plans a still action. -/
theorem fragment_aktion_still_ideal (p : Fragment) (platform : Plattform)
    {ρ : Maschine.I.Lauf (p.einheit platform)} (lauf : Maschine.I.Laeufe (p.einheit platform) ρ) :
    ∀ t : Nat, ∀ c : Kontext, ∀ s : Zustand, ∀ w : PUnit, ∀ plan : Plan, ∀ u : Zustand,
      ρ.zeit.zustand t = s →
      (p.einheit platform).system.ISchritt c s w [plan] u → plan.aktion.Still := by
  intro t c s w plan u hEq impl
  have himpl : (p.einheit platform).system.ImplSchritt c s w [plan] u := by
    exact impl
  exact fragment_aktion_still_ohne_aussengriff p platform (by
    rw [← hEq]
    exact fragment_ohne_aussengriff_ideal p platform lauf t) himpl

end Gabbro.Core.Ast.Semantik
