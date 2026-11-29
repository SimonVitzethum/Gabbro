module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.EintritteLeer
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RestLaderZeilen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.KostenRestLaderBeweis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem neustart_lokal_gleich {P : Plattform} {u : UnitMitSchranken}
    {h : Umgebung} {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {s : Zustand}
    (segment : EintrittSegmentAussage P u ρ a b) (positive : 0 < a)
    (cut : ρ.zeit.zustand a = some s) (c : Kontext) :
    s.lokal c = s.lokal eintritt := by
  obtain ⟨spurv, crash⟩ := segment.2.2.resolve_left (Nat.ne_of_gt positive)
  have nextTime : a - 1 + 1 = a := by omega
  have nextCut : ρ.zeit.zustand (a - 1 + 1) = some s := by rw [nextTime]; exact cut
  have step := ρ.zeit.takt (a - 1)
  rw [nextCut, crash] at step
  generalize previous : ρ.zeit.zustand (a - 1) = before at step
  cases step with
  | wartet label _ _ => cases label
  | schritt label step =>
    cases step with
    | schritt step =>
      cases step with
      | absturz reset =>
        cases label
        obtain ⟨_, _, p, _, stateEq⟩ := reset
        rw [stateEq]
        unfold Zustand.wiederanlauf
        dsimp only [Zustand.start]
        unfold einheitMitSchranken Gabbro.Core.Ast.Semantik.elaborieren
          Gabbro.Core.Ast.Semantik.Fragment.einheit
          Gabbro.Core.Ast.Semantik.einrichtung Gabbro.Core.Ast.Semantik.startdaten
        rw [show (fragment .unit u.baum).eintritte = (programm u.baum).eintritte from rfl]
        by_cases same : c = eintritt
        · subst c
          simp only [programm_eintritte_none u.baum eintritt, Option.getD_none, if_true]
        · simp only [programm_eintritte_none u.baum c, programm_eintritte_none u.baum eintritt,
            Option.getD_none, same, if_false, if_true]
      | kontext _ _ _ _ | antwort _ _ | interrupt _ _ | iommu _ => cases label

private theorem neustartRahmenFelder {P : Plattform} {u : UnitMitSchranken}
    {h : Umgebung} {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {s : Zustand}
    (segment : EintrittSegmentAussage P u ρ a b) (positive : 0 < a)
    (run : Laeufe (einheitMitSchranken P u) h ρ) (cut : ρ.zeit.zustand a = some s)
    (c : Kontext) :
    (s.lokal c).pc = 0 ∧ (s.lokal c).fortsetzungen = [] ∧
      (s.lokal c).funktion = none ∧ (s.lokal c).zaehler = (fun _ => none) ∧
      (s.lokal c).stopp = none ∧ (s.lokal c).rueckgabe = none := by
  obtain ⟨platform, regions, frame⟩ := segment.startRahmen run cut
  rw [neustart_lokal_gleich segment positive cut c, frame]
  dsimp only [Rahmen.start]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem laderTabelleLokal {u : Ast.Unit} {derived : KostenTabelle} {entry : Nat}
    (computed : kostenEbene u (kostenTiefe u) = some derived)
    (start : schaetzeEintritt derived u = some entry) :
    ∃ main, derived.lookup mainName = some main ∧
      entry = summeDeklarationen u.2 + befehlKosten (.starte mainName) + main +
        befehlKosten .ende := by
  unfold schaetzeEintritt at start
  obtain ⟨main, found, valEq⟩ := Option.bind_eq_some_iff.mp start
  exact ⟨main, found, (Option.some.inj valEq).symm⟩

theorem kostenRestNeustart_alle {P : Plattform} {u : UnitMitSchranken} {tab : KostenTabelle}
    {z : Wirkungsklasse → KlassenKostenzeile} {E : Nat}
    (accepted : EndlichAkzeptiertAussage P u tab z)
    (estimate : schaetzeEinheit z tab u.baum = some E)
    {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)}
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    {a b : Nat} {s : Zustand} (segment : EintrittSegmentAussage P u ρ a b)
    (positive : 0 < a) (cut : ρ.zeit.zustand a = some s) (c : Kontext) :
    KostenRestInvariant u.baum c s E 0 := by
  obtain ⟨derived, entry, computed, start, bound⟩ := kostenEbene_ausEstimate estimate
  obtain ⟨main, found, entryEq⟩ := laderTabelleLokal computed start
  obtain ⟨rows, profile⟩ := unitRestProfil_erfolg computed found
  obtain ⟨v, definedV⟩ := kostenRestAmOrt_null_definiert (u := u.baum) profile
  obtain ⟨pc, stack, funkt, counts, stopped, returned⟩ :=
    neustartRahmenFelder segment positive run cut c
  unfold KostenRestInvariant
  rw [zustandRestbudget, rahmenRestbudget]
  rw [pc, stack, funkt, counts, stopped, returned]
  simp only [Option.isSome_none, Bool.false_or, Bool.false_eq_true, if_false,
    gespeichertesRestbudget, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
    Option.join, Option.pure_def, id_eq, Nat.zero_add]
  rw [definedV]
  simp only [Option.bind_some]
  refine ⟨v, rfl, ?_⟩
  have rowBound := kostenRestAmOrt_null_le_eintritt (u := u.baum) (depth := kostenTiefe u.baum)
    (table := derived) (main := main) computed found (counts := fun _ => none) (v := v)
  rw [entryEq] at bound
  exact (rowBound definedV).trans bound

theorem kostenRestNeustart : KostenRestNeustartAussage := by
  intro P u tab z E accepted estimate h ρ run a b s c segment positive cut
  exact kostenRestNeustart_alle accepted estimate run segment positive cut c

end Gabbro.Core.Beobachtung
