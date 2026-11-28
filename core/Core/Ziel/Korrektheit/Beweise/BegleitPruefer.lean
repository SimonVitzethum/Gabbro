/-
   File:      core/Core/Ziel/Korrektheit/Beweise/BegleitPruefer.lean
   Subject:   COMPANION LEMMAS for the pinned statements of `Core/Ziel/Korrektheit/Pruefer.lean`
              (checker correctness): for every `…Aussage` an `X.erfuellbar` (a checker satisfying
              the statement, with the decision premises realised) and an `X.nichtTrivial`
              (a non-accepted object or a degenerate checker violates the statement). No pinned
              statement is changed. The soundness companions use `staleEinheit`; the completeness
              companions use the frame-only source fragment and the existing clause and guard proofs.
-/
module

public import Core.Ziel.Korrektheit.Pruefer
public import Core.Ziel.Korrektheit.PrueferLokal
public import Core.Ziel.Korrektheit.PrueferWaechterBeweise
public import Core.Ziel.Korrektheit.Waechter.WaechterAbstrakt
public import Core.Ziel.Korrektheit.NichtAkzeptierteEinheit
public import Core.Annahme.Annahme
public import Core.Annahme.Quellbindung
public import Core.Beobachtung.Unentscheidbar.Modell

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core

/-- The guard verdict of the combined checker consumes the whole elaborated fragment. -/
theorem prueferKombiniert_pruefeWaechter (P : Katalog.Plattform) (t : Ast.Unit) :
    prueferKombiniert.pruefeWaechter P t =
      WaechterAnalyse.waechterPruefe (Ast.Semantik.fragment Ast.Category.unit t) := rfl

/-- The guard fragment of the combined checker unfolds to the named fragment. -/
theorem prueferKombiniert_fragmentWaechter (P : Katalog.Plattform) (t : Ast.Unit) :
    prueferKombiniert.fragmentWaechter P t =
      WaechterAnalyse.waechterFragmentCode
        (Ast.Semantik.fragment Ast.Category.unit t).code := rfl

/-- The degenerate checker used to show that non-triviality requires a refusal. -/
def prueferNimmtAlles : Pruefer where
  pruefeLokal := fun _ _ => true
  pruefeKlauseln := fun _ _ => true
  pruefeWaechter := fun _ _ => true
  fragmentLokal := fun _ _ => true
  fragmentKlauseln := fun _ _ => true
  fragmentWaechter := fun _ _ => true

/-- Acceptance is not universal: the stale-handle unit is refused. Feeds: `staleEinheit`,
    `stale_nicht_akzeptiert`. -/
theorem akzeptiertNichtTrivial :
    ∃ E : Maschine.Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit,
      ¬ Annahme.Akzeptiert E :=
  ⟨Annahme.staleEinheit, Annahme.stale_nicht_akzeptiert⟩

/-- The local component is refused for the same unit: its outside-validity conjunct fails. Feeds:
    `staleEinheit`, `stale_nicht_aussen_gueltig`. -/
theorem lokalNichtTrivial :
    ∃ E : Maschine.Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit, ¬ Annahme.Lokal E := by
  refine ⟨Annahme.staleEinheit, ?_⟩
  intro hLocal
  exact Annahme.stale_nicht_aussen_gueltig hLocal.2.2.1.2

/-! ### Soundness components -/

theorem PrueferLokalKorrektAussage.erfuellbar :
    ∃ C : Pruefer, PrueferLokalKorrektAussage C := by
  exact ⟨prueferKombiniert, prueferKombiniert_lokalKorrekt⟩

theorem PrueferLokalKorrektAussage.nichtTrivial :
    ∃ E : Maschine.Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit, ¬ Annahme.Lokal E :=
  lokalNichtTrivial

theorem PrueferKlauselnKorrektAussage.erfuellbar :
    ∃ C : Pruefer, PrueferKlauselnKorrektAussage C :=
  ⟨prueferKlauselnDecidierbar, prueferKlauselnKorrekt_fuerDecidierbar⟩

/-- Soundness over units with declared invariants is not vacuous in the other direction: the
    accept-everything checker violates it on the unit whose invariant is violated. -/
theorem PrueferKlauselnKorrektAussage.nichtTrivial :
    ∃ C : Pruefer, ¬ PrueferKlauselnKorrektAussage C := by
  refine ⟨prueferNimmtAlles, ?_⟩
  intro h
  have hacc : prueferNimmtAlles.pruefeKlauseln Katalog.Plattform.x86_64 verletzteInvariante
      = true := rfl
  exact verletzteInvariante_verletzt _ (h _ _ hacc)

theorem prueferKombiniert_korrekt : PrueferKorrektAussage prueferKombiniert := by
  apply pruefer_korrekt_aus_teilen
  · exact prueferKombiniert_lokalKorrekt
  · intro P u accepted
    exact prueferKlauselnKorrekt_fuerDecidierbar P u accepted
  · intro P t accepted
    exact prueferWaechterKorrekt P t accepted

theorem PrueferKorrektAussage.erfuellbar : ∃ C : Pruefer, PrueferKorrektAussage C :=
  ⟨prueferKombiniert, prueferKombiniert_korrekt⟩

theorem prueferKombiniert_quelle_korrekt (P : Katalog.Plattform) (t : Ast.Unit)
    (h : prueferKombiniert.pruefe P t = true) : Annahme.Quelle.Akzeptiert (einheitVon P t) :=
  (Annahme.Quelle.akzeptiert_elaboriert_iff P t).mpr (prueferKombiniert_korrekt P t h)

theorem PrueferKorrektAussage.nichtTrivial :
    ∃ E : Maschine.Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit,
      ¬ Annahme.Akzeptiert E :=
  akzeptiertNichtTrivial

/-! ### Completeness components -/

theorem PrueferLokalVollstaendigAussage.erfuellbar :
    ∃ C : Pruefer, PrueferLokalVollstaendigAussage C := by
  exact ⟨prueferKombiniert, prueferKombiniert_lokalVollstaendig⟩

theorem PrueferLokalVollstaendigAussage.nichtTrivial :
    ∃ E : Maschine.Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit,
      Annahme.Akzeptiert E :=
  Annahme.akzeptiert_erfuellbar

theorem PrueferKlauselnVollstaendigAussage.erfuellbar :
    ∃ C : Pruefer, PrueferKlauselnVollstaendigAussage C :=
  ⟨prueferKlauselnDecidierbar, prueferKlauselnVollstaendig_fuerDecidierbar⟩

theorem PrueferKlauselnVollstaendigAussage.nichtTrivial :
    ∃ E : Maschine.Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit,
      Annahme.Akzeptiert E :=
  Annahme.akzeptiert_erfuellbar

/-- The combined checker is complete where the local, clause and forward guard checks decide. -/
theorem prueferKombiniert_vollstaendigLinear (P : Katalog.Plattform) (t : Ast.Unit)
    (localFragment : prueferKombiniert.fragmentLokal P t = true)
    (clauseFragment : prueferKombiniert.fragmentKlauseln P ⟨t, []⟩ = true)
    (guardFragment : WaechterAnalyse.waechterLinearFragment (Ast.Semantik.fragment .unit t) = true)
    (accepted : Annahme.Akzeptiert (einheitVon P t)) :
    prueferKombiniert.pruefe P t = true := by
  obtain ⟨localRule, clauses, guards⟩ := accepted
  simp only [Pruefer.pruefe, Bool.and_eq_true]
  rw [einheitVon_mitInvarianten] at clauses
  exact ⟨⟨prueferKombiniert_lokalVollstaendig P t localFragment localRule,
    prueferKlauselnVollstaendig_fuerDecidierbar P ⟨t, []⟩ clauseFragment clauses⟩,
    prueferWaechterLinearVollstaendig P t guardFragment guards⟩

theorem prueferKombiniert_vollstaendigLinear_erfuellbar :
    ∃ P t, prueferKombiniert.fragmentLokal P t = true ∧
      prueferKombiniert.fragmentKlauseln P ⟨t, []⟩ = true ∧
      WaechterAnalyse.waechterLinearFragment (Ast.Semantik.fragment .unit t) = true ∧
      Annahme.Akzeptiert (einheitVon P t) :=
  ⟨.x86_64, trivialUnit, rfl, rfl, rfl, trivialUnit_akzeptiert .x86_64⟩

theorem PrueferVollstaendigAussage.nichtTrivial :
    ∃ E : Maschine.Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit,
      Annahme.Akzeptiert E :=
  Annahme.akzeptiert_erfuellbar

/-! ### Non-triviality of the checker itself -/

theorem PrueferNichtTrivialAussage.nichtTrivial :
    ∃ C : Pruefer, ¬ PrueferNichtTrivialAussage C := by
  refine ⟨prueferNimmtAlles, ?_⟩
  rintro ⟨_, ⟨_, _, _, refused, _⟩⟩
  change true = false at refused
  cases refused

/-- The combined checker is non-trivial in both directions: it accepts the empty
    unit and it refuses the witness unit of `NichtAkzeptierteEinheit`, whose
    elaboration is not accepted. -/
theorem prueferKombiniert_nichtTrivial : PrueferNichtTrivialAussage prueferKombiniert := by
  constructor
  · refine ⟨Katalog.Plattform.x86_64, trivialUnit, ?_⟩
    have hL : prueferKombiniert.pruefeLokal Katalog.Plattform.x86_64 trivialUnit = true := rfl
    have hK : prueferKombiniert.pruefeKlauseln
        Katalog.Plattform.x86_64 ⟨trivialUnit, []⟩ = true :=
      Ast.Semantik.pruefeEinheit_leer _
    have hW : prueferKombiniert.pruefeWaechter
        Katalog.Plattform.x86_64 trivialUnit = true := prueferWaechterDecidierbar_akzeptiertTrivial
    simp only [Pruefer.pruefe, hL, hK, hW]
    rfl
  · have hFL : prueferKombiniert.fragmentLokal
        Katalog.Plattform.x86_64 textIndexUnit = true := by
      show lokalPruefeCode textIndexCode = true
      rw [textIndexUnit_code]
      rfl
    have hFK : prueferKombiniert.fragmentKlauseln
        Katalog.Plattform.x86_64 ⟨textIndexUnit, []⟩ = true := by
      show (Ast.Semantik.programmMitInvarianten ⟨textIndexUnit, []⟩).code.all
        (Ast.Semantik.pruefeBefehlErhalt []) = true
      have hcode : (Ast.Semantik.programmMitInvarianten ⟨textIndexUnit, []⟩).code =
          textIndexCode := rfl
      rw [hcode, textIndexUnit_code]
      rfl
    have hFW : prueferKombiniert.fragmentWaechter
        Katalog.Plattform.x86_64 textIndexUnit = true := by
      rw [prueferKombiniert_fragmentWaechter]
      show WaechterAnalyse.waechterFragmentCode textIndexCode = true
      exact textIndexFragment
    have hPW : prueferKombiniert.pruefeWaechter
        Katalog.Plattform.x86_64 textIndexUnit = false := textIndexRefusiert
    refine ⟨Katalog.Plattform.x86_64, textIndexUnit, ?_, ?_, textIndexUnit_nicht_akzeptiert⟩
    · simp only [Pruefer.fragment, hFL, hFK, hFW]
      rfl
    · have hfalse : (prueferKombiniert.pruefeLokal Katalog.Plattform.x86_64 textIndexUnit &&
          prueferKombiniert.pruefeKlauseln Katalog.Plattform.x86_64 ⟨textIndexUnit, []⟩ &&
          prueferKombiniert.pruefeWaechter Katalog.Plattform.x86_64 textIndexUnit) =
          false := by
        rw [hPW, Bool.and_false]
      simpa only [Pruefer.pruefe] using hfalse

theorem PrueferNichtTrivialAussage.erfuellbar : ∃ C : Pruefer, PrueferNichtTrivialAussage C :=
  ⟨prueferKombiniert, prueferKombiniert_nichtTrivial⟩

/-- The combined completeness premises hold jointly, on every platform. -/
theorem prueferKombiniert_erfuellbar (P : Katalog.Plattform) :
    ∃ t, prueferKombiniert.fragment P t = true ∧ Annahme.Akzeptiert (einheitVon P t) :=
  ⟨trivialUnit, rfl, trivialUnit_akzeptiert P⟩

/-! ### The undecidable remainder -/

theorem PrueferRestUnentscheidbarAussage.erfuellbar :
    PrueferRestUnentscheidbarAussage := by
  intro s Q extensible nontrivial
  exact Beobachtung.Unentscheidbar.substrat_rice s Q extensible nontrivial

/-- Rice's premise is load-bearing: for every substrate the constant-true property is
    extensional but neither empty nor full on the simulation image fails. -/
theorem PrueferRestUnentscheidbarAussage.nichtTrivial :
    ∀ (s : Beobachtung.Unentscheidbar.SimulationsSubstrat),
      ∃ Q : List Ast.Semantik.Befehl → Prop,
        ¬ ((∃ c, Q (s.programm c)) ∧ (∃ c, ¬ Q (s.programm c))) := by
  intro s
  refine ⟨fun _ => True, ?_⟩
  rintro ⟨_, ⟨c, notTrue⟩⟩
  exact notTrue True.intro

end Gabbro.Core.Ziel.Korrektheit
