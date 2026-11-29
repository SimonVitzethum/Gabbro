module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.KostenRestSeq
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBandNamedRelease

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The one-tick debit for every sequential instruction whose unit profile is a
    named band. The band is the only static input still required here; lifting
    it from `unitRestProfil` is the open step. -/
theorem kostenRestAbnahme_seqBandNamed {u : Ast.Unit} {c : Kontext} {s after : Zustand}
    {rest : Nat} {b : Befehl}
    (band : ∀ (depth : Nat) {rows : List (Option KostenRestOrt)},
      unitRestProfil u depth = some rows → SeqBandNamed (programm u).code rows)
    (outcome : ¬ (after.lokal c).Aktiv ∨
      ((after.lokal c).Aktiv ∧ (after.lokal c).pc = (s.lokal c).pc + 1 ∧
       (after.lokal c).fortsetzungen = (s.lokal c).fortsetzungen ∧
       (after.lokal c).funktion = (s.lokal c).funktion ∧
       (after.lokal c).zaehler = (s.lokal c).zaehler))
    (active : (s.lokal c).Aktiv)
    (budget : zustandRestbudget u c s = some rest)
    (head : (programm u).code[(s.lokal c).pc]? = some b)
    (sequential : sequentialArt b)
    (pcBound : (s.lokal c).pc + 1 < (programm u).code.length) :
    ∃ next, zustandRestbudget u c after = some next ∧ next + 1 ≤ rest := by
  apply kostenRestAbnahme_seqMitFolger outcome active budget head sequential pcBound
  intro depth pc name counts current here head' seq bound'
  have rowsDefined : ∃ rows, unitRestProfil u depth = some rows := by
    unfold kostenRestAmOrt at here
    cases profile : unitRestProfil u depth with
    | none =>
        simp only [profile, Option.bind_none] at here
        cases here
    | some rows => exact ⟨rows, rfl⟩
  obtain ⟨rows, profile⟩ := rowsDefined
  exact seqBandNamed_release profile (band depth profile) here head' seq bound'

end Gabbro.Core.Beobachtung
