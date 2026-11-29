module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupplyF
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.SprungBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The static input still required at a loop test: every depth of a unit's
    profile supplies the test row, its body successor and its exit row. -/
def SchleifenTestSupplyAussage : Prop :=
  ∀ (u : Ast.Unit) (depth : Nat) {rows : List (Option KostenRestOrt)},
    unitRestProfil u depth = some rows →
      LoopTestSupplyF 0 (programm u).code (fun i => rows[i]?.join)

private theorem aligned_test {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t skip : Nat} {c : Kontext}
    {s after : Zustand} {b : Befehl}
    (supply : SchleifenTestSupplyAussage)
    (tick : KostenEigentakt ρ t c s after b)
    (art : kostenTaktart b = .schleifenTest)
    (skipEq : kostenTestWeite b = skip) :
    let r := s.lokal c
    ∀ depth current,
      kostenRestAmOrt u.baum depth r.pc r.funktion r.zaehler = some current →
      ∃ (testRow bodyRow exitRow : KostenRestZeile) (cycle : Nat) (outer : List (Nat × Nat)),
        testRow.paesse = (r.pc, cycle) :: outer ∧
        bodyRow.paesse = testRow.paesse ∧ bodyRow.fest + 1 ≤ testRow.fest + cycle ∧
        exitRow.paesse = outer ∧ exitRow.fest + 1 ≤ testRow.fest ∧
        testRow.wert r.zaehler = current ∧
        (∀ counts, kostenRestAmOrt u.baum depth (r.pc + 1) r.funktion counts =
          some (bodyRow.wert counts)) ∧
        (∀ counts, kostenRestAmOrt u.baum depth (r.pc + skip) r.funktion counts =
          some (exitRow.wert counts)) := by
  intro r depth current here
  obtain ⟨rows, place, profile, slot, owner, value⟩ := kostenRestAmOrt_zeilenform here
  obtain ⟨bodyRow, exitRow, cycle, outer, shape, bodyShape, bodyTicks, exitShape,
    exitTicks, atBody, atExit⟩ :=
    (supply u.baum depth profile) (s.lokal c).pc b tick.kopf art place (by
      change rows[r.pc]?.join = some place
      rw [slot]
      rfl)
  refine ⟨place.zeile, bodyRow, exitRow, cycle, outer, by simpa only [Nat.zero_add] using shape,
    bodyShape, bodyTicks, exitShape, exitTicks, value, ?_, ?_⟩
  · intro counts
    unfold kostenRestAmOrt
    simp only [profile, Option.bind_eq_bind, Option.bind_some]
    have atBody' : rows[r.pc + 1]?.join = some ⟨place.name, bodyRow⟩ := by
      simpa only [r] using atBody
    rw [atBody']
    simp only [Option.bind_some]
    rw [if_pos owner]
  · intro counts
    unfold kostenRestAmOrt
    simp only [profile, Option.bind_eq_bind, Option.bind_some]
    have atExit' : rows[r.pc + skip]?.join = some ⟨place.name, exitRow⟩ := by
      simpa only [r, skipEq] using atExit
    rw [atExit']
    simp only [Option.bind_some]
    rw [if_pos owner]

/-- With the static supply in hand, the test tick discharges its pinned
    residual-budget obligation. -/
theorem kostenRestSchleifenTest_ausSupply (supply : SchleifenTestSupplyAussage) :
    KostenRestSchleifenTestAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered installed art
  rcases (kostenTaktart_schleifenTest_iff b).mp art with
    ⟨src, skip, handler, rfl⟩ | ⟨skip, handler, rfl⟩
  · apply kostenRestSchleifenTest_imTakt tick
    · exact Or.inl ⟨src, handler, rfl⟩
    · exact aligned_test (P := P) (u := u) (ρ := ρ) (t := t) (skip := skip)
        (c := c) (s := s) (b := .whileTest src skip handler) supply tick
        (by simp only [kostenTaktart]) (by simp only [kostenTestWeite])
  · apply kostenRestSchleifenTest_imTakt tick
    · exact Or.inr ⟨handler, rfl⟩
    · exact aligned_test (P := P) (u := u) (ρ := ρ) (t := t) (skip := skip)
        (c := c) (s := s) (b := .forTest skip handler) supply tick
        (by simp only [kostenTaktart]) (by simp only [kostenTestWeite])

end Gabbro.Core.Beobachtung
