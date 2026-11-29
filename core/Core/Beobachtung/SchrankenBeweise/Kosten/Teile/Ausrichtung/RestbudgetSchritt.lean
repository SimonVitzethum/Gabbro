module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestortPositiv
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Katalog Maschine

/-- Recover the concrete profile and its owner from a successful budget lookup. -/
theorem kostenRestAmOrt_zerlegung {u : Ast.Unit} {depth pc : Nat}
    {name : Option Identifier} {counts : Nat → Option Nat} {value : Nat}
    (lookup : kostenRestAmOrt u depth pc name counts = some value) :
    ∃ rows place, unitRestProfil u depth = some rows ∧ rows[pc]? = some (some place) ∧
      place.name = name ∧ place.zeile.wert counts = value := by
  unfold kostenRestAmOrt at lookup
  obtain ⟨rows, profile, lookup⟩ := Option.bind_eq_some_iff.mp lookup
  obtain ⟨place, slot, lookup⟩ := Option.bind_eq_some_iff.mp lookup
  have row : rows[pc]? = some (some place) := by
    cases h : rows[pc]? with
    | none =>
      rw [h] at slot
      cases slot
    | some entry =>
      rw [h] at slot
      cases entry with
      | none => cases slot
      | some found =>
        cases slot
        rfl
  split at lookup
  · rename_i same
    refine ⟨rows, place, profile, row, ?_, Option.some.inj lookup⟩
    cases h : place.name <;> cases h' : name <;>
      simp only [h, h', Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at same
    · rfl
    · rw [Subtype.ext same]
  · cases lookup

/-- A defined budget for an active frame exposes its actual stack reservation
    and current row. This equivalence also assembles the successor budget. -/
theorem rahmenRestbudget_aktiv_iff {u : Ast.Unit} {r : Rahmen} {rest : Nat}
    (active : r.Aktiv) :
    rahmenRestbudget u r = some rest ↔
      ∃ depth saved current,
        gespeichertesRestbudget u r.fortsetzungen = some (depth, saved) ∧
        kostenRestAmOrt u depth r.pc r.funktion r.zaehler = some current ∧
        saved + current = rest := by
  have running : (r.stopp.isSome || r.rueckgabe.isSome) = false := by
    simp only [active.1, active.2, Option.isSome_none, Bool.false_or]
  rw [rahmenRestbudget, running, if_neg Bool.false_eq_true_eq_False]
  constructor
  · intro budget
    obtain ⟨⟨depth, saved⟩, stack, budget⟩ := Option.bind_eq_some_iff.mp budget
    obtain ⟨current, here, sum⟩ := Option.bind_eq_some_iff.mp budget
    exact ⟨depth, saved, current, stack, here, Option.some.inj sum⟩
  · rintro ⟨depth, saved, current, stack, here, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨(depth, saved), stack,
      Option.bind_eq_some_iff.mpr ⟨current, here, rfl⟩⟩

/-- A stopped or returned frame has no residual continuation. -/
theorem rahmenRestbudget_beendet {u : Ast.Unit} {r : Rahmen} (closed : ¬ r.Aktiv) :
    rahmenRestbudget u r = some 0 := by
  cases stopped : r.stopp with
  | some _ => simp only [rahmenRestbudget, stopped, Option.isSome_some, Bool.true_or, if_true]
  | none =>
    cases returned : r.rueckgabe with
    | some _ =>
      simp only [rahmenRestbudget, stopped, returned, Option.isSome_none, Option.isSome_some,
        Bool.false_or, if_true]
    | none => exact (closed ⟨stopped, returned⟩).elim

/-- Charge one instruction that stops, or keeps its saved continuations and
    decreases its live row. The test for a current row is on the actual depth
    supplied by the pre-state budget. -/
theorem rahmenRestbudget_lokalerSchritt {u : Ast.Unit} {r next : Rahmen} {rest : Nat}
    (active : r.Aktiv) (budget : rahmenRestbudget u r = some rest)
    (advance : next.Aktiv →
      next.fortsetzungen = r.fortsetzungen ∧
      ∀ depth saved current, gespeichertesRestbudget u r.fortsetzungen = some (depth, saved) →
        kostenRestAmOrt u depth r.pc r.funktion r.zaehler = some current →
        ∃ after, kostenRestAmOrt u depth next.pc next.funktion next.zaehler = some after ∧
          after + 1 ≤ current) :
    ∃ after, rahmenRestbudget u next = some after ∧ after + 1 ≤ rest := by
  obtain ⟨depth, saved, current, stack, here, sum⟩ := (rahmenRestbudget_aktiv_iff active).mp budget
  by_cases running : next.Aktiv
  · obtain ⟨same, step⟩ := advance running
    obtain ⟨after, row, pays⟩ := step depth saved current stack here
    exact ⟨saved + after, (rahmenRestbudget_aktiv_iff running).mpr
      ⟨depth, saved, after, same.symm ▸ stack, row, rfl⟩, by omega⟩
  · have pays := kostenRestAmOrt_ge_eins here
    exact ⟨0, rahmenRestbudget_beendet running, by omega⟩

/-- Lift a frame debit to a loaded tick. A refusal by the machine spends
    the current row and leaves no executable continuation. -/
theorem KostenEigentakt.restAbnahme_ausUebertrag
    {P : Plattform} {u : UnitMitSchranken} {ρ : Lauf (einheitMitSchranken P u)}
    {t : Nat} {c : Kontext} {s after : Zustand} {b : Befehl} {next : Rahmen}
    (tick : KostenEigentakt ρ t c s after b)
    (transfer : ∀ value, b.uebertrag (s.lokal c) s.regionLive value = next)
    (debit : (s.lokal c).Aktiv → ∀ rest,
      rahmenRestbudget u.baum (s.lokal c) = some rest →
      ∃ remaining, rahmenRestbudget u.baum next = some remaining ∧ remaining + 1 ≤ rest) :
    KostenRestAbnahme u.baum c s after := by
  intro rest budget
  change rahmenRestbudget u.baum (s.lokal c) = some rest at budget
  obtain ⟨_, seen⟩ := tick.spur
  obtain ⟨_, _, active, _⟩ := kostenRahmen_imTakt tick.erster tick.letzter seen
  change ∃ remaining, rahmenRestbudget u.baum (after.lokal c) = some remaining ∧
    remaining + 1 ≤ rest
  rcases kostenUebertrag_imTakt tick.erster tick.letzter seen tick.kopf transfer with closed | moved
  · exact rahmenRestbudget_lokalerSchritt active budget (fun live => (closed live).elim)
  · rw [moved]
    exact debit active rest budget

end Gabbro.Core.Beobachtung
