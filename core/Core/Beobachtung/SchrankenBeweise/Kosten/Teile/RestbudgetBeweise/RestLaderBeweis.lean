module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestbudgetBeweise.RestLaderZeilen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Einstiege

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The state installed by a successful load is exactly the boot state. -/
private theorem laderStartZustand {P : Plattform} {u : UnitMitSchranken}
    {h : Umgebung} {ρ : Lauf (einheitMitSchranken P u)} {s : Zustand}
    (run : Laeufe (einheitMitSchranken P u) h ρ) (cut : ρ.zeit.zustand 0 = some s) :
    s = (I.startzustand (einheitMitSchranken P u) ρ.start).2 := by
  let p := fragment .unit u.baum
  exact (p.laden_start P (schrankenAusDeklaration u.deklaration) (run.anfang.symm.trans cut)).1

/-- Every context's boot frame is a fresh frame at its entry address. -/
private theorem laderStartRahmen {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {s : Zustand} {c : Kontext}
    (loaded : s = (I.startzustand (einheitMitSchranken P u) ρ.start).2) :
    (s.lokal c).pc = kostenEintrittsPc u.baum c ∧
      (s.lokal c).fortsetzungen = [] ∧ (s.lokal c).funktion = none ∧
      (s.lokal c).zaehler = (fun _ => none) ∧ (s.lokal c).stopp = none ∧
      (s.lokal c).rueckgabe = none := by
  rw [loaded]
  change ((startdaten (fragment .unit u.baum).eingang (fragment .unit u.baum).eintritte
    (ρ.start.assignment 0) P ρ.start.regions).lokal c).pc = _ ∧ _
  exact ⟨kostenEintrittsPc_startdaten u.baum (ρ.start.assignment 0) P ρ.start.regions c,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem decl_eintritte_none (d : Decl before after) (c : Kontext) :
    (decl d).eintritte c = none := by
  cases d <;> simp only [decl, functionCode, measurePrologue, asyncFunctionFragment,
    Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope,
    bracedBlock, block, stmt, variantArms, callCode, argsCode, expr,
    Option.none_or, Option.map_none]

private theorem unitBody_eintritte_none (body : UnitBody before after) (c : Kontext) :
    (unitBody body).eintritte c = none := by
  induction body with
  | done => rfl
  | step first rest ih =>
      simp only [unitBody, decl_eintritte_none, ih, Fragment.anhaengen,
        Option.none_or, Option.map_none]

/-- A unit's context entries are unset, so every boot frame starts at address zero. -/
private theorem kostenEintrittsPc_null (u : Ast.Unit) (c : Kontext) :
    kostenEintrittsPc u c = 0 := by
  by_cases same : c = eintritt
  · subst c
    simp only [kostenEintrittsPc, if_pos rfl]
  · simp only [kostenEintrittsPc, if_neg same, programm, Fragment.anhaengen,
      Fragment.einzel, Fragment.mitScope, unitBody_eintritte_none,
      Option.none_or, Option.map_none, Option.getD_none]

end Gabbro.Core.Beobachtung
