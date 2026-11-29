module

public import Core.Beobachtung.SchrankenBeweise.Bindung
public import Core.Verfeinerung.Formen.Abdeckung

public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Ast.Semantik

/-- Acceptance discharges the guard at a real implementation head. The run
    match uses the same states through pauses, outside answers and crashes. -/
theorem kostenLauf_waechter {P : Plattform} {u : UnitMitSchranken}
    {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)}
    (accepted : Akzeptiert (einheitMitSchranken P u))
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    {t : Nat} {s : Zustand} {c : Kontext} {b : Befehl} {g : Bedarf}
    (loaded : ρ.zeit.zustand t = some s)
    (head : kopf (programm u.baum).code s c = some b)
    (guard : b.guard (s.lokal c) = some g) :
    waechterBedarf g.1 g.2 := by
  let p := fragment .unit u.baum
  let bounds := schrankenAusDeklaration u.deklaration
  have obligations := (p.simBasis P bounds).mit_formen (sim_formen p P bounds)
  obtain ⟨η, valid, matched, _, _⟩ :=
    I.laufabgleich obligations.abgleich run run.start_erlaubt
  obtain ⟨state, atTick, related⟩ := matched.zustand t
  have stateEq : state = s := Option.some.inj (atTick.symm.trans loaded)
  have exactState : s = η.zeit.zustand t := by
    subst state
    have locals : s.lokal = (η.zeit.zustand t).lokal := related.2
    have shared : { s with lokal := (η.zeit.zustand t).lokal } = η.zeit.zustand t := related.1
    rw [← locals] at shared
    exact shared
  obtain ⟨cut, _, atCut⟩ := η.zeit.schnitt_deckt t
  have same : η.zeit.zustand cut.val = s := atCut.trans exactState.symm
  cases g with
  | mk op args =>
    apply accepted.2.2.1 η valid cut op args
    change ∃ c' b', kopf (programm u.baum).code (η.zeit.zustand cut.val) c' = some b' ∧
      b'.guard ((η.zeit.zustand cut.val).lokal c') = some ⟨op, args⟩
    rw [same]
    exact ⟨c, b, head, guard⟩

end Gabbro.Core.Beobachtung
