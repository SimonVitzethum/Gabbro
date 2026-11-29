module

public import Core.Beobachtung.SchrankenBeweise.Bindung
public import Core.Verfeinerung.Formen.Abdeckung
public import Core.Ast.Semantik.Runtime.Walk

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

namespace Gabbro.Core.Ast.Semantik

open Annahme

/-- A finite frame evaluation carrying the guard checks at the instructions
    it actually takes. A checked machine head can supply each check. -/
inductive Rahmen.BewachterLauf (code : List Befehl) : Rahmen → Rahmen → Prop where
  | ende : BewachterLauf code r r
  | weiter :
      Rahmen.Schritt code r next →
      (∀ b, code[r.pc]? = some b → ∀ g : Bedarf,
        b.guard r = some g → waechterBedarf g.1 g.2) →
      BewachterLauf code next last → BewachterLauf code r last

private theorem Rahmen.Lauf.ersterSchritt (walk : Rahmen.Lauf code start finish) :
    start = finish ∨ ∃ next, Rahmen.Schritt code start next ∧ Rahmen.Lauf code next finish := by
  induction walk with
  | start => exact .inl rfl
  | schritt _ step ih =>
    rcases ih with same | ⟨next, first, rest⟩
    · cases same
      exact .inr ⟨_, step, .start⟩
    · exact .inr ⟨next, first, rest.schritt step⟩

private theorem Rahmen.Schritt.eindeutig (left : Rahmen.Schritt code start a)
    (right : Rahmen.Schritt code start b) : a = b := by
  obtain ⟨i, _, _, lookup, rfl⟩ := left
  obtain ⟨j, _, _, lookup', rfl⟩ := right
  cases Option.some.inj (lookup.symm.trans lookup')
  rfl

/-- If an observed evaluation reaches the end of the allowed prefix, every
    frame evaluation in that prefix follows its checked steps. -/
theorem Rahmen.BewachterLauf.waechter
    (observed : Rahmen.BewachterLauf code start last) (endOfPrefix : code[last.pc]? = none) :
    start.WaechterHalten code := by
  induction observed with
  | ende =>
    intro reached walk _ _ b lookup _ _
    rcases walk.ersterSchritt with same | ⟨_, step, _⟩
    · rw [← same, endOfPrefix] at lookup
      cases lookup
    · obtain ⟨_, _, _, head, _⟩ := step
      rw [endOfPrefix] at head
      cases head
  | weiter step checked _ ih =>
    intro reached walk live active b lookup g guard
    rcases walk.ersterSchritt with same | ⟨other, first, rest⟩
    · cases same
      exact checked b lookup g guard
    · obtain rfl := step.eindeutig first
      exact ih reached rest live active b lookup g guard

end Gabbro.Core.Ast.Semantik

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Ast.Semantik

/-- An executed source slice can collect the required frame guards at its
    loaded cuts. The caller supplies the equality between the pure frame
    transfer and the actual step, as well as the slice's end. -/
theorem kostenLauf_bewachterSchritt {P : Plattform} {u : UnitMitSchranken}
    {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)}
    (accepted : Akzeptiert (einheitMitSchranken P u))
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    {t : Nat} {s : Zustand} {c : Kontext} {prefix suffix : List Befehl}
    {next last : Rahmen}
    (loaded : ρ.zeit.zustand t = some s)
    (code : (programm u.baum).code = prefix ++ suffix)
    (status : s.status c = .laeuft)
    (step : Rahmen.Schritt prefix (s.lokal c) next)
    (rest : Rahmen.BewachterLauf prefix next last) :
    Rahmen.BewachterLauf prefix (s.lokal c) last := by
  refine .weiter step ?_ rest
  intro b lookup g guard
  obtain ⟨_, stopped, returned, _, _⟩ := step
  have inside := (List.getElem?_eq_some_iff.mp lookup).1
  have head : kopf (programm u.baum).code s c = some b := by
    simp only [kopf, code, status, stopped, returned, Option.isNone_none, if_true,
      List.getElem?_append_left inside, lookup]
  exact kostenLauf_waechter accepted run loaded head guard

end Gabbro.Core.Beobachtung
