module

public import Core.Beobachtung.SchrankenBeweise.Bindung
public import Core.Verfeinerung.Formen.Abdeckung
public import Core.Ast.Semantik.Runtime.Walk
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt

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

theorem Rahmen.BewachterLauf.anhaengen (pre : Rahmen.BewachterLauf code first middle)
    (post : Rahmen.BewachterLauf code middle last) : Rahmen.BewachterLauf code first last := by
  revert post
  induction pre with
  | ende => exact fun post => post
  | weiter step checked _ ih => exact fun post => .weiter step checked (ih post)

private theorem Rahmen.Lauf.ersterSchritt {code : List Befehl} {first finish : Rahmen}
    (walk : Rahmen.Lauf code first finish) :
    first = finish ∨ ∃ next, Rahmen.Schritt code first next ∧ Rahmen.Lauf code next finish := by
  induction walk with
  | start => exact .inl rfl
  | schritt _ step ih =>
    rcases ih with same | ⟨next, first, rest⟩
    · cases same
      exact .inr ⟨_, step, .start⟩
    · exact .inr ⟨next, first, rest.schritt step⟩

private theorem Rahmen.Schritt.eindeutig {code : List Befehl} {first a b : Rahmen}
    (left : Rahmen.Schritt code first a) (right : Rahmen.Schritt code first b) : a = b := by
  obtain ⟨i, _, _, lookup, rfl⟩ := left
  obtain ⟨j, _, _, lookup', rfl⟩ := right
  cases Option.some.inj (lookup.symm.trans lookup')
  rfl

/-- If an observed evaluation reaches the end of the allowed prefix, every
    frame evaluation in that prefix follows its checked steps. -/
theorem Rahmen.BewachterLauf.waechter
    {code : List Befehl} {first last : Rahmen}
    (observed : Rahmen.BewachterLauf code first last) (endOfPrefix : code[last.pc]? = none) :
    first.WaechterHalten code := by
  revert endOfPrefix
  induction observed with
  | ende =>
    intro endOfPrefix reached walk _ _ b lookup _ _
    rcases walk.ersterSchritt with same | ⟨_, step, _⟩
    · rw [← same, endOfPrefix] at lookup
      cases lookup
    · obtain ⟨_, _, _, head, _⟩ := step
      rw [endOfPrefix] at head
      cases head
  | weiter step checked _ ih =>
    intro endOfPrefix reached walk live active b lookup g guard
    rcases walk.ersterSchritt with same | ⟨other, first, rest⟩
    · cases same
      exact checked b lookup g guard
    · obtain rfl := step.eindeutig first
      exact ih endOfPrefix reached rest live active b lookup g guard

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
    {t : Nat} {s : Zustand} {c : Kontext} {prefixCode suffix : List Befehl}
    {next last : Rahmen}
    (loaded : ρ.zeit.zustand t = some s)
    (code : (programm u.baum).code = prefixCode ++ suffix)
    (status : s.status c = .laeuft)
    (step : Rahmen.Schritt prefixCode (s.lokal c) next)
    (rest : Rahmen.BewachterLauf prefixCode next last) :
    Rahmen.BewachterLauf prefixCode (s.lokal c) last := by
  refine .weiter step ?_ rest
  intro b lookup g guard
  obtain ⟨_, stopped, returned, _, _⟩ := step
  have inside := (List.getElem?_eq_some_iff.mp lookup).1
  have head : kopf (programm u.baum).code s c = some b := by
    simp only [kopf, code, status, stopped, returned, Option.isNone_none, if_true,
      List.getElem?_append_left inside, lookup]
  exact kostenLauf_waechter accepted run loaded head guard


private theorem kostenStatus_imTakt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {s : Zustand} {c : Kontext}
    {spurv : SchrittSpur Zelle Int}
    (loaded : ρ.zeit.zustand t = some s) (tick : ρ.zeit.spur t = some (.kontext c (), spurv)) :
    s.status c = .laeuft := by
  have step := ρ.zeit.takt t
  rw [loaded, tick] at step
  generalize ρ.zeit.zustand (t + 1) = after at step
  cases step with
  | wartet mark _ _ => cases mark
  | schritt mark step =>
    cases step with
    | schritt step =>
      cases step with
      | kontext _ ready _ _ =>
        cases mark
        obtain ⟨_, _, _, live⟩ := ready
        exact live
      | antwort _ _ | interrupt _ _ | absturz _ | iommu _ => cases mark

/-- The expression prefix guards follow from the same actual walk used to
    identify the operand. The window can start in any crash epoch. -/
theorem FensterOhneAbsturzAussage.rahmenWaechter {P : Plattform} {u : UnitMitSchranken}
    {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)}
    (accepted : Akzeptiert (einheitMitSchranken P u))
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    {a b : Nat} {c : Kontext} {start : Zustand} {prefixCode suffix : List Befehl}
    (window : FensterOhneAbsturzAussage P u ρ a b)
    (loaded : ρ.zeit.zustand a = some start)
    (code : (programm u.baum).code = prefixCode ++ suffix)
    (localStep : ∀ t, a ≤ t → t < b → ∀ {s : Zustand} {spurv instruction},
      ρ.zeit.zustand t = some s → ρ.zeit.spur t = some (.kontext c (), spurv) →
      (programm u.baum).code[(s.lokal c).pc]? = some instruction →
      (s.lokal c).pc < prefixCode.length ∧
        ∀ value, instruction.uebertrag (s.lokal c) s.regionLive value = instruction.auswerten (s.lokal c))
    {n : Nat} (upper : a + n ≤ b) {out : Zustand}
    (last : ρ.zeit.zustand (a + n) = some out) (active : (out.lokal c).Aktiv)
    (endOfPrefix : prefixCode[(out.lokal c).pc]? = none) :
    (start.lokal c).WaechterHalten prefixCode := by
  apply Rahmen.BewachterLauf.waechter _ endOfPrefix
  refine window.rahmenLauf_induktion loaded code localStep
    (Evidence := Rahmen.BewachterLauf prefixCode (start.lokal c)) .ende ?_ upper last active
  intro t s next spurv atCut tick step previous
  exact previous.anhaengen
    (kostenLauf_bewachterSchritt accepted run atCut code (kostenStatus_imTakt atCut tick) step .ende)

end Gabbro.Core.Beobachtung
