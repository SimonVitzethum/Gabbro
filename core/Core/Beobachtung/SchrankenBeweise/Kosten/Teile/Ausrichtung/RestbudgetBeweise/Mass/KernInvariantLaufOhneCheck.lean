/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/KernInvariantLaufOhneCheck.lean
  Subject:   The kernel and function-provenance invariant holds at every cut of an
             admitted run without a call-check premise: source-shaped static call
             arguments replace the checker's call resolution. No definition, model
             or pinned statement changes.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KernInvariantRufe
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.ProgramCallsClean

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private def KernHerkunft (u : Ast.Unit) (r : Rahmen) : Prop :=
  KernInvariante u r ∧ FunktionenHerkunft u r

private theorem kernHerkunftStart (u : Ast.Unit) (scope : Scope) (pc : Nat)
    (platform : Plattform) (regions : List Strecke) (kanaele : Endpunkt → Nat → Option Handle) :
    KernHerkunft u { Rahmen.start scope with
      pc := pc, platform := platform, arrivalRegions := regions, kanaele := kanaele } := by
  constructor
  · constructor
    · intro name named
      change none = some name at named
      cases named
    · intro k mem
      change k ∈ ([] : List Fortsetzung) at mem
      cases mem
  · intro f mem
    change f ∈ ([] : List Funktion) at mem
    cases mem

private theorem mitFunktionen {u : Ast.Unit} {r r' : Rahmen}
    (herkunft : FunktionenHerkunft u r) (eq : r'.funktionen = r.funktionen) :
    FunktionenHerkunft u r' := by
  intro f mem
  exact herkunft f (eq ▸ mem)

private theorem eintrittFunktionen {r entry : Rahmen} {types : List (Ty .value)}
    (prepared : r.eintrittArgumente types = some entry) : entry.funktionen = r.funktionen := by
  unfold Rahmen.eintrittArgumente at prepared
  by_cases empty : types = []
  · simp only [empty, if_true] at prepared
    cases prepared
    rfl
  · simp only [empty, if_false] at prepared
    by_cases fits : types.all (fun ty => ty == Ty.ownedRegion) &&
        types.length ≤ r.arrivalRegions.length
    · simp only [fits, if_true] at prepared
      cases prepared
      rfl
    · simp only [fits, if_false] at prepared
      cases prepared

private theorem rufFunktionen (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).funktionen = r.funktionen := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen]
    repeat' first | rfl | split

private theorem zugriffFunktionen (z : Zugriffsform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter]
  all_goals
    repeat' first | rfl | split

private theorem fadenFunktionen (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter]
  all_goals
    repeat' first | rfl | split

private theorem transferLokal {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) (b : Befehl) (live : Nat → Bool) (v : Int)
    (headAt : (programm u).code[r.pc]? = some b) :
    FunktionenHerkunft u (b.uebertrag r live v) := by
  cases b with
  | definiere name ps res globals skip m calls eff =>
      intro f mem
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run] at mem
      cases mem with
      | head => exact ⟨r.pc, skip, headAt, rfl⟩
      | tail _ mem => exact herkunft f mem
  | zugriff z => exact mitFunktionen herkunft (by simp only [Befehl.uebertrag, zugriffFunktionen])
  | faden z => exact mitFunktionen herkunft (by simp only [Befehl.uebertrag, fadenFunktionen])
  | rufe name args bind =>
      exact mitFunktionen herkunft (by simp only [Befehl.uebertrag, Befehl.auswerten, rufFunktionen])
  | starte name =>
      apply mitFunktionen herkunft
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run]
      have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
      simp only [pureRahmen]
      repeat' first | rfl | split
      all_goals
        first
        | rfl
        | (rw [rufFunktionen]; exact eintrittFunktionen (by assumption))
  | _ =>
      apply mitFunktionen herkunft
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run, Rahmen.schreibe,
        Rahmen.weiter, Rahmen.bindeGelesen, Rahmen.halt, Rahmen.pass, Rahmen.rueckkehr,
        Rahmen.setzeMass, Rahmen.bindeRegion]
      repeat' first | rfl | split

private theorem transfer {u : Ast.Unit} {r : Rahmen} (gut : KernHerkunft u r)
    {b : Befehl} (live : Nat → Bool) (v : Int)
    (head : (programm u).code[r.pc]? = some b) : KernHerkunft u (b.uebertrag r live v) := by
  constructor
  · cases b with
    | rufe name args bind =>
        have clean : ∀ ty ∈ args, KeinColonTy ty := by
          intro ty mem
          exact programmRufeSauber u name args bind r.pc head ty mem
        simpa only [Befehl.uebertrag, Befehl.auswerten] using
          KernInvariante.rufe_ohneCheckCalls gut.1 gut.2 name args bind head clean live v
    | starte name => exact KernInvariante.starteMitHerkunft gut.1 gut.2 name
    | _ =>
        exact KernInvariante.uebertrag gut.1 live v
          (by intro nm args bind same; cases same)
          (by intro nm same; cases same)
  · exact transferLokal gut.2 b live v head

private theorem verbraucheFunktion (dst : Nat) (q : Frage) (r : Rahmen) (a : Antwort) :
    (verbraucheSchreibe dst q r a).funktion = r.funktion := by
  cases h : Antwort.uebersetzt q a with
  | none => simp only [verbraucheSchreibe, h, Rahmen.halt]
  | some v => simp only [verbraucheSchreibe, h, Rahmen.schreibe]

private theorem verbraucheFortsetzungen (dst : Nat) (q : Frage) (r : Rahmen) (a : Antwort) :
    (verbraucheSchreibe dst q r a).fortsetzungen = r.fortsetzungen := by
  cases h : Antwort.uebersetzt q a with
  | none => simp only [verbraucheSchreibe, h, Rahmen.halt]
  | some v => simp only [verbraucheSchreibe, h, Rahmen.schreibe]

private theorem reply {u : Ast.Unit} {r : Rahmen} (gut : KernHerkunft u r)
    (dst : Nat) (q : Frage) (a : Antwort) :
    KernHerkunft u (verbraucheSchreibe dst q r a) := by
  constructor
  · exact lokalMitFeldern gut.1 (verbraucheFunktion dst q r a) (verbraucheFortsetzungen dst q r a)
  · intro f mem
    exact gut.2 f (by
      cases h : Antwort.uebersetzt q a with
      | none => simpa only [verbraucheSchreibe, h, Rahmen.halt] using mem
      | some value => simpa only [verbraucheSchreibe, h, Rahmen.schreibe] using mem)

private theorem halt {u : Ast.Unit} {r : Rahmen} (gut : KernHerkunft u r) (reason : Abschluss) :
    KernHerkunft u (r.halt reason) :=
  ⟨lokalHalt gut.1 reason, by
    intro f mem
    exact gut.2 f (by simpa only [Rahmen.halt] using mem)⟩

private theorem weiter {u : Ast.Unit} {r : Rahmen} (gut : KernHerkunft u r) :
    KernHerkunft u r.weiter :=
  ⟨lokalMitFeldern gut.1 (by rfl) (by rfl), by
    intro f mem
    exact gut.2 f (by simpa only [Rahmen.weiter] using mem)⟩

private theorem kind {u : Ast.Unit} {r : Rahmen} (gut : KernHerkunft u r) (pc : Nat) :
    KernHerkunft u (r.kindRahmen pc) := by
  constructor
  · constructor
    · intro name named
      simp only [Rahmen.kindRahmen] at named
      cases named
    · intro k mem
      simp only [Rahmen.kindRahmen] at mem
      cases mem
  · intro f mem
    exact gut.2 f (by simpa only [Rahmen.kindRahmen] using mem)

/-- Every frame of every admitted run has a kernel and a proven function table,
    with no checkCalls premise: static arguments of emitted calls carry no
    generated private tag. -/
theorem kernInvariant_run_ohneCheckCalls {P : Plattform} {u : UnitMitSchranken}
    {h : Umgebung} {ρ : Lauf (einheitMitSchranken P u)}
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    (t : Nat) {s : Zustand} (cut : ρ.zeit.zustand t = some s) (c : Kontext) :
    KernInvariante u.baum (s.lokal c) := by
  have all : ∀ c, KernHerkunft u.baum (s.lokal c) := by
    refine rahmenInvariant_lauf_eltern (fragment .unit u.baum) P
      (schrankenAusDeklaration u.deklaration) run
      (kernHerkunftStart u.baum) ?_ ?_ ?_ ?_ ?_ t cut
    · intro t' s' c b before ok head spur v
      have headPos := kopf_position head
      apply transfer (ok c) s'.regionLive v
      simpa only [show (fragment .unit u.baum).code = (programm u.baum).code from rfl] using headPos
    · intro r gut dst q a
      exact reply gut dst q a
    · intro r gut reason
      exact halt gut reason
    · intro r pc gut
      exact weiter gut
    · intro r pc gut
      exact kind gut pc
  exact (all c).1

end Gabbro.Core.Beobachtung
