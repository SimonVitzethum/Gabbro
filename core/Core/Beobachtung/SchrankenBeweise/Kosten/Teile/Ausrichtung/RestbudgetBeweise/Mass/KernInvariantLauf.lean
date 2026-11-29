/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/KernInvariantLauf.lean
  Subject:   The dynamic kernel and function-provenance invariants hold at every
             cut of an admitted run whose calls are admitted.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.EintrittKern
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RahmenInvariantEltern

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The combined invariant carried at every frame of an admitted run. -/
private def KernHerkunft (u : Ast.Unit) (r : Rahmen) : Prop :=
  KernInvariante u r ∧ FunktionenHerkunft u r

private def startFrame (scope : Scope) (pc : Nat) (platform : Plattform)
    (regions : List Strecke) (kanaele : Endpunkt → Nat → Option Handle) : Rahmen :=
  { Rahmen.start scope with
    pc := pc, platform := platform, arrivalRegions := regions, kanaele := kanaele }

private theorem KernHerkunft.start (u : Ast.Unit) (scope : Scope) (pc : Nat)
    (platform : Plattform) (regions : List Strecke) (kanaele : Endpunkt → Nat → Option Handle) :
    KernHerkunft u (startFrame scope pc platform regions kanaele) := by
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

private theorem verbraucheSchreibe_funktion (dst : Nat) (q : Frage) (r : Rahmen) (a : Antwort) :
    (verbraucheSchreibe dst q r a).funktion = r.funktion := by
  cases h : Antwort.uebersetzt q a with
  | none => simp only [verbraucheSchreibe, h, Rahmen.halt]
  | some v => simp only [verbraucheSchreibe, h, Rahmen.schreibe]

private theorem verbraucheSchreibe_funktionen (dst : Nat) (q : Frage) (r : Rahmen) (a : Antwort) :
    (verbraucheSchreibe dst q r a).funktionen = r.funktionen := by
  cases h : Antwort.uebersetzt q a with
  | none => simp only [verbraucheSchreibe, h, Rahmen.halt]
  | some v => simp only [verbraucheSchreibe, h, Rahmen.schreibe]

private theorem bindeGelesen_funktionen (r : Rahmen) (ziel : Nat) (typ : Ty .value)
    (gelesen : Int) : (r.bindeGelesen ziel typ gelesen).funktionen = r.funktionen := by
  unfold Rahmen.bindeGelesen
  split <;> rfl

private theorem zugriffsform_funktionen (z : Zugriffsform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Zugriffsform.uebertrag]
  all_goals
    repeat' first | rfl | exact bindeGelesen_funktionen _ _ _ _ | split

private theorem fadenform_funktionen (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Fadenform.uebertrag]
  all_goals
    repeat' first | rfl | exact bindeGelesen_funktionen _ _ _ _ | split

private theorem ruf_funktionen (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).funktionen = r.funktionen := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen]
    repeat' first | rfl | split

private theorem eintrittArgumente_funktionen {r : Rahmen} {types : List (Ty .value)}
    {entry : Rahmen} (prepared : r.eintrittArgumente types = some entry) :
    entry.funktionen = r.funktionen := by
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

private theorem FunktionenHerkunft.definiereLocal {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) {b : Befehl}
    (head : (programm u).code[r.pc]? = some b)
    {name ps res globals skip m calls eff}
    (bEq : b = Befehl.definiere name ps res globals skip m calls eff) :
    FunktionenHerkunft u (b.auswerten r (fun _ => false)) := by
  intro f mem
  simp only [Befehl.auswerten, bEq, Id.run] at mem
  cases mem with
  | head =>
      exact ⟨r.pc, skip, by simpa only [bEq] using head, rfl⟩
  | tail _ mem =>
      exact herkunft f mem

private theorem FunktionenHerkunft.mitFunktionenLocal {u : Ast.Unit} {r r' : Rahmen}
    (h : FunktionenHerkunft u r) (eq : r'.funktionen = r.funktionen) :
    FunktionenHerkunft u r' := by
  intro f mem
  exact h f (eq ▸ mem)

private theorem FunktionenHerkunft.haltLocal {u : Ast.Unit} {r : Rahmen}
    (h : FunktionenHerkunft u r) (reason : Abschluss) :
    FunktionenHerkunft u (r.halt reason) :=
  h.mitFunktionenLocal (by rfl)

private theorem FunktionenHerkunft.weiterLocal {u : Ast.Unit} {r : Rahmen}
    (h : FunktionenHerkunft u r) : FunktionenHerkunft u r.weiter :=
  h.mitFunktionenLocal (by rfl)

private theorem FunktionenHerkunft.kindLocal {u : Ast.Unit} {r : Rahmen} (pc : Nat)
    (h : FunktionenHerkunft u r) : FunktionenHerkunft u (r.kindRahmen pc) :=
  h.mitFunktionenLocal (by rfl)

private theorem KernInvariante.weiterLokal {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) : KernInvariante u r.weiter :=
  lokalMitFeldern h (by rfl) (by rfl)

private theorem KernInvariante.kindLokal {u : Ast.Unit} {r : Rahmen} (pc : Nat)
    (_h : KernInvariante u r) : KernInvariante u (r.kindRahmen pc) := by
  constructor
  · intro name named
    simp only [Rahmen.kindRahmen] at named
    cases named
  · intro k mem
    simp only [Rahmen.kindRahmen] at mem
    cases mem

private theorem KernInvariante.verbraucheSchreibeLokal {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) (dst : Nat) (q : Frage) (a : Antwort) :
    KernInvariante u (verbraucheSchreibe dst q r a) :=
  lokalMitFeldern h (verbraucheSchreibe_funktion dst q r a)
    (verbraucheSchreibe_fortsetzungen dst q r a)

private theorem FunktionenHerkunft.transferLokal {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) (b : Befehl) (live : Nat → Bool) (v : Int)
    (head : (programm u).code[r.pc]? = some b) :
    FunktionenHerkunft u (b.uebertrag r live v) := by
  cases b with
  | definiere name ps res globals skip m calls eff =>
      simpa only [Befehl.uebertrag, Befehl.auswerten] using herkunft.definiereLocal head rfl
  | zugriff z =>
      exact herkunft.mitFunktionenLocal (by
        exact zugriffsform_funktionen z r v)
  | faden z =>
      exact herkunft.mitFunktionenLocal (by
        exact fadenform_funktionen z r v)
  | rufe name args bind =>
      exact herkunft.ruf name args bind
  | starte name =>
      apply herkunft.mitFunktionenLocal
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run]
      have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
      simp only [pureRahmen]
      repeat' first | rfl | split
      all_goals
        first
        | rfl
        | (rw [ruf_funktionen];
           exact eintrittArgumente_funktionen (by assumption))
  | _ =>
      apply herkunft.mitFunktionenLocal
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run, Rahmen.schreibe,
        Rahmen.weiter, Rahmen.bindeGelesen, Rahmen.halt, Rahmen.pass, Rahmen.rueckkehr,
        Rahmen.setzeMass, Rahmen.bindeRegion]
      repeat' first | rfl | split

private theorem KernHerkunft.transfer {u : Ast.Unit} {checked : u.2.checkCalls = true}
    {r : Rahmen} (gut : KernHerkunft u r) {b : Befehl} (live : Nat → Bool) (v : Int)
    (head : (programm u).code[r.pc]? = some b) :
    KernHerkunft u (b.uebertrag r live v) := by
  constructor
  · cases b with
    | starte name =>
        exact KernInvariante.starteMitHerkunft gut.1 gut.2 name
    | rufe name args bind =>
        exact lokalRuf gut.1 name args bind (rufZielHatKern checked head)
    | _ =>
        exact KernInvariante.uebertrag gut.1 live v
          (by intro nm args bind same; cases same)
          (by intro nm same; cases same)
  · exact gut.2.transferLokal b live v head

private theorem KernHerkunft.reply {u : Ast.Unit} {r : Rahmen} (gut : KernHerkunft u r)
    (dst : Nat) (q : Frage) (a : Antwort) :
    KernHerkunft u (verbraucheSchreibe dst q r a) :=
  ⟨gut.1.verbraucheSchreibeLokal dst q a,
    gut.2.mitFunktionenLocal (verbraucheSchreibe_funktionen dst q r a)⟩

private theorem KernHerkunft.halt {u : Ast.Unit} {r : Rahmen} (gut : KernHerkunft u r)
    (reason : Abschluss) : KernHerkunft u (r.halt reason) :=
  ⟨lokalHalt gut.1 reason, FunktionenHerkunft.haltLocal gut.2 reason⟩

private theorem KernHerkunft.weiter {u : Ast.Unit} {r : Rahmen} (gut : KernHerkunft u r) :
    KernHerkunft u r.weiter :=
  ⟨gut.1.weiterLokal, FunktionenHerkunft.weiterLocal gut.2⟩

private theorem KernHerkunft.kind {u : Ast.Unit} {r : Rahmen} (gut : KernHerkunft u r)
    (pc : Nat) : KernHerkunft u (r.kindRahmen pc) :=
  ⟨gut.1.kindLokal pc, FunktionenHerkunft.kindLocal pc gut.2⟩

/-- Every frame of every admitted run with admitted calls has a kernel and a
    proven function table. -/
theorem kernInvariant_run {P : Plattform} {u : UnitMitSchranken}
    (checked : u.baum.2.checkCalls = true) {h : Umgebung}
    {ρ : Lauf (einheitMitSchranken P u)} (run : Laeufe (einheitMitSchranken P u) h ρ)
    (t : Nat) {s : Zustand} (cut : ρ.zeit.zustand t = some s) (c : Kontext) :
    KernInvariante u.baum (s.lokal c) := by
  have all : ∀ c, KernHerkunft u.baum (s.lokal c) := by
    refine rahmenInvariant_lauf_eltern (fragment .unit u.baum) P
      (schrankenAusDeklaration u.deklaration) run
      (KernHerkunft.start u.baum) ?_ ?_ ?_ ?_ ?_ t cut
    · intro t s c b before ok head spur v
      have headPos := kopf_position head
      apply KernHerkunft.transfer (checked := checked) (ok c) s.regionLive v
      simpa only [show (fragment .unit u.baum).code = (programm u.baum).code from rfl] using headPos
    · intro r gut dst q a
      exact KernHerkunft.reply gut dst q a
    · intro r gut reason
      exact KernHerkunft.halt gut reason
    · intro r pc gut
      exact KernHerkunft.weiter gut
    · intro r pc gut
      exact KernHerkunft.kind gut pc
  exact (all c).1

end Gabbro.Core.Beobachtung
