module

public import Core.Annahme.Klausel.Wirkung.Aufruf
public import Core.Ast.LowLevel.Admission

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The contract of one function: all nine effect clauses in elaborated form.
    Class indices name effect classes, resources and interfaces are strings,
    costs and limits are natural numbers, exits name the return channels,
    `part` names the placement section and `arch` lists the admitted targets. -/
structure Vertrag9 where
  effs : List Nat
  refs : List String
  moves : Option (String × String)
  cost : Nat
  limit : Nat
  quits : List String
  load : List String
  part : String
  arch : List Katalog.Plattform

/-- A program with its function contracts: elaborated code with one contract
    per function. The checker decides every clause from this bundle. -/
structure Programm9 where
  code : List Befehl
  vertraege : List (Identifier × Vertrag9)

/-- The contract declared for `f`, if any. A function without a contract is
    refused by every clause checker. -/
def vertragVon (p : Programm9) (f : Identifier) : Option Vertrag9 :=
  (p.vertraege.find? (fun e => decide (e.1.val = f.val))).map (·.2)

/-- The class index of an effect class: the constructor tag. The checker
    compares indices, so no decidable equality on the class is needed. -/
def klassenIndex : Wirkungsklasse → Nat
  | .lokal => 0
  | .ruf => 1
  | .lesen _ => 2
  | .schreiben _ => 3
  | .rmw _ => 4
  | .zaun _ => 5
  | .sperre _ => 6
  | .frage => 7
  | .starte => 8
  | .beende => 9
  | .verbinde => 10
  | .wechsle => 11
  | .verbrauche => 12
  | .maskiere => 13
  | .prioritaet => 14
  | .sendeUnterbrechung => 15
  | .leiteLeitung => 16

/-- `effs E`: every step of the call has its class index in `E`. -/
def pruefeEffs (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v => p.code.all fun b => decide ((klassenIndex b.klasse) ∈ v.effs)

theorem pruefeEffs_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeEffs p f = true)
    {b : Befehl} (hmem : b ∈ p.code) : klassenIndex b.klasse ∈ v.effs := by
  simp only [pruefeEffs, hvertrag] at hok
  have hall := (List.all_eq_true.mp hok) b hmem
  simp only [decide_eq_true_eq] at hall
  exact hall

/-- The resources an instruction touches: memory, outside, threads, regions
    and outputs. Pure frame instructions touch nothing. -/
def befehlRessourcen : Befehl → List String
  | .zugriff _ => ["speicher"]
  | .aussen _ => ["aussen"]
  | .faden _ => ["faden"]
  | .bindeRegion .. => ["region"]
  | .emit .. | .release .. => ["ausgabe"]
  | _ => []

/-- `refs R`: every memory or authority access of the call stays inside `R`. -/
def pruefeRefs (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      p.code.all fun b => (befehlRessourcen b).all fun r => decide (r ∈ v.refs)

theorem pruefeRefs_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeRefs p f = true)
    {b : Befehl} (hmem : b ∈ p.code) :
    ∀ r ∈ befehlRessourcen b, r ∈ v.refs := by
  simp only [pruefeRefs, hvertrag] at hok
  have hall := (List.all_eq_true.mp hok) b hmem
  intro r hr
  have hall2 := (List.all_eq_true.mp hall) r hr
  simp only [decide_eq_true_eq] at hall2
  exact hall2

/-- An instruction that can hand authority over: thread lifecycle and outside
    steps. Everything else only touches the acting frame. -/
def uebertraegt : Befehl → Bool
  | .faden _ | .aussen _ => true
  | _ => false

/-- Without `moves` the function hands no authority of the caller away: no
    transferring step occurs in the call. -/
def pruefeMovesWeg (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      match v.moves with
      | some _ => false
      | none => p.code.all fun b => decide (uebertraegt b = false)

theorem pruefeMovesWeg_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hmoves : v.moves = none)
    (hok : pruefeMovesWeg p f = true)
    {b : Befehl} (hmem : b ∈ p.code) : uebertraegt b = false := by
  simp only [pruefeMovesWeg, hvertrag, hmoves] at hok
  have hall := (List.all_eq_true.mp hok) b hmem
  simp only [decide_eq_true_eq] at hall
  exact hall

/-- With `moves` the handover is realised in the body: a transferring step is
    present. The booking-level postcondition needs call-level handover
    machinery the model does not carry (see the negation statement). -/
def pruefeMovesVorhanden (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      match v.moves with
      | none => false
      | some _ => p.code.any uebertraegt

/-- The defined function names of flat code. -/
def definierteNamen (code : List Befehl) : List (List Char) :=
  code.filterMap Befehl.funktionsname

/-- Every call and start target of flat code. -/
def rufZieleAlle (code : List Befehl) : List Identifier :=
  code.flatMap fun
    | .rufe name .. => [name]
    | .starte name => [name]
    | _ => []

/-- `load M`: every call goes to a defined function or a declared interface. -/
def pruefeLoad (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      let definiert := definierteNamen p.code
      (rufZieleAlle p.code).all fun z =>
        decide (z.val ∈ definiert) || decide (String.mk z.val ∈ v.load)

theorem pruefeLoad_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeLoad p f = true)
    {z : Identifier} (hmem : z ∈ rufZieleAlle p.code) :
    z.val ∈ definierteNamen p.code ∨ String.mk z.val ∈ v.load := by
  simp only [pruefeLoad, hvertrag] at hok
  have hall := (List.all_eq_true.mp hok) z hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
  exact hall

/-- The placement section of a name: `code` is the whole image range, every
    other name is empty. The loader placement itself is open work. -/
def abschnittVonName : String → Nat × Nat
  | "code" => (0, 65536)
  | _ => (0, 0)

/-- `part s`: the code lies in section `s`, and only code of that section. -/
def pruefePart (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      let (lo, hi) := abschnittVonName v.part
      decide (p.code.length ≤ hi - lo)

theorem pruefePart_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefePart p f = true) :
    p.code.length ≤ (abschnittVonName v.part).2 - (abschnittVonName v.part).1 := by
  simp only [pruefePart, hvertrag] at hok
  cases hsec : abschnittVonName v.part with
  | mk lo hi =>
      simp only [hsec] at hok ⊢
      exact of_decide_eq_true hok

/-- `arch A`: the unit is refused for every target row outside `A`. -/
def pruefeArch (p : Programm9) (f : Identifier) (P : Katalog.Plattform) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      decide (P ∈ v.arch) && p.code.all (Befehl.platformAllowed P)

theorem pruefeArch_sound (p : Programm9) (f : Identifier) (P : Katalog.Plattform)
    (v : Vertrag9) (hvertrag : vertragVon p f = some v)
    (hok : pruefeArch p f P = true) :
    P ∈ v.arch ∧ ∀ b ∈ p.code, Befehl.platformAllowed P b = true := by
  simp only [pruefeArch, hvertrag, Bool.and_eq_true] at hok
  obtain ⟨hmem, hall⟩ := hok
  refine ⟨of_decide_eq_true hmem, fun b hb => ?_⟩
  exact List.all_eq_true.mp hall b hb

/-- The static `ruf` argument check: target defined, arities and types fit and
    the result binding matches. Calls with effects always pass the effect leg
    (`Rufstelle.passt` with `call.effects = none`). -/
def rufPasstStatisch (code : List Befehl) : Identifier → List (Ty .value) →
    Option (Ty .value) → Bool
  | target, args, bind =>
      match code.find? (fun
        | .definiere name _ _ _ _ _ _ _ _ => decide (name.val = target.val)
        | _ => false) with
      | none => false
      | some (.definiere _ params result .. ) =>
          decide (args.length = params.length) &&
            (args.zip params).all (fun pair => tyFits pair.1 pair.2) &&
            (match bind, result with
              | none, _ => true
              | some written, some declared => tyFits declared written
              | some _, none => false)
      | some _ => false

/-- Every call site of every parsed body passes the static argument check. -/
def alleRufePassen (code : List Befehl) : Bool :=
  match parseStruktur code 0 (code.length + 1) with
  | none => false
  | some tab =>
      tab.all fun e =>
        ((koerperVon code e.1).all fun
          | .rufe name args bind => rufPasstStatisch code name args bind
          | _ => true)

/-- The shared structural discipline: parsed layout, straight bodies ending in
    return, one call level (leaves call-free, entry never self-recursive),
    unique definition names. Every behavioural bound builds on it. -/
def strukturGeprueft (code : List Befehl) : Bool :=
  match starteZiel code with
  | none => false
  | some haupt =>
      match parseStruktur code 0 (code.length + 1) with
      | none => false
      | some tab =>
          tab.all (fun e => ((koerperVon code e.1).all geradlinig)) &&
          endetMitRueckkehr code && blaetterRein code haupt &&
          hauptNichtSelbst code haupt && eindeutigeNamen code

/-- `cost c`: the structural discipline with well-typed calls and a static
    one-level call cost within `c`: the call's own cost plus the entry call's
    cost covering a nested leaf. Crash-free intervals; crash-robust accounting
    is open work. -/
def pruefeCost (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      match starteZiel p.code with
      | none => false
      | some haupt =>
          strukturGeprueft p.code && alleRufePassen p.code &&
            decide (kostenEinfach p.code f + kostenEinfach p.code haupt ≤ v.cost)

/-- `limit m`: the structural discipline with an entry budget discharging the
    two additional frames of the one call level. -/
def pruefeLimit (p : Programm9) (f : Identifier) (eintrittTiefe eintrittRegionen : Nat) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      strukturGeprueft p.code &&
        decide (eintrittTiefe + eintrittRegionen + 2 ≤ v.limit)

/-- `quits Q`: the structural discipline with well-typed calls and a normal
    return among the admitted exits. -/
def pruefeQuits (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      strukturGeprueft p.code && alleRufePassen p.code &&
        decide ("return" ∈ v.quits)

end Gabbro.Core.Annahme.Klausel.Wirkung
