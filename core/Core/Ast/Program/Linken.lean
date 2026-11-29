module

public import Core.Ast.Semantik.Runtime.ExpressionCode
public import Core.Ast.Semantik.Runtime.Atom.Klassenrein
public import Core.Katalog.Ziel

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Katalog

/-- Source inputs are elaborated by the linker. Raw fragments remain available to the seal and
    open-module analyses, which also reason about malformed code. -/
inductive ModulInhalt where
  | roh (fragment : Fragment)
  | quelle (category : Category) (tree : category.Tree)
  | bibliothek (tree : Ast.Unit)
  | mitInvarianten (unit : UnitMitInvarianten)

/-- A module and its declared interface. -/
structure Modul where
  name : String
  inhalt : ModulInhalt
  exporte : List String
  importe : List String

/-- The linker may continue from a declaration library to a nonempty successor.
    Standalone fragments use the same instruction slot to stop. -/
def Modul.bindefragment (m : Modul) (weiter : Bool) : Fragment :=
  match m.inhalt with
  | .roh p => p
  | .quelle category tree => Semantik.fragment category tree
  | .bibliothek tree =>
    (unitBody tree.2).anhaengen (.einzel (if weiter then .springe 1 else .ende))
  | .mitInvarianten u => programmMitInvarianten u

/-- The standalone elaboration, with a stopping library terminator. -/
def Modul.fragment (m : Modul) : Fragment := m.bindefragment false

theorem Modul.bindefragment_klauseln (m : Modul) (weiter : Bool) :
    (m.bindefragment weiter).klauseln = m.fragment.klauseln := by
  cases m with
  | mk name inhalt exporte importe =>
    cases inhalt <;> cases weiter <;> rfl

theorem Modul.bindefragment_funktionsnamen (m : Modul) (weiter : Bool) :
    (m.bindefragment weiter).funktionsnamen = m.fragment.funktionsnamen := by
  obtain ⟨name, inhalt, exporte, importe⟩ := m
  cases inhalt <;> try rfl
  case bibliothek tree =>
    cases weiter with
    | false => rfl
    | true =>
      change ((unitBody tree.2).anhaengen (.einzel (.springe 1))).funktionsnamen =
        ((unitBody tree.2).anhaengen (.einzel .ende)).funktionsnamen
      rw [Fragment.funktionsnamen_anhaengen, Fragment.funktionsnamen_anhaengen] <;> rfl

/-- Only the source paths can participate in a successful link. -/
def Modul.hatQuelle (m : Modul) : Bool :=
  match m.inhalt with
  | .roh _ => false
  | _ => true

theorem Modul.klassenrein_aus_quelle (m : Modul) (h : m.hatQuelle = true) (weiter : Bool) :
    (m.bindefragment weiter).KlassenRein := by
  obtain ⟨name, inhalt, exporte, importe⟩ := m
  cases inhalt with
  | roh p => cases h
  | quelle category tree => exact fragment_klassenrein category tree
  | bibliothek tree =>
    have hbody : (unitBody tree.2).KlassenRein :=
      (Fragment.klassenrein_anhaengen_iff _ _).mp
        ((Fragment.klassenrein_anhaengen_iff _ _).mp (programm_klassenrein tree)).1 |>.1
    cases weiter <;> exact (Fragment.klassenrein_anhaengen_iff _ _).mpr
      ⟨hbody, (Fragment.klassenrein_einzel_iff _).mpr (Or.inl (Or.inl rfl))⟩
  | mitInvarianten u => exact programm_klassenrein u.baum

/-- A declarative build file: the modules, the dependency edges, the target platform and the entry. -/
structure Bauplan where
  module : List Modul
  abhaengigkeiten : List (String × String)
  plattform : Plattform
  einstieg : String

/-- The module names of the plan. -/
def modulNamen (plan : Bauplan) : List String :=
  plan.module.map Modul.name

/-- All exported names of the plan. -/
def alleExporte (plan : Bauplan) : List String :=
  plan.module.flatMap Modul.exporte

/-- Module names are unique. -/
def modulNamenEindeutig (plan : Bauplan) : Bool :=
  (modulNamen plan).eraseDups.length == (modulNamen plan).length

/-- Exported names are unique across the whole plan. -/
def exporteEindeutig (plan : Bauplan) : Bool :=
  (alleExporte plan).eraseDups.length == (alleExporte plan).length

/-- The entry names a module of the plan. -/
def einstiegVorhanden (plan : Bauplan) : Bool :=
  (modulNamen plan).contains plan.einstieg

/-- Every import is exported by some module of the plan. -/
def importeGedeckt (plan : Bauplan) : Bool :=
  plan.module.all fun mod => mod.importe.all fun imp => (alleExporte plan).contains imp

/-- Every dependency edge names two modules of the plan. -/
def abhaengigkeitenOk (plan : Bauplan) : Bool :=
  plan.abhaengigkeiten.all fun p => (modulNamen plan).contains p.1 && (modulNamen plan).contains p.2

/-- A function signature named for linking: name with parameter and result types.
    A definition and a call share the shape; a call fits a definition when the
    arity matches, every argument fits its parameter and the binding fits the result. -/
structure Signatur where
  name : Identifier
  params : List (Ty .value)
  result : Option (Ty .value)

/-- All function definitions of a fragment: name with parameter and result types. -/
def definitionen (frag : Fragment) : List Signatur :=
  frag.code.filterMap fun
    | .definiere name params result _ _ _ _ _ => some ⟨name, params, result⟩
    | _ => none

/-- All function calls of a fragment: name with argument and binding types. -/
def aufrufe (frag : Fragment) : List Signatur :=
  frag.code.filterMap fun
    | .rufe name args bind => some ⟨name, args, bind⟩
    | _ => none

/-- All entry targets of a fragment. -/
def starteZiele (frag : Fragment) : List Identifier :=
  frag.code.filterMap fun
    | .starte name => some name
    | _ => none

/-- A call fits a definition: same arity, every argument fits its parameter (`tyFits`),
    and the binding fits the result, mirroring `Rahmen.ruf`. No binding always fits. -/
def signaturPasst (args : List (Ty .value)) (bind : Option (Ty .value))
    (params : List (Ty .value)) (result : Option (Ty .value)) : Bool :=
  args.length == params.length &&
    (args.zip params).all (fun p => tyFits p.1 p.2) &&
    match bind, result with
    | none, _ => true
    | some geschrieben, some deklariert => tyFits deklariert geschrieben
    | some _, none => false

/-- Every defined function of the plan, in plan order. -/
def alleDefinitionen (plan : Bauplan) : List Signatur :=
  plan.module.flatMap fun m => definitionen m.fragment

/-- Defined function names are unique across the whole plan: a duplicate definition
    would silently shadow at `Funktion.finde` and halt `starte` on a broken `Nodup`. -/
def definitionenEindeutig (plan : Bauplan) : Bool :=
  decide (plan.module.flatMap fun m => m.fragment.funktionsnamen).Nodup

/-- Every call of every module resolves to a definition of the plan with a fitting
    signature, and every entry target is defined. A dangling or mistyped call halts
    at `Rahmen.ruf`, so the linker refuses it here. -/
def aufrufeGedeckt (plan : Bauplan) : Bool :=
  let defs := alleDefinitionen plan
  let gedeckt (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value)) : Bool :=
    defs.any fun d => (d.name.val == name.val) && signaturPasst args bind d.params d.result
  plan.module.all fun m =>
    ((aufrufe m.fragment).all fun c => gedeckt c.name c.params c.result) &&
      ((starteZiele m.fragment).all fun z => defs.any fun d => d.name.val == z.val)

/-- Every exported name is defined by some module of the plan: the interface is honest.
    Only function exports are covered; type and table exports extend this check. -/
def exporteDefiniert (plan : Bauplan) : Bool :=
  let definiert := (alleDefinitionen plan).map fun d => d.name.val
  plan.module.all fun m => m.exporte.all fun s => definiert.contains s.toList

/-- A fragment carries no written clauses. -/
def klauselnLeer (frag : Fragment) : Bool :=
  frag.klauseln.voraus.isEmpty && frag.klauseln.sicher.isEmpty && frag.klauseln.invariant.isEmpty

/-- Every static control target of an instruction at module-relative `pos` in a module
    of length `len` stays strictly inside the module. Instruction-relative jumps keep
    their meaning only there; past the boundary they would carry temporary state into
    another module's guard. `zurueckSprung` uses saturating subtraction, so the check
    also rules out wrap-around to the start. -/
def sprungZielInnen (pos len : Nat) : Befehl → Bool
  | .springe abstand => pos + abstand < len
  | .springeWenn _ _ abstand => pos + abstand < len
  | .zurueckSprung abstand => abstand ≤ pos
  | .definiere _ _ _ _ ueberspringe _ _ _ => pos + ueberspringe < len
  | .whileTest _ ausgang _ => pos + ausgang < len
  | .forAnfang _ _ _ skipEmpty _ _ => pos + skipEmpty < len
  | .forTest ausgang _ => pos + ausgang < len
  | .forNaechster zurueck _ => zurueck ≤ pos
  | .waehleVariante _ _ _ _ zweige => zweige.all fun z => pos + z.1 < len
  | .setzePasszahl _ stelle => pos + stelle < len
  | _ => true

/-- Instructions that never fall through to the next instruction with a live context:
    `ende` stops, `rueckVoid` and `zurueck` leave through the call stack or stop the
    context, and the static jumps move away. Combined with `sprungZielInnen` the last
    two only stay inside their own module. -/
def istAbschluss : Befehl → Bool
  | .ende => true
  | .rueckVoid => true
  | .zurueck _ _ => true
  | .springe _ => true
  | .zurueckSprung _ => true
  | _ => false

/-- A module is sealed when every static control target stays inside its own code;
    unless it is the last module, its last instruction must not fall through.
    Calls (`rufe`, `starte`) stay dynamic and keep the shared function mechanism:
    they clear temporaries on entry and restore them on return. -/
def modulAbgeschottet (m : Modul) (letzter : Bool) : Bool :=
  let code := m.fragment.code
  let len := code.length
  let spruenge := (List.range len).all fun pos =>
    match code[pos]? with
    | some b => sprungZielInnen pos len b
    | none => true
  spruenge &&
    (letzter ||
      match code.getLast? with
      | some b => istAbschluss b
      | none => true)

/-- Control-flow seal over the whole plan: every module keeps its static control flow
    inside its own code, and only the last module may fall through past the end of
    the linked code. Entries are relocated by concatenation and start with fresh
    temporaries; the seal carries no condition for them. -/
def kontrollflussAbgeschottet (plan : Bauplan) : Bool :=
  match plan.module with
  | [] => true
  | mods =>
    let letzter := mods.length - 1
    (List.range mods.length).all fun i =>
      match mods[i]? with
      | some m => modulAbgeschottet m (i == letzter)
      | none => true

/-- The modules' assumptions fit together: no module carries written clauses.
    A clause of one module would have to hold during every other module's code;
    linking clause-carrying modules needs the clause language (MK-19). No syntax
    produces clauses today, so nothing elaborated is refused. -/
def annahmenKompatibel (plan : Bauplan) : Bool :=
  plan.module.all fun m => klauselnLeer m.fragment

/-- The declarative link check: source origin, names unique, imports resolved, entry and edges valid,
    defined functions unique, every call resolved with a fitting signature, every export
    defined, no module carries written clauses, and control flow is sealed: no
    fall-through out of a non-final module, every static jump target inside its own
    module. -/
def bauplanOk (plan : Bauplan) : Bool :=
  plan.module.all Modul.hatQuelle && modulNamenEindeutig plan && exporteEindeutig plan && einstiegVorhanden plan &&
    importeGedeckt plan && abhaengigkeitenOk plan &&
    definitionenEindeutig plan && aufrufeGedeckt plan && exporteDefiniert plan &&
    annahmenKompatibel plan && kontrollflussAbgeschottet plan

/-- A continuation has an actual instruction to enter in the immediately following module. -/
def hatFortsetzung : List Modul → Bool
  | [] => false
  | m :: _ => !m.fragment.code.isEmpty

/-- Lay out the plan without changing any module width. The sole generated cross-boundary
    jump sits in the last slot of a declaration library and lands at offset zero of its
    nonempty successor. The seal is checked on standalone fragments, so all input
    instructions still obey the original rules, including jumps to that final slot. -/
def bindefragmente : List Modul → List Fragment
  | [] => []
  | m :: rest => m.bindefragment (hatFortsetzung rest) :: bindefragmente rest

def verknuepfteFragmente (plan : Bauplan) : Fragment :=
  (bindefragmente plan.module).foldl Fragment.anhaengen Fragment.leer

private theorem foldl_anhaengen_funktionsnamen (acc : Fragment) (mods : List Modul) :
    ((bindefragmente mods).foldl Fragment.anhaengen acc).funktionsnamen =
      acc.funktionsnamen ++ (mods.flatMap fun m => m.fragment.funktionsnamen) := by
  induction mods generalizing acc with
  | nil => simp only [bindefragmente, List.foldl_nil, List.flatMap_nil, List.append_nil]
  | cons m ms ih =>
    simp only [bindefragmente, List.foldl_cons, ih, Fragment.funktionsnamen_anhaengen,
      Modul.bindefragment_funktionsnamen, List.flatMap_cons, List.append_assoc]

theorem verknuepfte_funktionsnamen_nodup (plan : Bauplan) (checked : bauplanOk plan = true) :
    (verknuepfteFragmente plan).funktionsnamen.Nodup := by
  simp only [bauplanOk, Bool.and_eq_true] at checked
  apply (Fragment.pruefeFunktionsnamen_iff _).mp
  rw [Fragment.pruefeFunktionsnamen, verknuepfteFragmente, foldl_anhaengen_funktionsnamen]
  exact checked.1.1.1.1.2

theorem foldl_anhaengen_klassenrein (acc : Fragment) (ms : List Modul)
    (hacc : acc.KlassenRein) (hmod : ∀ m ∈ ms, m.hatQuelle = true) :
    ((bindefragmente ms).foldl Fragment.anhaengen acc).KlassenRein := by
  induction ms generalizing acc with
  | nil => exact hacc
  | cons m ms ih =>
      apply ih
      · exact (Fragment.klassenrein_anhaengen_iff _ _).mpr
          ⟨hacc, m.klassenrein_aus_quelle (hmod m List.mem_cons_self) _⟩
      · intro m' hm'
        exact hmod m' (List.mem_cons_of_mem m hm')

theorem verknuepfte_klassenrein (plan : Bauplan)
    (hmod : ∀ m ∈ plan.module, m.hatQuelle = true) :
    (verknuepfteFragmente plan).KlassenRein :=
  foldl_anhaengen_klassenrein Fragment.leer plan.module Fragment.klassenrein_leer hmod

/-- Linking: elaborate source modules, resolve imports and append fragments. Returns `none` when the
    declarative check fails; the linked whole program is then checked as one unit. -/
def linke (plan : Bauplan) : Option Fragment :=
  if bauplanOk plan then some (verknuepfteFragmente plan) else none

end Gabbro.Core.Linken
