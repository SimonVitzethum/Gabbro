module

public import Core.Ast.LowLevel.Mem.Meaning
public import Core.Ast.LowLevel.Execution
public import Core.Annahme.AussenLauf
public import Core.Ast.Semantik.Runtime.Speicherplan.BootBooking
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

abbrev MemUnit := Maschine.Einheit PUnit Nat UInt8 PUnit MemFrame PUnit PUnit PUnit MemInstruction

/-- A byte is indexed by its original loader grant and its offset in that grant. -/
def guestByte (grant offset : Nat) : Nat := Nat.pair grant offset

def memStartBooking (start : AussenStart) : Sicherheit.Buchung Nat :=
  { (Sicherheit.Buchung.leer : Sicherheit.Buchung Nat) with
    umfang := Beobachtung.handoffCellsWith guestByte 1 start.regions
    haelt := fun c handle _ =>
      c = entryContext ∧ handle.gen = 0 ∧ handle.objekt < start.regions.length }

def MemFrame.advance (next : MemFrame) (c : Kontext) (s : MemState) : MemState :=
  let updated := { next with
    pc := (s.lokal c).pc + 1
    deviceCatalogue := (s.lokal c).deviceCatalogue
    virtHost := (s.lokal c).virtHost
    arrivalRegions := (s.lokal c).arrivalRegions }
  { s with lokal := Function.update s.lokal c updated }

theorem MemFrame.advance_deviceCatalogue (next : MemFrame) (c d : Kontext) (s : MemState) :
    ((next.advance c s).lokal d).deviceCatalogue = (s.lokal d).deviceCatalogue := by
  by_cases same : d = c
  · subst d
    simp only [advance, Function.update_self]
  · simp only [advance, Function.update_of_ne same]

theorem MemFrame.advance_virtHost (next : MemFrame) (c d : Kontext) (s : MemState) :
    ((next.advance c s).lokal d).virtHost = (s.lokal d).virtHost := by
  by_cases same : d = c
  · subst d
    simp only [advance, Function.update_self]
  · simp only [advance, Function.update_of_ne same]

/-- The effect uses the same named token as evaluation of `flushSpace`. The evaluator
    remains the guard on whether the plan may execute. -/
def MemInstruction.abschluss (op : MemInstruction) (s : MemState) (c : Kontext) :
    Option Zuruecknahme :=
  match op with
  | .flushSpace name => ((s.lokal c).marken.find? (fun p => p.1.val == name.val)).map Prod.snd
  | _ => none

def MemInstruction.schrittPlan (op : MemInstruction) (s : MemState) (c : Kontext) : Plan :=
  { plan with aktion := (op.abschluss s c).elim .intern .ruecknahmeAbschliessen }

def MemInstruction.schrittSpur (op : MemInstruction) (s : MemState) (c : Kontext) :
    SchrittSpur Nat UInt8 :=
  ⟨[], ((op.abschluss s c).map (.ruecknahmeAbgeschlossen s.epoche)).toList⟩

def MemInstruction.step (target : ZielDaten) (op : MemInstruction) (c : Kontext) (s : MemState)
    (_ : PUnit.{1}) (plans : List Plan) (next : MemState) : Prop :=
  ∃ frame, op.evaluate target s c = some frame ∧
    plans = [op.schrittPlan s c] ∧ next = frame.advance c s

def MemInstruction.rule (target : ZielDaten) (op : MemInstruction) : Regel MemState Plan PUnit :=
  ⟨op.step target, op.step target⟩

def memHead (target : ZielDaten) (code : List MemInstruction) (s : MemState) (c : Kontext) :
    Option MemInstruction :=
  if c = entryContext then
    match s.status c with
    | .laeuft => do
      let op ← code[(s.lokal c).pc]?
      if (op.evaluate target s c).isSome then some op else none
    | .ruht | .beendet _ => none
  else none

def memBoot (regions : List Strecke) (core : Option Nat) (catalogue : Option Katalog := none)
    (virtHost : Option MemVirtHost := none) :
    Startdaten UInt8 PUnit MemFrame PUnit :=
  let slots := regions.zipIdx |>.map fun (extent, i) => some (⟨extent, [⟨i, 0⟩]⟩ : MemRegion)
  ⟨fun c => if c = entryContext then
      { regions := slots
        arrivalRegions := regions
        deviceCatalogue := catalogue
        virtHost := virtHost.bind fun host => core.map fun n => (n, host) }
    else {},
    fun c => if c = entryContext then .laeuft else .ruht,
    fun n => ⟨if some n = core then some entryContext else none,
      if virtHost.isSome && decide (some n = core) then .hyper else .nutzer, (),
      fun _ => false, 0, false, []⟩, ⟨fun i => decide (i < regions.length), fun _ => 0⟩⟩

def memSetup : Einrichtung PUnit Nat UInt8 PUnit MemFrame PUnit PUnit :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ _ => False, fun _ _ => True,
    ⟨0, 0⟩, ⟨entryContext, 0, fun _ => memBoot [] (some 0), fun _ _ => 0, id⟩,
    fun _ => 0, fun _ _ _ => none⟩

namespace MemInstruction

private theorem graphEreignisse_schrittSpur (op : MemInstruction) (s : MemState) (c : Kontext) :
    (op.schrittPlan s c).aktion.graphEreignisse (op.schrittSpur s c).aussen = [] := by
  cases h : op.abschluss s c <;> simp only [schrittPlan, schrittSpur, h, Option.elim, Option.map, Option.toList] <;> rfl

theorem vollzug (op : MemInstruction) (frame : MemFrame) (t : Nat) (c : Kontext) (s : MemState) :
    FuehrtSchrittAus memSetup t c s (frame.advance c s) (op.schrittPlan s c)
      (op.schrittSpur s c) (frame.advance c s) := by
  refine ⟨?_, ?_, [], frame.advance c s, ?_, ?_, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro l hl
    cases hl
  · cases h : op.abschluss s c with
    | none => simpa only [schrittPlan, schrittSpur, h, Option.elim, Option.map, Option.toList] using
        (FuehrtAus.intern (e := memSetup) (t := t) (c := c) (s := s) (u := frame.advance c s))
    | some token => simpa only [schrittPlan, schrittSpur, h, Option.elim, Option.map, Option.toList] using
        (FuehrtAus.ruecknahmeAbschliessen (e := memSetup) (t := t) (c := c) (s := s)
          (u := frame.advance c s) token)
  · rw [graphEreignisse_schrittSpur]
    exact Speicherfolge.nil _

theorem vollzugGenau {target} {op : MemInstruction} {t : Nat} {c : Kontext}
    {s u : MemState} {w : PUnit} {p : Plan} {trace : SchrittSpur Nat UInt8} {next : MemState}
    (rule : op.step target c s w [p] u) (execute : FuehrtSchrittAus memSetup t c s u p trace next) :
    trace = op.schrittSpur s c ∧ next = u := by
  obtain ⟨_, _, plans, _⟩ := rule
  cases (List.cons.inj plans).1
  obtain ⟨rahmen, _, locks, v, action, memory, successor⟩ := execute
  have effect : locks = [] ∧ trace.aussen = (op.schrittSpur s c).aussen ∧ v = u := by
    cases h : op.abschluss s c with
    | none =>
      have step : FuehrtAus memSetup t c s u .intern locks trace.aussen v := by
        simpa only [schrittPlan, h, Option.elim] using action
      generalize trace.aussen = events at step
      cases step
      exact ⟨rfl, by simp only [schrittSpur, h, Option.map, Option.toList], rfl⟩
    | some token =>
      have step : FuehrtAus memSetup t c s u (.ruecknahmeAbschliessen token) locks trace.aussen v := by
        simpa only [schrittPlan, h, Option.elim] using action
      generalize trace.aussen = events at step
      cases step
      exact ⟨rfl, by simp only [schrittSpur, h, Option.map, Option.toList], rfl⟩
  rw [effect.1, effect.2.1, graphEreignisse_schrittSpur] at memory
  have empty : Speicherfolge s.initial (.kontext c) s.graph [] trace.speicher next.graph := memory
  have unchanged : ∀ {events graph},
      Speicherfolge s.initial (.kontext c) s.graph [] events graph →
        events = [] ∧ graph = s.graph := by
    intro _ _ h
    cases h
    exact ⟨rfl, rfl⟩
  obtain ⟨recorded, graph⟩ := unchanged empty
  refine ⟨?_, ?_⟩
  · cases trace
    simp_all only [schrittSpur, SchrittSpur.mk.injEq]
  · rw [successor, graph, effect.2.2, ← rahmen.graph]

theorem schrittSpur_aussen {op : MemInstruction} {s : MemState} {c : Kontext} {e : Ereignis}
    (mem : e ∈ (op.schrittSpur s c).aussen) :
    ∃ token, e = .ruecknahmeAbgeschlossen s.epoche token := by
  cases h : op.abschluss s c with
  | none => exact (List.not_mem_nil (by simpa only [schrittSpur, h, Option.map, Option.toList] using mem)).elim
  | some token =>
    have hmem : e ∈ [Ereignis.ruecknahmeAbgeschlossen s.epoche token] := by
      simpa only [schrittSpur, h, Option.map, Option.toList] using mem
    exact ⟨token, List.mem_singleton.mp hmem⟩

end MemInstruction

def memProgram (k : Katalog) (code : List MemInstruction)
    (virtHost : Option MemVirtHost := none) : MemUnit :=
  let target := k.plattform.ziel
  { katalog := k
    bild := image
    einrichtung := memSetup
    system := ⟨MemInstruction.rule target, memHead target code,
      fun s c => memHead target code s c = none, fun _ _ _ => False⟩
    startdaten := fun start => memBoot start.regions (start.assignment 0) (some k) virtHost
    startmedium := medium
    laden := fun start load =>
      if load.starts 0 = some 0 ∧ load.bytes 0 = some 0 then
        let d := memBoot start.regions (start.assignment 0) (some k) virtHost
        some { Zustand.start d.lokal d.status d.kerne d.rechte memSetup.initial (.leer (medium start))
          with buchung := memStartBooking start }
      else none
    lokalerBezug := Eq
    stotterLaenge := fun _ => 0
    quelltabellen := ⟨.leer, fun _ _ _ => False⟩
    startbuchung := memStartBooking }

theorem memKontextSchrittGenau {k : Katalog} {code : List MemInstruction} {hw : HwLauf}
    {virtHost : Option MemVirtHost}
    {t : Nat} {s next : MemState} {c : Kontext} {w : PUnit} {trace : SchrittSpur Nat UInt8}
    (step : ImplSchritt memSetup (memProgram k code virtHost).system k hw t s (.kontext c w, trace) next) :
    ∃ op frame, (memProgram k code virtHost).system.kopf s c = some op ∧
      op.evaluate k.plattform.ziel s c = some frame ∧
      trace = op.schrittSpur s c ∧ next = frame.advance c s := by
  cases step with
  | kontext _ _ rule execute =>
    obtain ⟨op, head, impl⟩ := rule
    obtain ⟨traceEq, successor⟩ := MemInstruction.vollzugGenau
      (target := k.plattform.ziel) (op := op) (w := w) impl execute
    obtain ⟨frame, eval, _, advance⟩ := impl
    exact ⟨op, frame, head, eval, traceEq, successor.trans advance⟩

def memUnit (k : Katalog) (op : MemInstruction) : MemUnit := memProgram k [op]

def memSafetyUnit (k : Katalog) (op : MemInstruction) :
    Sicherheit.Einheit PUnit Nat UInt8 PUnit MemFrame PUnit PUnit PUnit MemInstruction :=
  ⟨memUnit k op, []⟩

/-- Only the current core's frame can supply the stage-two table. Both kinds of pending
    invalidation must finish before the unit is given its next entry. -/
def stageTwoReady (z : ZielDaten) (s : MemState) (c : Kontext) (core slot : Nat)
    (space : Adressraum) : Prop :=
  (s.kerne core).laeuft = some c ∧ stageTwoTableReady z s c slot space

instance (z : ZielDaten) (s : MemState) (c : Kontext) (core slot : Nat) (space : Adressraum) :
    Decidable (stageTwoReady z s c core slot space) := by
  unfold stageTwoReady
  infer_instance

/-- Entry binds a live stage-two reservation and the continuation of the acting frame. It
    acquires neither virtualization mode nor a vCPU. Those checks belong to the entry form. -/
def bindVirtEntry (z : ZielDaten) (s : MemState) (c : Kontext) (core slot : Nat)
    (config : VirtConfig) : Option VirtEntry := do
  let space ← (s.lokal c).spaces[slot]?
  if stageTwoReady z s c core slot space then
    some ⟨core, config, space.tabellen, space.abbildung, (s.lokal c).pc + 1⟩
  else none

/-- Resolve the table at the point of the hardware action. The caller supplies a local slot,
    never a translation view or a previously constructed entry packet. -/
def BoundVirtStep (h : Katalog.Umgebung) (u : VirtUnit) (s : MemState) (c : Kontext)
    (core slot : Nat) (config : VirtConfig) (request : VirtRequest) (result : VirtOutcome) : Prop :=
  ∃ entry, bindVirtEntry h.ziel s c core slot config = some entry ∧ u.step entry request result

end Gabbro.Core.Ast.LowLevel
