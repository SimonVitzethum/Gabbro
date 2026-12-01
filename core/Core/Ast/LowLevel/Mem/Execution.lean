module

public import Core.Ast.LowLevel.Mem.Meaning
public import Core.Ast.LowLevel.Execution
public import Core.Annahme.AussenLauf
public import Core.Ast.Semantik.Runtime.Speicherplan.BootBooking
public import Mathlib.Data.Nat.Pairing
public import Core.Maschine.Schritte.Protokoll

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

def MemFrame.ioSnapshot (frame : MemFrame) (visible : IoVisible UInt8) : IoVisible UInt8 :=
  { visible with
    route := frame.ioRoute
    table := fun d => frame.ioSpaces[d]?.map Adressraum.abbildung
    regions := frame.regions.filterMap (Option.map fun region => (region.extent, region.backing))
    arrival := frame.arrivalRegions }

def MemFrame.startIommu (frame : MemFrame) (unit : IommuDiscovery k) : IoTransport UInt8 :=
  { visible := frame.ioSnapshot ⟨unit.unitId, k, unit.paths, unit.load, unit.faultVector, entryContext,
      fun _ => none, fun _ => none, [], [], id⟩ }

def MemFrame.advance (next : MemFrame) (c : Kontext) (s : MemState)
    (resume : Option Nat := none) : MemState :=
  let updated := { next with
    pc := match resume with
      | none => (s.lokal c).pc + 1
      | some handler => max ((s.lokal c).pc + 1) handler
    deviceCatalogue := (s.lokal c).deviceCatalogue
    physicalCores := (s.lokal c).physicalCores
    shootdownSent := 0
    shootdownAcks := []
    virtHost := (s.lokal c).virtHost
    arrivalRegions := (s.lokal c).arrivalRegions
    ioLoad := (s.lokal c).ioLoad
    deviceRegions := (s.lokal c).deviceRegions
    deviceSlots := (s.lokal c).deviceSlots }
  { s with
    lokal := Function.update s.lokal c updated
    iommu := if c = entryContext then
      s.iommu.map (fun bus => { bus with visible := updated.ioSnapshot bus.visible })
    else s.iommu }

theorem MemFrame.advance_deviceCatalogue (next : MemFrame) (c d : Kontext) (s : MemState)
    (resume : Option Nat := none) :
    ((next.advance c s resume).lokal d).deviceCatalogue = (s.lokal d).deviceCatalogue := by
  by_cases same : d = c
  · subst d
    simp only [advance, Function.update_self]
  · simp only [advance, Function.update_of_ne same]

theorem MemFrame.advance_physicalCores (next : MemFrame) (c d : Kontext) (s : MemState)
    (resume : Option Nat := none) :
    ((next.advance c s resume).lokal d).physicalCores = (s.lokal d).physicalCores := by
  by_cases same : d = c
  · subst d
    simp only [advance, Function.update_self]
  · simp only [advance, Function.update_of_ne same]

theorem MemFrame.advance_virtHost (next : MemFrame) (c d : Kontext) (s : MemState)
    (resume : Option Nat := none) :
    ((next.advance c s resume).lokal d).virtHost = (s.lokal d).virtHost := by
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
  | .flushIoSpace name => ((s.lokal c).marken.find? (fun p => p.1.val == name.val)).map Prod.snd
  | _ => none

def MemInstruction.schrittPlan (op : MemInstruction) (s : MemState) (c : Kontext) : Plan :=
  { plan with aktion :=
      match op with
      | .shootdownSend core token => .sende shootdownVector core (some ((s.lokal c).pc, token))
      | .shootdownAck .. | .finishDmaFault .. => .beende
      | _ => (op.abschluss s c).elim .intern .ruecknahmeAbschliessen }

def MemInstruction.schrittSpur (op : MemInstruction) (s : MemState) (c : Kontext) :
    SchrittSpur Nat UInt8 :=
  ⟨[], ((op.abschluss s c).map (.ruecknahmeAbgeschlossen s.epoche)).toList⟩

def MemFrame.installShootdown (frame : MemFrame) (owner : Kontext) (s : MemState) : MemState :=
  let prior := s.lokal owner
  { s with lokal := Function.update s.lokal owner { frame with
      pc := prior.pc
      deviceCatalogue := prior.deviceCatalogue
      virtHost := prior.virtHost
      ioLoad := prior.ioLoad
      arrivalRegions := prior.arrivalRegions
      physicalCores := prior.physicalCores
      deviceRegions := prior.deviceRegions
      deviceSlots := prior.deviceSlots } }

/-- Internal protocol steps leave the source position at the same flush. The handler updates
    the shared address-space cache and ends only its own handler activation. -/
def MemInstruction.interior (op : MemInstruction) (frame : MemFrame) (c : Kontext)
    (s : MemState) : MemState :=
  match op with
  | .shootdownSend .. => frame.installShootdown c s
  | .shootdownAck owner .. =>
    { frame.installShootdown owner s with status := Function.update s.status c (.beendet (.wert 0)) }
  | .ioGroupOf .. => frame.advance c s frame.ioContinuation
  | .enterDmaFault _ _ _ body _ => frame.advance c s (some body)
  | .finishDmaFault .. =>
    { frame.advance c s with status := Function.update s.status c (.beendet (.wert 0)) }
  | .selectRegion .. | .deviceAt .. => frame.advance c s frame.regionContinuation
  | _ => frame.advance c s

def MemInstruction.successor (op : MemInstruction) (frame : MemFrame) (t : Nat) (c : Kontext)
    (s : MemState) : MemState :=
  let u := op.interior frame c s
  match op with
  | .shootdownSend core token =>
    { u with software := u.software ++ [⟨t, core, shootdownVector, some ((s.lokal c).pc, token)⟩] }
  | .shootdownAck .. | .finishDmaFault .. => Abschlussrueckkehr s u c
  | _ => u

theorem MemInstruction.successor_lokal (op : MemInstruction) (frame : MemFrame) (t : Nat)
    (c : Kontext) (s : MemState) :
    (op.successor frame t c s).lokal = (op.interior frame c s).lokal := by
  cases op <;> rfl

theorem MemInstruction.interior_frame (op : MemInstruction) (frame : MemFrame) (c : Kontext)
    (s : MemState) :
    ∃ installed, (op.interior frame c s).lokal =
        Function.update s.lokal (op.frameOwner c) installed ∧
      installed.spaces = frame.spaces ∧ installed.tlb = frame.tlb ∧ installed.verengt = frame.verengt := by
  cases op <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem MemInstruction.interior_loader (op : MemInstruction) (frame : MemFrame)
    (c d : Kontext) (s : MemState) :
    ((op.interior frame c s).lokal d).deviceCatalogue = (s.lokal d).deviceCatalogue ∧
      ((op.interior frame c s).lokal d).physicalCores = (s.lokal d).physicalCores ∧
      ((op.interior frame c s).lokal d).virtHost = (s.lokal d).virtHost := by
  cases op <;>
    try exact ⟨frame.advance_deviceCatalogue c d s, frame.advance_physicalCores c d s,
      frame.advance_virtHost c d s⟩
  case shootdownSend =>
    by_cases same : d = c
    · subst d
      simp only [interior, MemFrame.installShootdown, Function.update_self, and_self]
    · simp only [interior, MemFrame.installShootdown, Function.update_of_ne same, and_self]
  case shootdownAck owner _ _ _ =>
    by_cases same : d = owner
    · subst d
      simp only [interior, MemFrame.installShootdown, Function.update_self, and_self]
    · simp only [interior, MemFrame.installShootdown, Function.update_of_ne same, and_self]
  case ioGroupOf =>
    exact ⟨frame.advance_deviceCatalogue c d s _, frame.advance_physicalCores c d s _,
      frame.advance_virtHost c d s _⟩
  case selectRegion =>
    exact ⟨frame.advance_deviceCatalogue c d s _, frame.advance_physicalCores c d s _,
      frame.advance_virtHost c d s _⟩
  case deviceAt =>
    exact ⟨frame.advance_deviceCatalogue c d s _, frame.advance_physicalCores c d s _,
      frame.advance_virtHost c d s _⟩
  case enterDmaFault core vector id body fault =>
    exact ⟨frame.advance_deviceCatalogue c d s (some body),
      frame.advance_physicalCores c d s (some body), frame.advance_virtHost c d s (some body)⟩

theorem MemInstruction.interior_kerne (op : MemInstruction) (frame : MemFrame)
    (c : Kontext) (s : MemState) : (op.interior frame c s).kerne = s.kerne := by
  cases op <;> rfl

def MemInstruction.step (target : ZielDaten) (op : MemInstruction) (c : Kontext) (s : MemState)
    (_ : PUnit.{1}) (plans : List Plan) (next : MemState) : Prop :=
  ∃ frame, op.evaluate target s c = some frame ∧
    plans = [op.schrittPlan s c] ∧ next = op.interior frame c s

def MemInstruction.rule (target : ZielDaten) (op : MemInstruction) : Regel MemState Plan PUnit :=
  ⟨op.step target, op.step target⟩

def MemInstruction.dispatch (op : MemInstruction) (frame : MemFrame) : Option MemInstruction :=
  -- The entry rule is the standalone instruction rule. A live flush token requires a prefix.
  if frame.pc = 0 then some op else
    match op with
    | .flushSpace name =>
        match frame.physicalCores with
        | none => some op
        | some count => do
          let token ← frame.boundToken name
          if count = 0 then none
          else if frame.shootdownSent < count then some (.shootdownSend frame.shootdownSent token)
          else if (List.range count).all (frame.hasAcknowledged token) then some op else none
    | .shootdownSend .. | .shootdownAck .. | .enterDmaFault .. | .finishDmaFault .. => none
    | _ => some op

def memHandlerHeadFor (lookup : Nat → Option MemInstruction) (s : MemState) (c : Kontext) :
    Option MemInstruction := do
  let .handler core _ instanceId := c | none
  let frame := s.lokal entryContext
  let .flushSpace name ← lookup frame.pc | none
  let token ← frame.boundToken name
  let id := Nat.unpair instanceId
  let send ← memDeliveredSend s id
  if (s.kerne core).laeuft = some c ∧ s.epoche ≤ id.1 ∧
      send.ist id.1 core shootdownVector = true ∧
      send.shootdown = some (frame.pc, token) then
    some (.shootdownAck entryContext core id token)
  else none

def memHandlerHead (code : List MemInstruction) (s : MemState) (c : Kontext) (iommu : Bool := false) :
    Option MemInstruction := do
  if !iommu then return ← memHandlerHeadFor (fun pc => code[pc]?) s c
  let .handler core vector instanceId := c | none
  let id := Nat.unpair instanceId
  if let some fault := memDeliveredIoFault s id then
    let bus ← s.iommu
    if vector ≠ bus.visible.faultVector then none else
    let frame := s.lokal c
    match frame.ioFaultPayload with
    | none => ((s.lokal entryContext).ioFaultEntry).map fun body => .enterDmaFault core vector id body fault.info
    | some _ =>
      match code[frame.pc]? with
      | some op => op.dispatch frame
      | none => some (.finishDmaFault core vector id)
  else memHandlerHeadFor (fun pc => code[pc]?) s c

def memHead (target : ZielDaten) (code : List MemInstruction) (s : MemState) (c : Kontext) (iommu : Bool := false) :
    Option MemInstruction :=
  match s.status c with
  | .laeuft => do
    let op ←
      if c = entryContext then do
        let op ← code[(s.lokal c).pc]?
        op.dispatch (s.lokal c)
      else
        memHandlerHead code s c iommu
    if (op.evaluate target s c).isSome then some op else none
  | .ruht | .beendet _ => none

def memBoot (regions : List Strecke) (core : Option Nat) (catalogue : Option Katalog := none)
    (virtHost : Option MemVirtHost := none) (physicalCores : Option Nat := none)
    (ioLoad : Option IommuLoad := none) :
    Startdaten UInt8 PUnit MemFrame PUnit :=
  let slots := regions.zipIdx |>.map fun (extent, i) => some (⟨extent, [⟨i, 0⟩]⟩ : MemRegion)
  let granule := (catalogue.map fun k => k.plattform.ziel.seitengranule).getD 4096
  let gapEnd := (regions.map (·.bis)).foldl max 0
  let gap : Strecke := ⟨gapEnd, gapEnd + granule⟩
  ⟨fun c => if c = entryContext then
      { regions := slots
        arrivalRegions := regions
        deviceCatalogue := catalogue
        physicalCores := physicalCores
        ioLoad := ioLoad
        virtHost := virtHost.bind fun host => core.map fun n => (n, host)
        deviceRegions := [⟨gap, []⟩]
        deviceSlots := [regions.length] }
    else {},
    fun c => if c = entryContext then .laeuft else .ruht,
    fun n => ⟨if some n = core then some entryContext else none,
      if virtHost.isSome && decide (some n = core) then .hyper else .nutzer, (),
      fun _ => false, 0, false, []⟩, ⟨fun i => decide (i < regions.length), fun _ => 0⟩⟩

def memSetup : Einrichtung PUnit Nat UInt8 PUnit MemFrame PUnit PUnit :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ _ => False, fun _ _ => True,
    ⟨0, 0⟩, ⟨entryContext, 0, fun _ => memBoot [] (some 0) (physicalCores := some 0), fun _ _ => 0, id⟩,
    fun _ => 0, fun _ _ _ => none⟩

namespace MemInstruction

private theorem graphEreignisse_schrittSpur (op : MemInstruction) (s : MemState) (c : Kontext) :
    (op.schrittPlan s c).aktion.graphEreignisse (op.schrittSpur s c).aussen = [] := by
  cases op <;> try rfl
  · rename_i name
    cases h : (MemInstruction.flushSpace name).abschluss s c <;>
      simp only [schrittPlan, schrittSpur, h, Option.elim, Option.map, Option.toList] <;> rfl
  · rename_i name
    cases h : (MemInstruction.flushIoSpace name).abschluss s c <;>
      simp only [schrittPlan, schrittSpur, h, Option.elim, Option.map, Option.toList] <;> rfl

theorem graph_successor (op : MemInstruction) (frame : MemFrame) (t : Nat)
    (c : Kontext) (s : MemState) :
    (op.successor frame t c s).graph = s.graph := by
  cases op <;> rfl

private theorem ausfuehrung (op : MemInstruction) (frame : MemFrame) (t : Nat)
    (c : Kontext) (s : MemState) :
    FuehrtAus memSetup t c s (op.interior frame c s) (op.schrittPlan s c).aktion []
      (op.schrittSpur s c).aussen (op.successor frame t c s) := by
  cases op with
  | shootdownSend core token =>
    exact .sende shootdownVector core (some ((s.lokal c).pc, token))
  | shootdownAck owner core id token =>
    exact FuehrtAus.beende (ausgang := .wert 0) (by simp only [interior, Function.update_self])
  | finishDmaFault core vector id =>
    exact FuehrtAus.beende (ausgang := .wert 0) (by simp only [interior, Function.update_self])
  | flushSpace name =>
    cases h : (MemInstruction.flushSpace name).abschluss s c with
    | none =>
      simpa only [schrittPlan, schrittSpur, interior, successor, h, Option.elim, Option.map,
          Option.toList] using
        (FuehrtAus.intern (e := memSetup) (t := t) (c := c) (s := s) (u := frame.advance c s))
    | some token =>
      simpa only [schrittPlan, schrittSpur, interior, successor, h, Option.elim, Option.map,
          Option.toList] using
        (FuehrtAus.ruecknahmeAbschliessen (e := memSetup) (t := t) (c := c) (s := s)
          (u := frame.advance c s) token)
  | flushIoSpace name =>
    cases h : (MemInstruction.flushIoSpace name).abschluss s c with
    | none =>
      simpa only [schrittPlan, schrittSpur, interior, successor, h, Option.elim, Option.map,
          Option.toList] using
        (FuehrtAus.intern (e := memSetup) (t := t) (c := c) (s := s) (u := frame.advance c s))
    | some token =>
      simpa only [schrittPlan, schrittSpur, interior, successor, h, Option.elim, Option.map,
          Option.toList] using
        (FuehrtAus.ruecknahmeAbschliessen (e := memSetup) (t := t) (c := c) (s := s)
          (u := frame.advance c s) token)
  | _ => exact .intern

theorem vollzug (op : MemInstruction) (frame : MemFrame) (t : Nat) (c : Kontext) (s : MemState) :
    FuehrtSchrittAus memSetup t c s (op.interior frame c s) (op.schrittPlan s c)
      (op.schrittSpur s c) (op.successor frame t c s) := by
  refine ⟨?_, ?_, [], op.successor frame t c s, op.ausfuehrung frame t c s, ?_, ?_⟩
  · cases op <;> constructor <;> rfl
  · intro l hl
    change l ∈ [] at hl
    exact (List.not_mem_nil hl).elim
  · rw [graphEreignisse_schrittSpur, graph_successor]
    exact Speicherfolge.nil _
  · cases op <;> rfl

theorem vollzugGenau {target} {op : MemInstruction} {t : Nat} {c : Kontext}
    {s u : MemState} {w : PUnit} {p : Plan} {trace : SchrittSpur Nat UInt8} {next : MemState}
    {frame : MemFrame} (evaluate : op.evaluate target s c = some frame)
    (rule : op.step target c s w [p] u) (execute : FuehrtSchrittAus memSetup t c s u p trace next) :
    trace = op.schrittSpur s c ∧ next = op.successor frame t c s := by
  obtain ⟨computed, eval, plans, rfl⟩ := rule
  have exactFrame := Option.some.inj (eval.symm.trans evaluate)
  subst computed
  cases (List.cons.inj plans).1
  obtain ⟨_, _, locks, v, action, memory, successor⟩ := execute
  obtain ⟨rfl, outside, rfl⟩ := action.bestimmt (op.ausfuehrung frame t c s)
  rw [outside, graphEreignisse_schrittSpur] at memory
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
  · rw [successor, graph, ← op.graph_successor frame t c s]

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

def memLoadedStart (k : Katalog) (start : AussenStart) (physicalCores : Nat)
    (virtHost : Option MemVirtHost := none) (iommu : Option (IommuDiscovery k) := none) : MemState :=
  let d := memBoot start.regions (start.assignment 0) (some k) virtHost (some physicalCores)
    (iommu.map IommuDiscovery.load)
  { Zustand.start d.lokal d.status d.kerne d.rechte memSetup.initial (.leer (medium start)) with
    buchung := memStartBooking start
    iommu := iommu.map ((d.lokal entryContext).startIommu) }

def memProgram (k : Katalog) (code : List MemInstruction)
    (virtHost : Option MemVirtHost := none) (iommu : Option (IommuDiscovery k) := none) : MemUnit :=
  let target := k.plattform.ziel
  let ioLoad := iommu.map IommuDiscovery.load
  { katalog := k
    bild := image
    einrichtung := memSetup
    system := ⟨MemInstruction.rule target, fun s c => memHead target code s c iommu.isSome,
      fun s c => memHead target code s c iommu.isSome = none, fun _ _ _ => False, iommu.isSome⟩
    startdaten := fun start =>
      memBoot start.regions (start.assignment 0) (some k) virtHost (virtHost.map MemVirtHost.coreCount) ioLoad
    startmedium := medium
    laden := fun start load =>
      if load.starts 0 = some 0 ∧ load.bytes 0 = some 0 then
        some (memLoadedStart k start load.kernzahl virtHost iommu)
      else none
    lokalerBezug := Eq
    stotterLaenge := fun _ => 0
    quelltabellen := ⟨.leer, fun _ _ _ => False⟩
    startbuchung := memStartBooking
    startIommu := fun d => iommu.map ((d.lokal entryContext).startIommu) }

/-- The loaded frame takes its core count from the same environment that justifies the run. -/
theorem memProgram_geladen {k : Katalog} {code : List MemInstruction} {h : Katalog.Umgebung} {start : AussenStart}
    {virtHost : Option MemVirtHost} {iommu : Option (IommuDiscovery k)} (hardware : Hardware k h)
    (allowed : (memProgram k code virtHost iommu).ZulStart h start) :
    (memProgram k code virtHost iommu).laden start (h.lade image) =
      some (memLoadedStart k start h.kernzahl virtHost iommu) := by
  have valid : image.gueltig h.ziel := hardware.ziel.symm ▸ allowed.1
  have row := hardware.lader image valid
  have starts : (h.lade image).starts 0 = some 0 := lader_start row 0
  have byte : (h.lade image).bytes 0 = some 0 := (row.2.1 0 0 rfl).2
  change (if (h.lade image).starts 0 = some 0 ∧ (h.lade image).bytes 0 = some 0 then
    some (memLoadedStart k start h.kernzahl virtHost iommu) else none) = _
  rw [if_pos ⟨starts, byte⟩]

theorem memKontextSchrittGenau {k : Katalog} {code : List MemInstruction} {hw : HwLauf}
    {virtHost : Option MemVirtHost} {iommu : Option (IommuDiscovery k)}
    {t : Nat} {s next : MemState} {c : Kontext} {w : PUnit} {trace : SchrittSpur Nat UInt8}
    (step : ImplSchritt memSetup (memProgram k code virtHost iommu).system k hw t s (.kontext c w, trace) next) :
    ∃ op frame, (memProgram k code virtHost iommu).system.kopf s c = some op ∧
      op.evaluate k.plattform.ziel s c = some frame ∧
      trace = op.schrittSpur s c ∧ next = op.successor frame t c s := by
  cases step with
  | kontext _ _ rule execute =>
    obtain ⟨op, head, impl⟩ := rule
    obtain ⟨frame, eval, _, _⟩ := (show _ from impl)
    obtain ⟨traceEq, successor⟩ := MemInstruction.vollzugGenau
      (target := k.plattform.ziel) (op := op) (w := w) eval impl execute
    exact ⟨op, frame, head, eval, traceEq, successor⟩

theorem MemInstruction.successor_physicalCores (op : MemInstruction) (frame : MemFrame)
    (t : Nat) (c d : Kontext) (s : MemState) :
    ((op.successor frame t c s).lokal d).physicalCores = (s.lokal d).physicalCores := by
  rw [op.successor_lokal frame t c s]
  exact (op.interior_loader frame c d s).2.1

/-- A running memory frame keeps its catalogue count. Restart enters with no mapped memory and
    disables shootdown completion until there is a loaded physical topology. -/
theorem memPhysicalCores_amSchnitt {k : Katalog} {code : List MemInstruction}
    {virtHost : Option MemVirtHost} {h : Katalog.Umgebung}
    {run : Lauf (memProgram k code virtHost)} (real : Laeufe (memProgram k code virtHost) h run)
    {t : Nat} {s : MemState} (atCut : run.zeit.zustand t = some s) :
    (s.lokal entryContext).physicalCores = some h.kernzahl ∨
      (s.lokal entryContext).physicalCores = some 0 := by
  induction t generalizing s with
  | zero =>
    rw [real.anfang] at atCut
    change (memProgram k code virtHost).laden run.start (h.lade image) = some s at atCut
    rw [memProgram_geladen (k := k) (code := code) real.1 real.2.2.1] at atCut
    cases Option.some.inj atCut
    exact Or.inl (by simp only [memLoadedStart, memBoot, Zustand.start, ↓reduceIte])
  | succ t ih =>
    have tick := run.zeit.takt t
    rw [atCut] at tick
    cases before : run.zeit.zustand t with
    | none =>
      rw [before] at tick
      cases tick with
      | wartet _ equal _ => cases equal
      | schritt _ took => cases took
    | some prev =>
      rw [before] at tick
      cases tick with
      | wartet _ equal _ =>
        cases Option.some.inj equal
        exact ih before
      | schritt _ took =>
        cases took with
        | schritt step =>
          cases step with
          | kontext quiet ready rule carried =>
            obtain ⟨_, frame, _, _, _, rfl⟩ :=
              memKontextSchrittGenau (.kontext quiet ready rule carried)
            rw [MemInstruction.successor_physicalCores]
            exact ih before
          | antwort _ delivered =>
            obtain ⟨_, _, _, installed⟩ := delivered
            rw [installed]
            exact ih (s := prev) before
          | interrupt _ delivered =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, installed⟩ := delivered
            rw [installed]
            exact ih (s := prev) before
          | absturz crash =>
            rw [crash.genau.2]
            apply Or.inr
            change ((memBoot [] (some 0) (physicalCores := some 0)).lokal entryContext).physicalCores = _
            simp only [memBoot, ↓reduceIte]
          | iommu dma =>
            rw [dma.lokal]
            exact ih before

def memUnit (k : Katalog) (op : MemInstruction) : MemUnit := memProgram k [op]

def memSafetyUnit (k : Katalog) (op : MemInstruction) :
    Sicherheit.Einheit PUnit Nat UInt8 PUnit MemFrame PUnit PUnit PUnit MemInstruction :=
  ⟨memUnit k op, []⟩

end Gabbro.Core.Ast.LowLevel
