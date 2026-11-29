module

public import Core.Ast.LowLevel.Mem.Enter.CopyReach
import Core.Ast.LowLevel.Mem.Enter.Reach
import Core.Ziel.Korrektheit.Beweise2.ZugriffSchrittExistiert

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text
open Ziel.Korrektheit.ZugriffSchritt (speicherzug_schreiben_existiert)

def GuestCopyFaultErfuellbarAussage : Prop :=
  ∀ direction : GuestCopyDirection,
    ∃ (k : Katalog) (h : Katalog.Umgebung) (unit : VirtUnit) (start : AussenStart) (hw : HwLauf)
      (scope : GuestScope) (tree : GuestTree) (codePrefix : List MemInstruction) (s faulted : MemState),
      let c := entryContext
      let copy : GuestCopySpan := ⟨direction, 0, 0, 4097, 2, 0, codePrefix.length + 2⟩
      let op : GuestProgramInstruction := .inr (.copyVm copy)
      let suffix := [op, .inl (.tlbVerdraengen 0 0 0), .inl (.tlbVerdraengen 0 0 1)]
      let E := guestProgram k (codePrefix.map Sum.inl ++ suffix) (some (MemVirtHost.ofUnit h unit))
      let choice : SchrittWahl GuestProgramChoice × SchrittSpur Nat UInt8 :=
        (.kontext c (.inl ()), ⟨[], []⟩)
      Hardware k h ∧ VirtUnitAussage k h unit ∧ E.ZulStart h start ∧ hw.konform k h ∧
      Annahme.Akzeptiert E ∧ E.laden start (h.lade E.bild) = some (I.startzustand E start).2 ∧
      GuestParse tree.print tree ∧ elaborateGuest scope tree = some (.copyVm copy) ∧
      E.system.IErreichbar (I.startzustand E start).2 s ∧ E.system.ImplErreichbar (I.startzustand E start).2 s ∧
      E.system.kopf s c = some op ∧
      I.Schritt E.einrichtung E.system k hw codePrefix.length s choice faulted ∧
      ImplSchritt E.einrichtung E.system k hw codePrefix.length s choice faulted ∧
      (faulted.lokal c).pc = copy.faultPc ∧ (faulted.lokal c).result = some .vmCopyFault ∧
      faulted.graph = s.graph ∧ faulted.buchung = s.buchung ∧ copy.faultPc ≠ codePrefix.length + 1

private def copyVmName : Identifier := keywordName 'v' [] (by decide) (by intro _ absent; cases absent)
private def copyBufferName : Identifier := keywordName 'b' [] (by decide) (by intro _ absent; cases absent)
private def copyFaultName : Identifier := keywordName 'f' [] (by decide) (by intro _ absent; cases absent)

private def copyScope (handler : Nat) : GuestScope where
  memory :=
    { regionen := [copyVmName, copyFaultName, copyBufferName]
      raeume := []
      marken := []
      vmNames := [copyVmName] }
  vcpuNames := []
  faultTargets := [(copyFaultName, handler)]

private theorem elaboratesCopy (direction : GuestCopyDirection) (length handler : Nat) :
    elaborateGuest (copyScope handler) (.copyVm direction copyVmName 0 length copyBufferName copyFaultName) =
      some (.copyVm ⟨direction, 0, 0, length, 2, 0, handler⟩) := rfl

theorem guestCopyFault_erfuellbar : GuestCopyFaultErfuellbarAussage := by
  intro direction
  obtain ⟨k, h, unit, start, hw, codePrefix, s, entry, hardware, hardwareRow, admits, conform, reached,
    runs, live, atCopy, initialResult, _, opportunity, _, _, _, buffer, _, _, _, _, _⟩ := guestCopySetup_erfuellbar
  let c := entryContext
  let copy : GuestCopySpan := ⟨direction, 0, 0, 4097, 2, 0, codePrefix.length + 2⟩
  let op : GuestProgramInstruction := .inr (.copyVm copy)
  let host := some (MemVirtHost.ofUnit h unit)
  let suffix : List GuestProgramInstruction := [op, .inl (.tlbVerdraengen 0 0 0), .inl (.tlbVerdraengen 0 0 1)]
  let E := guestProgram k (codePrefix.map Sum.inl ++ suffix) host
  let scope := copyScope (codePrefix.length + 2)
  let tree := GuestTree.copyVm direction copyVmName 0 4097 copyBufferName copyFaultName
  let faulted := copy.update s c .fault
  have head : E.system.kopf s c = some op := by
    have site : (codePrefix.map (Sum.inl : MemInstruction → GuestProgramInstruction) ++ suffix)[(s.lokal c).pc]? =
        some op := by
      rw [atCopy, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]
      rfl
    have running : s.status c = .laeuft := live
    simp only [E, guestProgram, guestProgramHead, running, if_pos (show c = entryContext from rfl),
      site, op, GuestInstruction.enabled, if_true]
  have current : copy.active (s.lokal c) = none := by
    have result : (s.lokal c).result = some (.vm 0) := initialResult
    simp only [GuestCopySpan.active, MemFrame.activeGuestCopy, result, Option.bind_eq_bind, Option.bind_none]
  have denied : ¬ ∃ span, copy.bind k.plattform.ziel s c = some span ∧ copy.Preflight k.plattform.ziel s c span := by
    rintro ⟨span, binding, _⟩
    obtain ⟨_, _, _, _, _, _, _, held, _, bounds⟩ := guestCopyBind binding
    have same := Option.some.inj (buffer.symm.trans held)
    have covered := (bounds 4096 (by change 4096 < 4097; omega)).2
    rw [← same] at covered
    change 8192 ≤ 8192 + 0 + 4096 ∧ 8192 + 0 + 4096 < 8192 + 0 + 4096 + 1 ∧
      8192 + 0 + 4096 + 1 ≤ 12288 at covered
    omega
  have admin : copy.AdministrativeStep k.plattform.ziel s c (copy.active (s.lokal c)) .fault := by
    rw [current]
    exact .initialFault denied
  have step : copy.step k.plattform.ziel c s (.inl ()) [plan] faulted := ⟨.fault, admin, rfl, rfl⟩
  have ready : KannSchreiten hw codePrefix.length c s := ⟨0, (opportunity _).1, runs, live⟩
  have execute : FuehrtSchrittAus E.einrichtung codePrefix.length c s faulted plan ⟨[], []⟩ faulted :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ absent => (List.not_mem_nil absent).elim, [], faulted, .intern, .nil _, rfl⟩
  obtain ⟨ideal, implementation⟩ := guestProgramReach_host suffix reached
  refine ⟨k, h, unit, start, hw, scope, tree, codePrefix, s, faulted, hardware, hardwareRow, admits,
    conform, guestProgramAkzeptiert _ _ _ hardware.katalog, memProgram_geladen (code := codePrefix) hardware admits,
    guestPrint tree, elaboratesCopy direction 4097 (codePrefix.length + 2), ideal, implementation, head,
    .kontext (opportunity _).2 ready ⟨op, head, step⟩ execute,
    .kontext (opportunity _).2 ready ⟨op, head, step⟩ execute, ?_, ?_, rfl, rfl, ?_⟩
  · change (faulted.lokal c).pc = codePrefix.length + 2
    simp only [faulted, GuestCopySpan.update, GuestCopySpan.resultFrame, Function.update_self, copy]
  · change (faulted.lokal c).result = some .vmCopyFault
    simp only [faulted, GuestCopySpan.update, GuestCopySpan.resultFrame, Function.update_self]
  · change codePrefix.length + 2 ≠ codePrefix.length + 1
    omega

/-- The same observed choices and byte events occur at corresponding cuts of
    the ideal and implementation runs. -/
inductive GuestCopyPath (E : GuestMemUnit) (run : HwLauf) (c : Kontext) :
    Nat → MemState → List (GuestProgramChoice × SchrittSpur Nat UInt8) → MemState → Prop where
  | nil (cut : Nat) (s : MemState) : GuestCopyPath E run c cut s [] s
  | cons {cut s step choice trace later last}
      (ideal : I.Schritt E.einrichtung E.system E.katalog run cut s (.kontext c choice, trace) step)
      (impl : ImplSchritt E.einrichtung E.system E.katalog run cut s (.kontext c choice, trace) step)
      (tail : GuestCopyPath E run c (cut + 1) step later last) :
      GuestCopyPath E run c cut s ((choice, trace) :: later) last

private theorem copyMachineSteps {k code host} {copy : GuestCopySpan} {hw : HwLauf} {t c s w p u trace next}
    (head : (guestProgram k code host).system.kopf s c = some (.inr (.copyVm copy)))
    (stable : (hw.angebot t).crash = false) (ready : KannSchreiten hw t c s)
    (rule : copy.step k.plattform.ziel c s w [p] u)
    (execution : FuehrtSchrittAus guestMachineSetup t c s u p trace next) :
    let E := guestProgram k code host
    I.Schritt E.einrichtung E.system k hw t s (.kontext c w, trace) next ∧
    ImplSchritt E.einrichtung E.system k hw t s (.kontext c w, trace) next :=
  ⟨.kontext stable ready ⟨_, head, rule⟩ execution, .kontext stable ready ⟨_, head, rule⟩ execution⟩

private theorem copyInternalExecution {t c s} (copy : GuestCopySpan) (outcome : GuestCopyOutcome) :
    FuehrtSchrittAus guestMachineSetup t c s (copy.update s c outcome) plan ⟨[], []⟩
      (copy.update s c outcome) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun _ absent => (List.not_mem_nil absent).elim, [], _, .intern, .nil _, rfl⟩

private theorem copyEndpointsStable {copy : GuestCopySpan} {z : ZielDaten} {s : MemState} {c : Kontext}
    (result : Option MemResult)
    (booked : Nat → Option Sicherheit.Adresse) (graph : SpeicherGraph Nat UInt8) :
    let changed : MemState :=
      { s with
        lokal := Function.update s.lokal c { s.lokal c with result }
        graph := graph
        buchung := { s.buchung with adresse := booked } }
    copy.bind z changed c = copy.bind z s c ∧
    (∀ access physical location,
      GuestMachineByteRight changed c access physical location ↔ GuestMachineByteRight s c access physical location) ∧
    ∀ location, guestMachineSetup.speicherGriff changed c location = guestMachineSetup.speicherGriff s c location := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [GuestCopySpan.bind, MemFrame.virtCoreReady, MemFrame.virtSupported,
      heldMemRegion, MemFrame.unreserved, MemRegion.live, bindVirtEntry, stageTwoReady,
      stageTwoTableReady, MemFrame.stageTwoPageReady, MemFrame.covered, Function.update_self]
    <;> rfl
  · intro access physical location
    simp only [GuestMachineByteRight, GuestByteBinding, guestMachineSetup, guestMemSetup,
      Einrichtung.Zugriff, guestByteHandle, MemRegion.live, Function.update_self] <;> rfl
  · intro location
    simp only [guestMachineSetup, guestMemSetup, guestByteHandle, MemRegion.live, Function.update_self] <;> rfl

def copyReadLocation : GuestCopyDirection → Nat
  | .fromGuest => guestByte 1 0
  | .toGuest => guestByte 2 0

def copyWriteLocation : GuestCopyDirection → Nat
  | .fromGuest => guestByte 2 0
  | .toGuest => guestByte 1 0

def GuestCopySuccessErfuellbarAussage : Prop :=
  ∀ direction : GuestCopyDirection,
    ∃ (k : Katalog) (h : Katalog.Umgebung) (unit : VirtUnit) (start : AussenStart) (hw : HwLauf)
      (scope : GuestScope) (tree : GuestTree) (codePrefix : List MemInstruction) (s final : MemState)
      (value : UInt8) (read write : SchrittSpur Nat UInt8) (readGraph : SpeicherGraph Nat UInt8),
      let c := entryContext
      let copy : GuestCopySpan := ⟨direction, 0, 0, 1, 2, 0, codePrefix.length + 1⟩
      let op : GuestProgramInstruction := .inr (.copyVm copy)
      let E := guestProgram k (codePrefix.map Sum.inl ++ [op]) (some (MemVirtHost.ofUnit h unit))
      let quiet : GuestProgramChoice × SchrittSpur Nat UInt8 := (.inl (), ⟨[], []⟩)
      let source : GuestProgramChoice := .inr (.byte 0 (.read value) (copyReadLocation direction))
      let destination : GuestProgramChoice := .inr (.byte 0 (.write value) (copyWriteLocation direction))
      Hardware k h ∧ VirtUnitAussage k h unit ∧ E.ZulStart h start ∧ hw.konform k h ∧
      Annahme.Akzeptiert E ∧ E.laden start (h.lade E.bild) = some (I.startzustand E start).2 ∧
      GuestParse tree.print tree ∧ elaborateGuest scope tree = some (.copyVm copy) ∧
      E.system.IErreichbar (I.startzustand E start).2 s ∧ E.system.ImplErreichbar (I.startzustand E start).2 s ∧
      E.system.kopf s c = some op ∧
      GuestCopyPath E hw c codePrefix.length s [quiet, (source, read), quiet, (destination, write), quiet] final ∧
      Speicherfolge s.initial (.kontext c) s.graph [(.read value : GuestByteAccess).label (copyReadLocation direction)]
        read.speicher readGraph ∧
      Speicherfolge s.initial (.kontext c) readGraph [(.write value : GuestByteAccess).label (copyWriteLocation direction)]
        write.speicher final.graph ∧
      (final.lokal c).pc = codePrefix.length + 1 ∧ (final.lokal c).result = some .vmCopied ∧
      copy.ReadHistory k.plattform.ziel c [] [0] [value]

theorem guestCopySuccess_erfuellbar : GuestCopySuccessErfuellbarAussage := by
  intro direction
  obtain ⟨k, h, unit, start, hw, codePrefix, s, entry, hardware, hardwareRow, admits, conform, reached,
    runs, live, atCopy, initialResult, graphGood, opportunity, _, _, _, _, bufferHandle,
    readyToBind, authority, translatesRead, translatesWrite⟩ := guestCopySetup_erfuellbar
  let c := entryContext
  let z := k.plattform.ziel
  let copy : GuestCopySpan := ⟨direction, 0, 0, 1, 2, 0, codePrefix.length + 1⟩
  let op : GuestProgramInstruction := .inr (.copyVm copy)
  let host := some (MemVirtHost.ofUnit h unit)
  let E := guestProgram k (codePrefix.map Sum.inl ++ [op]) host
  let scope := copyScope (codePrefix.length + 1)
  let tree := GuestTree.copyVm direction copyVmName 0 1 copyBufferName copyFaultName
  let buf : MemRegion := ⟨⟨8192, 12288⟩, [⟨2, 0⟩]⟩
  let bound : BoundGuestCopySpan := ⟨entry, buf⟩
  have oneByte : copy.count = 1 := rfl
  have directionOfCopy : copy.direction = direction := rfl
  have startPc : (s.lokal c).pc = codePrefix.length := atCopy
  have startResult : (s.lokal c).result = some (.vm 0) := initialResult
  have bind : copy.bind z s c = some bound := readyToBind direction
  have inBuffer : buf.extent.enthaelt ⟨8192, 8193⟩ := by
    change 8192 ≤ 8192 ∧ 8192 < 8193 ∧ 8193 ≤ 12288
    omega
  have guestRead {state} (value : UInt8)
      (allowed : GuestMachineByteRight state c (.read value) 4096 (guestByte 1 0))
      (d : direction = .fromGuest) : copy.GuestByte z state c bound 0 (.read value) (guestByte 1 0) :=
    ⟨Nat.zero_lt_succ _, by simp only [copy, d, GuestCopyDirection.guestRight, GuestByteAccess.right],
      4096, 0, translatesRead, allowed⟩
  have guestWrite {state} (value : UInt8)
      (allowed : GuestMachineByteRight state c (.write value) 4096 (guestByte 1 0))
      (d : direction = .toGuest) : copy.GuestByte z state c bound 0 (.write value) (guestByte 1 0) :=
    ⟨Nat.zero_lt_succ _, by simp only [copy, d, GuestCopyDirection.guestRight, GuestByteAccess.right],
      4096, 0, translatesWrite, allowed⟩
  have hostByte {state : MemState} (access : GuestByteAccess)
      (right : access.right = direction.hostRight)
      (accessRight : GuestMachineByteRight state c access 8192 (guestByte 2 0))
      (handle : guestMachineSetup.speicherGriff state c (guestByte 2 0) = some ⟨2, 0⟩) :
      copy.HostByte state c bound 0 access (guestByte 2 0) :=
    ⟨Nat.zero_lt_succ _, right, inBuffer, ⟨⟨2, 0⟩, handle, List.Mem.head _⟩, accessRight⟩
  have preflight : copy.Preflight z s c bound := by
    intro offset permitted
    have zero : offset = 0 := by change offset < 1 at permitted; omega
    subst offset
    cases d : direction with
    | fromGuest =>
      simp only [directionOfCopy.trans d, GuestCopyDirection.checkAccess]
      exact ⟨guestByte 1 0, guestByte 2 0, guestRead (state := s) 0 (authority _).1 d,
        hostByte (state := s) (.write 0) (by rw [d]; rfl) (authority _).2 bufferHandle⟩
    | toGuest =>
      simp only [directionOfCopy.trans d, GuestCopyDirection.checkAccess]
      exact ⟨guestByte 1 0, guestByte 2 0, guestWrite (state := s) 0 (authority _).1 d,
        hostByte (state := s) (.read 0) (by rw [d]; rfl) (authority _).2 bufferHandle⟩
  have atHead {state : MemState} (pc : (state.lokal c).pc = codePrefix.length)
      (running : state.status c = .laeuft) : E.system.kopf state c = some op := by
    have site : (codePrefix.map (Sum.inl : MemInstruction → GuestProgramInstruction) ++ [op])[(state.lokal c).pc]? =
        some op := by
      rw [pc, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]
      rfl
    simp only [E, guestProgram, guestProgramHead, running, if_pos (show c = entryContext from rfl),
      site, op, GuestInstruction.enabled, if_true]
  let entered := copy.update s c (.running (.reading []))
  have enterRule : copy.step z c s (.inl ()) [plan] entered := by
    refine ⟨.running (.reading []), ?_, rfl, rfl⟩
    have fresh : copy.active (s.lokal c) = none := by
      simp only [GuestCopySpan.active, MemFrame.activeGuestCopy, startResult, Option.bind_eq_bind, Option.bind_none]
    rw [fresh]
    exact .begin bind preflight
  have enterExec := copyInternalExecution (t := codePrefix.length) (c := c) (s := s) copy (.running (.reading []))
  have enterStep := copyMachineSteps (atHead atCopy live) (opportunity _).2
    ⟨0, (opportunity _).1, runs, live⟩ enterRule enterExec
  have enterStable := copyEndpointsStable (copy := copy) (z := z) (s := s) (c := c)
    (some (.vmCopyRunning (s.lokal c).pc (.reading []))) s.buchung.adresse s.graph
  have enterBind : copy.bind z entered c = some bound := enterStable.1.trans bind
  have enteredPc : (entered.lokal c).pc = codePrefix.length := by
    simp only [entered, GuestCopySpan.update, GuestCopySpan.resultFrame, Function.update_self, startPc]
  have enteredMode : copy.active (entered.lokal c) = some (.reading []) := by
    simp only [entered, GuestCopySpan.update, GuestCopySpan.resultFrame, Function.update_self,
      GuestCopySpan.active, MemFrame.activeGuestCopy, if_pos rfl, Option.bind_eq_bind, Option.bind_some,
      List.length_nil, Nat.zero_le] <;> rfl
  let readLocation := copyReadLocation direction
  let writeLocation := copyWriteLocation direction
  obtain ⟨value, readEvents, readGraph, readMemory⟩ :=
    speicherzug_existiert s.initial (.kontext c) graphGood.1 graphGood.2 .lesen readLocation .na 0
      (fun impossible => by cases impossible)
  have readSource : copy.Source z entered c bound 0 value readLocation := by
    have guestOK := (enterStable.2.1 (.read value) 4096 (guestByte 1 0)).mpr (authority _).1
    have hostOK := (enterStable.2.1 (.read value) 8192 (guestByte 2 0)).mpr (authority _).2
    have handle := (enterStable.2.2 (guestByte 2 0)).trans bufferHandle
    cases d : direction with
    | fromGuest =>
      simpa only [GuestCopySpan.Source, directionOfCopy.trans d, readLocation, d, copyReadLocation] using
        guestRead (state := entered) value guestOK d
    | toGuest =>
      simpa only [GuestCopySpan.Source, directionOfCopy.trans d, readLocation, d, copyReadLocation] using
        hostByte (state := entered) (.read value) (by rw [d]; rfl) hostOK handle
  let readFrame := copy.resultFrame (entered.lokal c) (.running (.reading [value]))
  let readInterior := installGuestCopyByte entered c readFrame readLocation
  let readAfter := { readInterior with graph := readGraph }
  let readAction := GuestCopyByteAction.source 0 value readLocation
  have readByte : copy.ByteStep z entered c (.reading []) readAction
      ((.read value : GuestByteAccess).plan readLocation) (.reading [value]) :=
    .read enterBind readSource (fun _ => ⟨readEvents, readGraph, readMemory⟩)
  have readRule : copy.step z c entered (.inr (readAction.decision copy))
      [(.read value : GuestByteAccess).plan readLocation] readInterior :=
    ⟨.reading [], readAction, _, .reading [value], enteredMode, rfl, readByte, rfl, rfl⟩
  have readStep := copyMachineSteps (atHead enteredPc live) (opportunity _).2
    ⟨0, (opportunity _).1, runs, live⟩ readRule
    (show FuehrtSchrittAus guestMachineSetup (codePrefix.length + 1) c entered readInterior
      ((.read value : GuestByteAccess).plan readLocation) ⟨readEvents, []⟩ readAfter from
      guestCopyByte_executes readFrame (.read value) readLocation (codePrefix.length + 1) readMemory)
  have readStable := copyEndpointsStable (copy := copy) (z := z) (s := entered) (c := c)
    (some (.vmCopyRunning (entered.lokal c).pc (.reading [value])))
    (bookGuestByte entered c readLocation).buchung.adresse readGraph
  have readPc : (readAfter.lokal c).pc = codePrefix.length := by
    simp only [readAfter, readInterior, installGuestCopyByte, readFrame, GuestCopySpan.resultFrame,
      Function.update_self, enteredPc]
  have readMode : copy.active (readAfter.lokal c) = some (.reading [value]) := by
    simp only [readAfter, readInterior, installGuestCopyByte, readFrame, GuestCopySpan.resultFrame,
      Function.update_self, GuestCopySpan.active, MemFrame.activeGuestCopy, if_pos rfl,
      Option.bind_eq_bind, Option.bind_some, List.length_cons, List.length_nil, oneByte, Nat.le_refl] <;> rfl
  let writing := copy.update readAfter c (.running (.writing 0 [value]))
  have snapshotRule : copy.step z c readAfter (.inl ()) [plan] writing := by
    refine ⟨.running (.writing 0 [value]), ?_, rfl, rfl⟩
    rw [readMode]
    exact .beginWriting rfl
  have snapshotStep := copyMachineSteps (atHead readPc live) (opportunity _).2
    ⟨0, (opportunity _).1, runs, live⟩ snapshotRule
    (copyInternalExecution (t := codePrefix.length + 2) copy (.running (.writing 0 [value])))
  have writePc : (writing.lokal c).pc = codePrefix.length := by
    simp only [writing, GuestCopySpan.update, GuestCopySpan.resultFrame, Function.update_self, readPc]
  have writeMode : copy.active (writing.lokal c) = some (.writing 0 [value]) := by
    simp only [writing, GuestCopySpan.update, GuestCopySpan.resultFrame, Function.update_self,
      GuestCopySpan.active, MemFrame.activeGuestCopy, if_pos rfl, Option.bind_eq_bind, Option.bind_some,
      List.length_cons, List.length_nil, oneByte, Nat.zero_le, and_self, if_true] <;> rfl
  have writeStable := copyEndpointsStable (copy := copy) (z := z) (s := readAfter) (c := c)
    (some (.vmCopyRunning (readAfter.lokal c).pc (.writing 0 [value]))) readAfter.buchung.adresse readGraph
  have writeBind : copy.bind z writing c = some bound := writeStable.1.trans (readStable.1.trans enterBind)
  have readGood := readMemory.viele.gut graphGood.1 graphGood.2
  obtain ⟨writeEvents, writeGraph, writeMemory⟩ :=
    speicherzug_schreiben_existiert s.initial (.kontext c) readGood.1 readGood.2 writeLocation .na value
  have writeDestination : copy.Destination z writing c bound 0 value writeLocation := by
    have holds (physical location : Nat) :
        GuestMachineByteRight s c (.write value) physical location →
          GuestMachineByteRight writing c (.write value) physical location :=
      fun right => (writeStable.2.1 _ physical location).mpr
        ((readStable.2.1 _ physical location).mpr ((enterStable.2.1 _ physical location).mpr right))
    have handle := (writeStable.2.2 (guestByte 2 0)).trans
      ((readStable.2.2 (guestByte 2 0)).trans ((enterStable.2.2 (guestByte 2 0)).trans bufferHandle))
    cases d : direction with
    | fromGuest =>
      simpa only [GuestCopySpan.Destination, directionOfCopy.trans d, writeLocation, d, copyWriteLocation] using
        hostByte (state := writing) (.write value) (by rw [d]; rfl) (holds _ _ (authority _).2) handle
    | toGuest =>
      simpa only [GuestCopySpan.Destination, directionOfCopy.trans d, writeLocation, d, copyWriteLocation] using
        guestWrite (state := writing) value (holds _ _ (authority _).1) d
  let writeFrame := copy.resultFrame (writing.lokal c) (.running (.writing 1 [value]))
  let writeInterior := installGuestCopyByte writing c writeFrame writeLocation
  let writeAfter := { writeInterior with graph := writeGraph }
  let writeAction := GuestCopyByteAction.destination 0 value writeLocation
  have writeRule : copy.step z c writing (.inr (writeAction.decision copy))
      [(.write value : GuestByteAccess).plan writeLocation] writeInterior :=
    ⟨.writing 0 [value], writeAction, _, .writing 1 [value], writeMode, rfl,
      .write writeBind rfl writeDestination (fun _ => ⟨writeEvents, writeGraph, writeMemory⟩), rfl, rfl⟩
  have writeStep := copyMachineSteps (atHead writePc live) (opportunity _).2
    ⟨0, (opportunity _).1, runs, live⟩ writeRule
    (show FuehrtSchrittAus guestMachineSetup (codePrefix.length + 3) c writing writeInterior
      ((.write value : GuestByteAccess).plan writeLocation) ⟨writeEvents, []⟩ writeAfter from
      guestCopyByte_executes writeFrame (.write value) writeLocation (codePrefix.length + 3) writeMemory)
  have writtenPc : (writeAfter.lokal c).pc = codePrefix.length := by
    simp only [writeAfter, writeInterior, installGuestCopyByte, writeFrame, GuestCopySpan.resultFrame,
      Function.update_self, writePc]
  have writtenMode : copy.active (writeAfter.lokal c) = some (.writing 1 [value]) := by
    simp only [writeAfter, writeInterior, installGuestCopyByte, writeFrame, GuestCopySpan.resultFrame,
      Function.update_self, GuestCopySpan.active, MemFrame.activeGuestCopy, if_pos rfl,
      Option.bind_eq_bind, Option.bind_some, List.length_cons, List.length_nil, oneByte, Nat.le_refl, and_self,
      if_true] <;> rfl
  let final := copy.update writeAfter c .complete
  have finishRule : copy.step z c writeAfter (.inl ()) [plan] final := by
    refine ⟨.complete, ?_, rfl, rfl⟩
    rw [writtenMode]
    exact .finish rfl rfl
  have finishStep := copyMachineSteps (atHead writtenPc live) (opportunity _).2
    ⟨0, (opportunity _).1, runs, live⟩ finishRule
    (copyInternalExecution (t := codePrefix.length + 4) copy .complete)
  obtain ⟨ideal, implementation⟩ := guestProgramReach_host [op] reached
  refine ⟨k, h, unit, start, hw, scope, tree, codePrefix, s, final, value, ⟨readEvents, []⟩, ⟨writeEvents, []⟩,
    readGraph, hardware, hardwareRow, admits, conform, guestProgramAkzeptiert _ _ _ hardware.katalog,
    memProgram_geladen (code := codePrefix) hardware admits, guestPrint tree,
    elaboratesCopy direction 1 (codePrefix.length + 1), ideal, implementation, atHead atCopy live,
    .cons enterStep.1 enterStep.2 (.cons readStep.1 readStep.2
      (.cons snapshotStep.1 snapshotStep.2 (.cons writeStep.1 writeStep.2 (.cons finishStep.1 finishStep.2 (.nil _ _))))),
    readMemory, writeMemory, ?_, ?_, .cons readByte (.nil _)⟩
  · change (final.lokal c).pc = codePrefix.length + 1
    simp only [final, GuestCopySpan.update, GuestCopySpan.resultFrame, Function.update_self, writtenPc]
  · change (final.lokal c).result = some .vmCopied
    simp only [final, GuestCopySpan.update, GuestCopySpan.resultFrame, Function.update_self]

end Gabbro.Core.Ast.LowLevel
