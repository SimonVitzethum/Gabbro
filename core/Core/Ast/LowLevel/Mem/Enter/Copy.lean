module

public import Core.Ast.LowLevel.Mem.GuestMachine

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

inductive GuestCopyDirection where
  | fromGuest
  | toGuest

def GuestCopyDirection.guestRight : GuestCopyDirection → Speicherdienst
  | .fromGuest => .read
  | .toGuest => .write

def GuestCopyDirection.hostRight : GuestCopyDirection → Speicherdienst
  | .fromGuest => .write
  | .toGuest => .read

/-- The destination of the fault edge is a checked instruction position. The host
    buffer is a region slot resolved at elaboration, with a byte offset in the region. -/
structure GuestCopySpan where
  direction : GuestCopyDirection
  vm : Nat
  guestAddress : Nat
  count : Nat
  buffer : Nat
  bufferOffset : Nat
  faultPc : Nat

structure BoundGuestCopySpan where
  entry : VirtEntry
  region : MemRegion

/-- Resolve the VM and the buffer in the acting frame. The VM's installed table
    and the backing of the named host region are obtained in the current state. -/
def GuestCopySpan.bind (copy : GuestCopySpan) (z : ZielDaten) (s : MemState)
    (c : Kontext) : Option BoundGuestCopySpan := do
  let frame := s.lokal c
  if MemFrame.virtCoreReady s c then
    let (core, _) ← frame.virtHost
    let vm ← frame.vms[copy.vm]?
    let entry ← bindVirtEntry z s c core vm.space vm.config
    let region ← heldMemRegion z s c copy.buffer
    if frame.virtSupported z vm.config &&
        decide (copy.guestAddress + copy.count ≤ 2 ^ vm.config.guestPhysicalBits ∧
          region.extent.von + copy.bufferOffset + copy.count ≤ region.extent.bis) then
      some ⟨entry, region⟩
    else none
  else none

/-- The host byte uses the region in the written operand and its booked backing.
    Every effect must satisfy the binding in the state in which it commits. -/
def GuestCopySpan.HostByte (copy : GuestCopySpan) (s : MemState) (c : Kontext)
    (span : BoundGuestCopySpan) (offset : Nat) (access : GuestByteAccess) (location : Nat) : Prop :=
  let physical := span.region.extent.von + copy.bufferOffset + offset
  offset < copy.count ∧ access.right = copy.direction.hostRight ∧
    span.region.extent.enthaelt ⟨physical, physical + 1⟩ ∧
    (∃ handle, guestMachineSetup.speicherGriff s c location = some handle ∧
      handle ∈ span.region.backing) ∧
    GuestMachineByteRight s c access physical location

/-- The guest endpoint uses the recorded target and current stage-two generation.
    A translated hardware address alone does not give authority to emit an event. -/
def GuestCopySpan.GuestByte (copy : GuestCopySpan) (z : ZielDaten) (s : MemState)
    (c : Kontext) (span : BoundGuestCopySpan) (offset : Nat) (access : GuestByteAccess)
    (location : Nat) : Prop :=
  offset < copy.count ∧ access.right = copy.direction.guestRight ∧
    ∃ physical generation,
      span.entry.translated z (copy.guestAddress + offset) access.right = .ok (physical, generation) ∧
      GuestMachineByteRight s c access physical location

def GuestCopyDirection.checkAccess : GuestCopyDirection → GuestByteAccess × GuestByteAccess
  | .fromGuest => (.read 0, .write 0)
  | .toGuest => (.write 0, .read 0)

/-- Preflight requires one authorized pair at every offset before the copy may
    start. The membership witnesses name locations, never the values to be read. -/
def GuestCopySpan.Preflight (copy : GuestCopySpan) (z : ZielDaten) (s : MemState)
    (c : Kontext) (span : BoundGuestCopySpan) : Prop :=
  ∀ offset, offset < copy.count →
    ∃ guestLocation hostLocation,
      copy.GuestByte z s c span offset copy.direction.checkAccess.1 guestLocation ∧
      copy.HostByte s c span offset copy.direction.checkAccess.2 hostLocation

def GuestCopyBindAussage : Prop :=
  ∀ {copy : GuestCopySpan} {z : ZielDaten} {s : MemState} {c : Kontext} {span : BoundGuestCopySpan},
    copy.bind z s c = some span →
    ∃ (core : Nat) (host : MemVirtHost) (vm : MemVm),
      MemFrame.virtCoreReady s c = true ∧
      (s.lokal c).virtHost = some (core, host) ∧
      (s.lokal c).vms[copy.vm]? = some vm ∧
      bindVirtEntry z s c core vm.space vm.config = some span.entry ∧
      heldMemRegion z s c copy.buffer = some span.region ∧
      (s.lokal c).virtSupported z vm.config = true ∧
      ∀ offset, offset < copy.count →
        copy.guestAddress + offset < 2 ^ vm.config.guestPhysicalBits ∧
        span.region.extent.enthaelt
          ⟨span.region.extent.von + copy.bufferOffset + offset,
            span.region.extent.von + copy.bufferOffset + offset + 1⟩

theorem guestCopyBind : GuestCopyBindAussage := by
  intro copy z s c span bound
  unfold GuestCopySpan.bind at bound
  split at bound
  · rename_i ready
    obtain ⟨⟨core, host⟩, selected, bound⟩ := Option.bind_eq_some_iff.mp bound
    obtain ⟨vm, installed, bound⟩ := Option.bind_eq_some_iff.mp bound
    obtain ⟨entry, table, bound⟩ := Option.bind_eq_some_iff.mp bound
    obtain ⟨region, buffer, bound⟩ := Option.bind_eq_some_iff.mp bound
    split at bound
    · rename_i checked
      obtain ⟨support, inRange⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨guestBound, hostBound⟩ := decide_eq_true_eq.mp inRange
      cases Option.some.inj bound
      refine ⟨core, host, vm, ready, selected, installed, table, buffer, support, ?_⟩
      intro offset inside
      refine ⟨by omega, ?_⟩
      change region.extent.von ≤ region.extent.von + copy.bufferOffset + offset ∧
        region.extent.von + copy.bufferOffset + offset < region.extent.von + copy.bufferOffset + offset + 1 ∧
        region.extent.von + copy.bufferOffset + offset + 1 ≤ region.extent.bis
      omega
    · cases bound
  · cases bound

/-- The graph step records the actual accessed byte, while the local frame
    retains the copy cursor and any data read so far. -/
noncomputable def installGuestCopyByte (s : MemState) (c : Kontext) (frame : MemFrame)
    (byte : Nat) : MemState :=
  { bookGuestByte s c byte with lokal := Function.update s.lokal c frame }

theorem guestCopyByte_executes {s c} (frame : MemFrame) (access : GuestByteAccess)
    (byte t : Nat) {events graph}
    (memory : Speicherfolge s.initial (.kontext c) s.graph [access.label byte] events graph) :
    FuehrtSchrittAus guestMachineSetup t c s (installGuestCopyByte s c frame byte)
      (access.plan byte) ⟨events, []⟩ { installGuestCopyByte s c frame byte with graph := graph } :=
  GuestByteAccess.executeWith_iff.mpr
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, memory⟩

inductive GuestCopyByteAction where
  | source (offset : Nat) (value : UInt8) (location : Nat)
  | destination (offset : Nat) (value : UInt8) (location : Nat)

def GuestCopyByteAction.location : GuestCopyByteAction → Nat
  | .source _ _ location | .destination _ _ location => location

def GuestCopyByteAction.access : GuestCopyByteAction → GuestByteAccess
  | .source _ value _ => .read value
  | .destination _ value _ => .write value

def GuestCopyByteAction.decision (copy : GuestCopySpan) : GuestCopyByteAction → GuestDecision
  | .source offset value location => .byte (copy.guestAddress + offset) (.read value) location
  | .destination offset value location => .byte (copy.guestAddress + offset) (.write value) location

def GuestCopySpan.Source (copy : GuestCopySpan) (z : ZielDaten) (s : MemState)
    (c : Kontext) (span : BoundGuestCopySpan) (offset : Nat) (value : UInt8) (byte : Nat) : Prop :=
  match copy.direction with
  | .fromGuest => copy.GuestByte z s c span offset (.read value) byte
  | .toGuest => copy.HostByte s c span offset (.read value) byte

def GuestCopySpan.Destination (copy : GuestCopySpan) (z : ZielDaten) (s : MemState)
    (c : Kontext) (span : BoundGuestCopySpan) (offset : Nat) (value : UInt8) (byte : Nat) : Prop :=
  match copy.direction with
  | .fromGuest => copy.HostByte s c span offset (.write value) byte
  | .toGuest => copy.GuestByte z s c span offset (.write value) byte

/-- The endpoint is rebound in each rule. Only a read's actual graph value can
    enter the snapshot. An authorized write consumes the next saved value. -/
inductive GuestCopySpan.ByteStep (copy : GuestCopySpan) (z : ZielDaten) (s : MemState) (c : Kontext) :
    GuestCopyProgress → GuestCopyByteAction → Plan → GuestCopyProgress → Prop where
  | read {span snapshotRev value location}
      (bound : copy.bind z s c = some span)
      (access : copy.Source z s c span snapshotRev.length value location)
      (graph : s.SpeicherGut → ∃ events nextGraph,
        Speicherfolge s.initial (.kontext c) s.graph [(.read value : GuestByteAccess).label location]
          events nextGraph) :
      copy.ByteStep z s c (.reading snapshotRev) (.source snapshotRev.length value location)
        ((.read value : GuestByteAccess).plan location) (.reading (value :: snapshotRev))
  | write {span offset snapshot value location}
      (bound : copy.bind z s c = some span)
      (saved : snapshot[offset]? = some value)
      (access : copy.Destination z s c span offset value location)
      (graph : s.SpeicherGut → ∃ events nextGraph,
        Speicherfolge s.initial (.kontext c) s.graph [(.write value : GuestByteAccess).label location]
          events nextGraph) :
      copy.ByteStep z s c (.writing offset snapshot) (.destination offset value location)
        ((.write value : GuestByteAccess).plan location) (.writing (offset + 1) snapshot)

theorem GuestCopySpan.ByteStep.execute {copy : GuestCopySpan} {z s c progress}
    {action : GuestCopyByteAction} {p next}
    (step : copy.ByteStep z s c progress action p next)
    (frame : MemFrame) (t : Nat) (good : s.SpeicherGut) :
    ∃ trace after, FuehrtSchrittAus guestMachineSetup t c s
      (installGuestCopyByte s c frame action.location) p trace after := by
  cases step with
  | read _ _ record =>
    obtain ⟨events, graph, memory⟩ := record good
    exact ⟨⟨events, []⟩, _, guestCopyByte_executes frame (.read _) _ t memory⟩
  | write _ _ _ record =>
    obtain ⟨events, graph, memory⟩ := record good
    exact ⟨⟨events, []⟩, _, guestCopyByte_executes frame (.write _) _ t memory⟩

/-- A completed read history only records source actions. The caller supplies
    the actual machine state at each step, with the saved bytes carried forward. -/
inductive GuestCopySpan.ReadHistory (copy : GuestCopySpan) (z : ZielDaten) (c : Kontext) :
    List UInt8 → List Nat → List UInt8 → Prop where
  | nil (snapshot : List UInt8) : copy.ReadHistory z c snapshot [] snapshot
  | cons {s snapshot value location offsets final}
      (byte : copy.ByteStep z s c (.reading snapshot) (.source snapshot.length value location)
        ((.read value : GuestByteAccess).plan location) (.reading (value :: snapshot)))
      (rest : copy.ReadHistory z c (value :: snapshot) offsets final) :
      copy.ReadHistory z c snapshot (snapshot.length :: offsets) final

def GuestCopySingleFetchAussage : Prop :=
  ∀ {copy : GuestCopySpan} {z c} {snapshot : List UInt8} {offsets : List Nat} {final : List UInt8},
    copy.ReadHistory z c snapshot offsets final →
    offsets.Nodup ∧ ∀ offset ∈ offsets, snapshot.length ≤ offset

theorem guestCopySingleFetch : GuestCopySingleFetchAussage := by
  intro copy z c snapshot offsets final read
  induction read with
  | nil =>
    exact ⟨List.nodup_nil, fun _ inOffsets => (List.not_mem_nil inOffsets).elim⟩
  | @cons _ snapshot _ _ offsets _ _ _ later =>
    obtain ⟨distinct, lower⟩ := later
    constructor
    · refine List.nodup_cons.mpr ⟨?_, distinct⟩
      intro repeated
      have exceeds : snapshot.length + 1 ≤ snapshot.length := lower _ repeated
      omega
    · intro offset found
      rcases List.mem_cons.mp found with rfl | found
      · exact Nat.le_refl _
      · have exceeds : snapshot.length + 1 ≤ offset := lower _ found
        omega

inductive GuestCopyOutcome where
  | running (progress : GuestCopyProgress)
  | complete
  | fault

def MemFrame.activeGuestCopy (frame : MemFrame) : Option GuestCopyProgress :=
  match frame.result with
  | some (.vmCopyRunning site progress) => if site = frame.pc then some progress else none
  | _ => none

def GuestCopySpan.active (copy : GuestCopySpan) (frame : MemFrame) : Option GuestCopyProgress := do
  let progress ← frame.activeGuestCopy
  match progress with
  | .reading snapshot => if snapshot.length ≤ copy.count then some progress else none
  | .writing offset snapshot =>
    if offset ≤ copy.count ∧ snapshot.length = copy.count then some progress else none

def GuestCopySpan.resultFrame (copy : GuestCopySpan) (frame : MemFrame) : GuestCopyOutcome → MemFrame
  | .running progress => { frame with result := some (.vmCopyRunning frame.pc progress) }
  | .complete => { frame with pc := frame.pc + 1, result := some .vmCopied }
  | .fault => { frame with pc := copy.faultPc, result := some .vmCopyFault }

def GuestCopySpan.update (copy : GuestCopySpan) (s : MemState) (c : Kontext)
    (outcome : GuestCopyOutcome) : MemState :=
  { s with lokal := Function.update s.lokal c (copy.resultFrame (s.lokal c) outcome) }

/-- The source is checked before the first read and rechecked at the next
    access. A completed collection can only enter the writing phase once. -/
inductive GuestCopySpan.AdministrativeStep (copy : GuestCopySpan) (z : ZielDaten) (s : MemState)
    (c : Kontext) : Option GuestCopyProgress → GuestCopyOutcome → Prop where
  | begin {span}
      (bound : copy.bind z s c = some span) (admitted : copy.Preflight z s c span) :
      copy.AdministrativeStep z s c none (.running (.reading []))
  | initialFault
      (unavailable : ¬ ∃ span, copy.bind z s c = some span ∧ copy.Preflight z s c span) :
      copy.AdministrativeStep z s c none .fault
  | beginWriting {snapshotRev : List UInt8} (finished : snapshotRev.length = copy.count) :
      copy.AdministrativeStep z s c (some (.reading snapshotRev))
        (.running (.writing 0 snapshotRev.reverse))
  | sourceFault {snapshotRev : List UInt8}
      (pending : snapshotRev.length < copy.count)
      (unavailable : ¬ ∃ span location, copy.bind z s c = some span ∧
        copy.Source z s c span snapshotRev.length 0 location) :
      copy.AdministrativeStep z s c (some (.reading snapshotRev)) .fault
  | finish {snapshot : List UInt8} {offset : Nat}
      (atEnd : offset = copy.count) (complete : snapshot.length = copy.count) :
      copy.AdministrativeStep z s c (some (.writing offset snapshot)) .complete
  | destinationFault {snapshot : List UInt8} {offset : Nat} {value : UInt8}
      (saved : snapshot[offset]? = some value) (pending : offset < copy.count)
      (unavailable : ¬ ∃ span location, copy.bind z s c = some span ∧
        copy.Destination z s c span offset value location) :
      copy.AdministrativeStep z s c (some (.writing offset snapshot)) .fault

theorem GuestCopySpan.AdministrativeStep.bestimmt {copy : GuestCopySpan} {z s c progress next next'}
    (left : copy.AdministrativeStep z s c progress next)
    (right : copy.AdministrativeStep z s c progress next') : next = next' := by
  cases left with
  | begin bound admitted =>
    cases right with
    | begin _ _ => rfl
    | initialFault unavailable => exact (unavailable ⟨_, bound, admitted⟩).elim
  | initialFault unavailable =>
    cases right with
    | begin bound admitted => exact (unavailable ⟨_, bound, admitted⟩).elim
    | initialFault _ => rfl
  | beginWriting finished =>
    cases right with
    | beginWriting _ => rfl
    | sourceFault pending _ => rw [finished] at pending; exact (Nat.lt_irrefl _ pending).elim
  | sourceFault pending unavailable =>
    cases right with
    | beginWriting finished => rw [finished] at pending; exact (Nat.lt_irrefl _ pending).elim
    | sourceFault _ _ => rfl
  | finish ended complete =>
    cases right with
    | finish _ _ => rfl
    | destinationFault _ pending _ => rw [ended] at pending; exact (Nat.lt_irrefl _ pending).elim
  | destinationFault saved pending unavailable =>
    cases right with
    | finish ended _ => rw [ended] at pending; exact (Nat.lt_irrefl _ pending).elim
    | destinationFault _ _ _ => rfl

theorem GuestCopySpan.ByteStep.bestimmt {copy : GuestCopySpan} {z s c progress}
    {action action' : GuestCopyByteAction} {p p' next next'}
    (left : copy.ByteStep z s c progress action p next)
    (right : copy.ByteStep z s c progress action' p' next')
    (choice : action.decision copy = action'.decision copy) :
    action = action' ∧ p = p' ∧ next = next' := by
  cases left with
  | read _ _ _ =>
    cases right with
    | read _ _ _ =>
      obtain ⟨_, access, loc⟩ := GuestDecision.byte.inj choice
      cases GuestByteAccess.read.inj access
      cases loc
      exact ⟨rfl, rfl, rfl⟩
  | write _ _ _ _ =>
    cases right with
    | write _ _ _ _ =>
      obtain ⟨_, access, loc⟩ := GuestDecision.byte.inj choice
      cases GuestByteAccess.write.inj access
      cases loc
      exact ⟨rfl, rfl, rfl⟩

/-- The copy stays at its source instruction between byte accesses and uses
    the same plans and address bookings as other guest-capable steps. -/
def GuestCopySpan.step (copy : GuestCopySpan) (z : ZielDaten) (c : Kontext)
    (s : MemState) (choice : Sum PUnit.{1} GuestDecision) (plans : List Plan) (next : MemState) : Prop :=
  let frame := s.lokal c
  match choice with
  | .inl _ => ∃ outcome, copy.AdministrativeStep z s c (copy.active frame) outcome ∧
      plans = [plan] ∧ next = copy.update s c outcome
  | .inr w => ∃ progress action p after,
      copy.active frame = some progress ∧ action.decision copy = w ∧
      copy.ByteStep z s c progress action p after ∧ plans = [p] ∧
      next = installGuestCopyByte s c (copy.resultFrame frame (.running after)) action.location

theorem GuestCopySpan.step_bestimmt (copy : GuestCopySpan) (z : ZielDaten) :
    Ideal.RegelBestimmt (⟨copy.step z, copy.step z⟩ : Regel MemState Plan (Sum PUnit GuestDecision)) := by
  intro c s choice plans plans' next next' left right
  cases choice with
  | inl ordinary =>
    obtain ⟨outcome, step, rfl, rfl⟩ := left
    obtain ⟨outcome', step', rfl, rfl⟩ := right
    cases step.bestimmt step'
    exact ⟨rfl, rfl⟩
  | inr decision =>
    obtain ⟨progress, action, p, after, active, chosen, step, rfl, rfl⟩ := left
    obtain ⟨progress', action', p', after', active', chosen', step', rfl, rfl⟩ := right
    cases Option.some.inj (active.symm.trans active')
    obtain ⟨rfl, rfl, rfl⟩ := step.bestimmt step' (chosen.trans chosen'.symm)
    exact ⟨rfl, rfl⟩

theorem GuestCopySpan.ByteStep.authorized {copy : GuestCopySpan} {z s c progress action p next}
    {W F : Type} (E : Einheit PUnit Nat UInt8 PUnit MemFrame PUnit PUnit W F)
    (setup : E.einrichtung = guestMachineSetup)
    (step : copy.ByteStep z s c progress action p next) : Annahme.Befugt E s c p := by
  cases step with
  | read _ source _ =>
    cases direction : copy.direction with
    | fromGuest =>
      simp only [GuestCopySpan.Source, direction] at source
      obtain ⟨_, _, physical, _, _, authority⟩ := source
      exact guestMachineByte_local authority E setup
    | toGuest =>
      simp only [GuestCopySpan.Source, direction] at source
      exact guestMachineByte_local source.2.2.2.2 E setup
  | write _ _ destination _ =>
    cases direction : copy.direction with
    | fromGuest =>
      simp only [GuestCopySpan.Destination, direction] at destination
      exact guestMachineByte_local destination.2.2.2.2 E setup
    | toGuest =>
      simp only [GuestCopySpan.Destination, direction] at destination
      obtain ⟨_, _, physical, _, _, authority⟩ := destination
      exact guestMachineByte_local authority E setup

end Gabbro.Core.Ast.LowLevel
