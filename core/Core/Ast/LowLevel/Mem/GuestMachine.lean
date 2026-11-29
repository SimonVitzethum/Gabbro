module

public import Core.Ast.LowLevel.Mem.Enter.Nested.Control
public import Core.Ast.LowLevel.Mem.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

/-- The shared machine selects the next guest action. A byte choice supplies the data and
    the graph location to be checked against the current translation and booking. An exit
    carries the reported reason and the saved image; the unit constrains both the neutral
    exit and the host continuation. -/
inductive GuestDecision where
  | byte (address : Nat) (access : GuestByteAccess) (location : Nat)
  | proceed (request : VirtRequest)
  | exit (request : VirtRequest) (reason : VirtExit) (saved : VirtVcpu)
  | nested (choice : NestedGuestDecision)

/-- A composed rule resolves booking authority from the executing context at each cut. -/
def guestMachineSetup : Einrichtung PUnit Nat UInt8 PUnit MemFrame PUnit PUnit :=
  { memSetup with
    speicherObjekt := (guestMemSetup []).speicherObjekt
    speicherGriff := fun s c => (guestMemSetup (s.lokal c).arrivalRegions).speicherGriff s c }

/-- The loader's selected hardware row and a current stage-two binding must both be
    available. No request carries its own table, continuation, or identity. -/
def guestMachineLaunchAtPrivilege (mode : Stufe) (z : ZielDaten) (s : MemState)
    (c : Kontext) (vmId cpuId : Nat) : Option GuestVcpuLaunch := do
  let frame := s.lokal c
  let (core, _) ← frame.virtHost
  let vm ← frame.vms[vmId]?
  let index ← (vm.vcpus.map VirtVcpu.id).idxOf? cpuId
  let cpu ← vm.vcpus[index]?
  if MemFrame.virtCoreReady s c && frame.virtSupported z vm.config &&
      decide (cpu.id = cpuId ∧ cpu.privilege = mode ∧ cpu.pc < 2 ^ cpu.width) then
    let entry ← bindVirtEntry z s c core vm.space vm.config
    some ⟨core, vm, index, cpu, entry⟩
  else none

def guestMachineLaunch := guestMachineLaunchAtPrivilege .system

theorem guestMachineLaunchAtPrivilege_exact {mode z s c vmId cpuId launch} :
    guestMachineLaunchAtPrivilege mode z s c vmId cpuId = some launch ↔
      ∃ host, (s.lokal c).virtHost = some (launch.core, host) ∧
        (s.lokal c).vms[vmId]? = some launch.vm ∧
        (launch.vm.vcpus.map VirtVcpu.id).idxOf? cpuId = some launch.index ∧
        launch.vm.vcpus[launch.index]? = some launch.cpu ∧
        MemFrame.virtCoreReady s c = true ∧ (s.lokal c).virtSupported z launch.vm.config = true ∧
        launch.cpu.id = cpuId ∧ launch.cpu.privilege = mode ∧
        launch.cpu.pc < 2 ^ launch.cpu.width ∧
        bindVirtEntry z s c launch.core launch.vm.space launch.vm.config = some launch.entry := by
  constructor
  · intro run
    unfold guestMachineLaunchAtPrivilege at run
    obtain ⟨⟨core, host⟩, installed, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨vm, selected, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨index, indexed, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨cpu, found, run⟩ := Option.bind_eq_some_iff.mp run
    split at run
    · rename_i checked
      obtain ⟨entry, bound, equal⟩ := Option.bind_eq_some_iff.mp run
      cases Option.some.inj equal
      obtain ⟨pair, valid⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨ready, supported⟩ := Bool.and_eq_true_iff.mp pair
      exact ⟨host, installed, selected, indexed, found, ready, supported,
        (decide_eq_true_eq.mp valid).1, (decide_eq_true_eq.mp valid).2.1,
        (decide_eq_true_eq.mp valid).2.2, bound⟩
    · cases run
  · rintro ⟨host, installed, selected, indexed, found, ready, supported, id, privilege, pc, bound⟩
    have checked : decide (launch.cpu.id = cpuId ∧ launch.cpu.privilege = mode ∧
        launch.cpu.pc < 2 ^ launch.cpu.width) = true := decide_eq_true ⟨id, privilege, pc⟩
    simp only [guestMachineLaunchAtPrivilege, installed, selected, indexed, found, Option.bind_eq_bind,
      Option.bind_some, ready, supported, checked, Bool.and_self, if_true, bound]

theorem guestMachineLaunch_exact {z s c vmId cpuId launch} :
    guestMachineLaunch z s c vmId cpuId = some launch ↔
      ∃ host, (s.lokal c).virtHost = some (launch.core, host) ∧
        (s.lokal c).vms[vmId]? = some launch.vm ∧
        (launch.vm.vcpus.map VirtVcpu.id).idxOf? cpuId = some launch.index ∧
        launch.vm.vcpus[launch.index]? = some launch.cpu ∧
        MemFrame.virtCoreReady s c = true ∧ (s.lokal c).virtSupported z launch.vm.config = true ∧
        launch.cpu.id = cpuId ∧ launch.cpu.privilege = .system ∧
        launch.cpu.pc < 2 ^ launch.cpu.width ∧
        bindVirtEntry z s c launch.core launch.vm.space launch.vm.config = some launch.entry :=
  guestMachineLaunchAtPrivilege_exact

/-- Each guest byte must use its current loader grant. For the source rule the installed
    handle must also carry the booked right for this access. -/
def GuestMachineByteRight (s : MemState) (c : Kontext) (access : GuestByteAccess)
    (physical location : Nat) : Prop :=
  GuestByteBinding (s.lokal c).arrivalRegions s c physical location ∧
    ∃ g, guestMachineSetup.speicherGriff s c location = some g ∧
      s.buchung.haelt c g (match access with
        | .read _ | .execute _ => .lesen
        | .write _ => .schreiben)

open Classical in
/-- Record the byte's address at the ordinal of the real access, after the initial write
    if the graph has no source for this byte yet. -/
noncomputable def bookGuestByte (s : MemState) (c : Kontext) (location : Nat) : MemState :=
  let event := s.graph.ev.length + (if HatQuelle s.graph location then 0 else 1)
  { s with buchung := { s.buchung with
    adresse := Function.update s.buchung.adresse event
      ((guestMachineSetup.speicherGriff s c location).map fun g =>
        ⟨g, (Nat.unpair location).2⟩) } }

/-- A guest stays at the source instruction on each non-exit action. A byte action books
    its access and provides an ordinary memory plan to the shared machine. -/
inductive GuestMachineAction (z : ZielDaten) (vmId : Nat) (s : MemState) (c : Kontext)
    (launch : GuestVcpuLaunch) : GuestDecision → Plan → MemState → Prop where
  | byte {address access location physical generation}
      (translated : launch.entry.perform z (.memory address access.right) =
        .translated physical generation)
      (authority : GuestMachineByteRight s c access physical location)
      (recordable : ∃ events graph, Speicherfolge s.initial (.kontext c) s.graph
        [access.label location] events graph) :
      GuestMachineAction z vmId s c launch (.byte address access location) (access.plan location)
        (bookGuestByte s c location)
  | proceed {request} (continues : launch.entry.perform z request = .proceed) :
      GuestMachineAction z vmId s c launch (.proceed request) plan s
  | exit {request reason saved}
      (exits : launch.entry.permits z request (.exit launch.entry.resumePc reason))
      (wordSized : reason.WordSized)
      (image : launch.cpu.SavedImage saved) :
      GuestMachineAction z vmId s c launch (.exit request reason saved) plan (launch.save s c vmId saved reason)

def guestMachineStep (z : ZielDaten) (vmId cpuId : Nat) (c : Kontext) (s : MemState)
    (w : GuestDecision) (plans : List Plan) (next : MemState) : Prop :=
  ∃ launch p, guestMachineLaunch z s c vmId cpuId = some launch ∧ plans = [p] ∧
    GuestMachineAction z vmId s c launch w p next

def guestMachineRule (z : ZielDaten) (vmId cpuId : Nat) : Regel MemState Plan GuestDecision :=
  ⟨guestMachineStep z vmId cpuId, guestMachineStep z vmId cpuId⟩

theorem guestMachineRule_bestimmt (z : ZielDaten) (vmId cpuId : Nat) :
    Ideal.RegelBestimmt (guestMachineRule z vmId cpuId) := by
  rintro c s w plans plans' next next' ⟨launch, p, ready, rfl, left⟩
    ⟨other, q, ready', rfl, right⟩
  have same : launch = other := Option.some.inj (ready.symm.trans ready')
  subst other
  cases left with
  | byte translated authority recordable =>
    cases right
    exact ⟨rfl, rfl⟩
  | proceed continues =>
    cases right
    exact ⟨rfl, rfl⟩
  | exit exits sized image =>
    cases right with
    | exit _ _ _ => exact ⟨rfl, rfl⟩

theorem guestMachineByte_local {s c access physical location}
    (authority : GuestMachineByteRight s c access physical location)
    {W F : Type} (E : Einheit PUnit Nat UInt8 PUnit MemFrame PUnit PUnit W F)
    (setup : E.einrichtung = guestMachineSetup) :
    Annahme.Befugt E s c (access.plan location) := by
  obtain ⟨binding, g, found, right⟩ := authority
  have booked := binding.booked
  obtain ⟨_, _, _, ⟨g', found', object, valid, loan⟩, _⟩ := binding
  change guestMachineSetup.speicherGriff s c location = some g' at found'
  have same : g' = g := Option.some.inj (found'.symm.trans found)
  subst g'
  have authorized (r) (held : s.buchung.haelt c g r) :
      Annahme.BefugtOrt E s c location r := by
    refine ⟨g, (Nat.unpair location).2, setup.symm ▸ found, ?_, valid, loan, ?_, held⟩
    · rw [setup]
      exact object
    · rw [object]
      exact booked
  cases access with
  | read _ | execute _ =>
    constructor
    · intro _ absent
      exact (List.not_mem_nil absent).elim
    · intro label member
      cases List.mem_singleton.mp member
      exact ⟨authorized .lesen right, fun absent => by cases absent⟩
  | write _ =>
    constructor
    · intro byte member
      cases List.mem_singleton.mp member
      exact authorized .schreiben right
    · intro _ absent
      exact (List.not_mem_nil absent).elim

theorem GuestMachineAction.execute {z vmId s c launch w p u}
    (action : GuestMachineAction z vmId s c launch w p u) (t : Nat) :
    ∃ trace next, FuehrtSchrittAus guestMachineSetup t c s u p trace next := by
  cases action with
  | @byte _ _ location _ _ _ _ recordable =>
    obtain ⟨events, graph, memory⟩ := recordable
    exact ⟨⟨events, []⟩, { bookGuestByte s c location with graph := graph },
      GuestByteAccess.executeWith_iff.mpr ⟨
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, memory⟩⟩
  | proceed _ =>
    exact ⟨⟨[], []⟩, s, ⟨
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ mem => (List.not_mem_nil mem).elim, [], _, .intern, .nil _, rfl⟩⟩
  | @exit request reason saved _ _ _ =>
    exact ⟨⟨[], []⟩, launch.save s c vmId saved reason, ⟨
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ mem => (List.not_mem_nil mem).elim, [], _, .intern, .nil _, rfl⟩⟩

end Gabbro.Core.Ast.LowLevel
