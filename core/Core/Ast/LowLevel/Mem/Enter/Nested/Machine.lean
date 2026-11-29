module

public import Core.Ast.LowLevel.Mem.Enter.Nested.Control
public import Core.Ast.LowLevel.Mem.GuestMachine

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

structure NestedGuestLaunch where
  outer : GuestVcpuLaunch
  control : NestedGuestControl

def nestedGuestLaunch (z : ZielDaten) (s : MemState) (c : Kontext) (vm cpu : Nat) :
    Option NestedGuestLaunch := do
  let outer ← guestMachineLaunchAtPrivilege .hyper z s c vm cpu
  let (_, control) ← outer.vm.nested.find? (fun row => row.1 == cpu)
  some ⟨outer, control⟩

theorem nestedGuestLaunch_outer {z s c vm cpu launch}
    (selected : nestedGuestLaunch z s c vm cpu = some launch) :
    guestMachineLaunchAtPrivilege .hyper z s c vm cpu = some launch.outer := by
  unfold nestedGuestLaunch at selected
  obtain ⟨outer, found, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨⟨_, _⟩, _, same⟩ := Option.bind_eq_some_iff.mp selected
  cases Option.some.inj same
  exact found

def NestedGuestLaunch.update (launch : NestedGuestLaunch) (s : MemState) (c : Kontext)
    (vm : Nat) (control : NestedGuestControl) : MemState :=
  let updated := launch.outer.vm.setNestedControl launch.outer.cpu.id control
  { s with lokal := Function.update s.lokal c { s.lokal c with vms := (s.lokal c).vms.set vm updated } }

def NestedGuestControl.hostMayHandle : NestedGuestControl → VirtRequest → Prop
  | .hypervisor .., _ => True
  | .guest _, .externalInterrupt => True
  | .guest _, _ => False

def NestedGuestControl.guestMayHandle : VirtRequest → Prop
  | .memory .. | .externalInterrupt => False
  | _ => True

def NestedGuestLaunch.executionEntry (launch : NestedGuestLaunch) : VirtEntry :=
  match launch.control with
  | .hypervisor .. => launch.outer.entry
  | .guest child => child.table.entry launch.outer.entry

/-- The choice identifies a single action in the installed virtualisation layer.
    Each byte follows the currently installed outer table to the ordinary RC11 booker. -/
inductive NestedGuestAction (z : ZielDaten) (vm : Nat) (s : MemState) (c : Kontext)
    (launch : NestedGuestLaunch) : NestedGuestDecision → Plan → MemState → Prop where
  | control {command after}
      (checked : NestedGuestControl.Command z launch.control command after)
      (trapped : launch.outer.entry.permits z (.host .virtualizationControl)
        (.exit launch.outer.entry.resumePc (.mandatory .virtualizationControl))) :
      NestedGuestAction z vm s c launch (.control command) plan (launch.update s c vm after)
  | hypervisorByte {child last address access location physical generation}
      (hypervisor : launch.control = .hypervisor child last)
      (translated : launch.outer.entry.translated z address access.right = .ok (physical, generation))
      (authority : GuestMachineByteRight s c access physical location)
      (recordable : ∃ events graph, Speicherfolge s.initial (.kontext c) s.graph
        [access.label location] events graph) :
      NestedGuestAction z vm s c launch (.hypervisorByte address access location) (access.plan location)
        (bookGuestByte s c location)
  | guestByte {child address access location result}
      (guest : launch.control = .guest child)
      (translated : child.table.translate launch.outer.entry z address access.right = .ok result)
      (authority : GuestMachineByteRight s c access result.physical location)
      (recordable : ∃ events graph, Speicherfolge s.initial (.kontext c) s.graph
        [access.label location] events graph) :
      NestedGuestAction z vm s c launch (.guestByte address access location) (access.plan location)
        (bookGuestByte s c location)
  | guestFault {child address right reason saved}
      (guest : launch.control = .guest child)
      (fault : child.table.translate launch.outer.entry z address right = .error (.inner reason))
      (image : child.cpu.SavedImage saved) :
      NestedGuestAction z vm s c launch (.guestFault address right reason saved) plan
        (launch.update s c vm (child.returnToHypervisor saved (.memory address right reason)))
  | guestExit {child request reason saved}
      (guest : launch.control = .guest child)
      (localExit : NestedGuestControl.guestMayHandle request)
      (exits : (child.table.entry launch.outer.entry).permits z request
        (.exit launch.outer.entry.resumePc reason))
      (image : child.cpu.SavedImage saved) :
      NestedGuestAction z vm s c launch (.guestExit request reason saved) plan
        (launch.update s c vm (child.returnToHypervisor saved (.operation reason)))
  | hostFault {child address intermediary right reason saved}
      (guest : launch.control = .guest child)
      (fault : child.table.translate launch.outer.entry z address right = .error (.outer intermediary reason))
      (wordSized : (VirtExit.memoryFault intermediary right reason).WordSized)
      (image : launch.outer.cpu.SavedImage saved) :
      NestedGuestAction z vm s c launch (.hostFault address right reason saved) plan
        (launch.outer.save s c vm saved (.memoryFault intermediary right reason))
  | hostExit {request reason saved}
      (outerExit : launch.control.hostMayHandle request)
      (exits : launch.outer.entry.permits z request (.exit launch.outer.entry.resumePc reason))
      (wordSized : reason.WordSized)
      (image : launch.outer.cpu.SavedImage saved) :
      NestedGuestAction z vm s c launch (.hostExit request reason saved) plan
        (launch.outer.save s c vm saved reason)
  | proceed {request} (continues : launch.executionEntry.perform z request = .proceed) :
      NestedGuestAction z vm s c launch (.proceed request) plan s

theorem NestedGuestAction.graphEq {z vm s c launch choice p next}
    (action : NestedGuestAction z vm s c launch choice p next) : next.graph = s.graph := by
  cases action <;> rfl

theorem NestedGuestAction.stateFrame {z vm s c launch choice p next}
    (action : NestedGuestAction z vm s c launch choice p next) : Zustandsrahmen s next := by
  cases action <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def nestedGuestStep (z : ZielDaten) (vm cpu : Nat) (c : Kontext) (s : MemState)
    (choice : NestedGuestDecision) (plans : List Plan) (next : MemState) : Prop :=
  ∃ launch p, nestedGuestLaunch z s c vm cpu = some launch ∧ plans = [p] ∧
    NestedGuestAction z vm s c launch choice p next

def nestedGuestRule (z : ZielDaten) (vm cpu : Nat) : Regel MemState Plan NestedGuestDecision :=
  ⟨nestedGuestStep z vm cpu, nestedGuestStep z vm cpu⟩

def nestedGuestProgramStep (z : ZielDaten) (vm cpu : Nat) (c : Kontext) (s : MemState)
    (choice : Sum PUnit.{1} GuestDecision) (plans : List Plan) (next : MemState) : Prop :=
  match choice with
  | .inr (.nested step) => nestedGuestStep z vm cpu c s step plans next
  | _ => False

theorem nestedGuestRule_bestimmt (z : ZielDaten) (vm cpu : Nat) :
    Ideal.RegelBestimmt (nestedGuestRule z vm cpu) := by
  rintro c s choice plans plans' next next' ⟨launch, p, selected, rfl, first⟩
    ⟨other, q, selected', rfl, second⟩
  have same := Option.some.inj (selected.symm.trans selected')
  subst other
  cases first with
  | control rule _ =>
    cases second with
    | control rule' _ => rw [rule.deterministic rule']; exact ⟨rfl, rfl⟩
  | hypervisorByte _ _ _ _ => cases second; exact ⟨rfl, rfl⟩
  | guestByte _ _ _ _ => cases second; exact ⟨rfl, rfl⟩
  | guestFault mode _ _ =>
    cases second with
    | guestFault mode' _ _ =>
      cases NestedGuestControl.guest.inj (mode.symm.trans mode')
      exact ⟨rfl, rfl⟩
  | guestExit mode _ _ _ =>
    cases second with
    | guestExit mode' _ _ _ =>
      cases NestedGuestControl.guest.inj (mode.symm.trans mode')
      exact ⟨rfl, rfl⟩
  | hostFault mode translated _ _ =>
    cases second with
    | hostFault mode' translated' _ _ =>
      cases NestedGuestControl.guest.inj (mode.symm.trans mode')
      obtain ⟨rfl, _⟩ := NestedGuestFault.outer.inj (Except.error.inj (translated.symm.trans translated'))
      exact ⟨rfl, rfl⟩
  | hostExit _ _ _ _ | proceed _ => cases second; exact ⟨rfl, rfl⟩

theorem nestedGuestStep_progress {z vm cpu c s launch}
    (selected : nestedGuestLaunch z s c vm cpu = some launch) :
    ∃ choice plans next, nestedGuestStep z vm cpu c s choice plans next := by
  obtain ⟨_, _, _, _, _, _, _, _, _, bounded, _⟩ :=
    guestMachineLaunchAtPrivilege_exact.mp (nestedGuestLaunch_outer selected)
  have image : launch.outer.cpu.SavedImage launch.outer.cpu :=
    ⟨rfl, rfl, rfl, rfl, bounded, List.Sublist.refl _⟩
  have handled : launch.control.hostMayHandle .externalInterrupt := by
    cases launch.control <;> exact True.intro
  exact ⟨.hostExit .externalInterrupt .externalInterrupt launch.outer.cpu, [plan], _, launch, plan, selected,
    rfl, .hostExit handled (VirtEntry.perform_permitted _ _ _) (by change 0 < 2 ^ 64; omega) image⟩

theorem NestedGuestAction.authorized {z vm s c launch choice p next}
    (action : NestedGuestAction z vm s c launch choice p next)
    {W F : Type} (E : Einheit PUnit Nat UInt8 PUnit MemFrame PUnit PUnit W F)
    (setup : E.einrichtung = guestMachineSetup) : Annahme.Befugt E s c p := by
  cases action with
  | hypervisorByte _ _ authority _ | guestByte _ _ authority _ => exact guestMachineByte_local authority E setup
  | control _ _ | guestFault _ _ _ | guestExit _ _ _ _ | hostFault _ _ _ _ | hostExit _ _ _ _ | proceed _ =>
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

end Gabbro.Core.Ast.LowLevel
