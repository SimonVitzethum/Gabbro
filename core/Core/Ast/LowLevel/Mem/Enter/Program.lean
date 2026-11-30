module

public import Core.Ast.LowLevel.Mem.GuestMachine
public import Core.Ast.LowLevel.Mem.Enter.Interrupt
public import Core.Ast.LowLevel.Mem.Enter.CopyProgress
public import Core.Ast.LowLevel.Mem.Enter.Nested.Machine
import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol
public import Core.Ast.LowLevel.Iommu.Assign.AssignVmDevice

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- The core operation accepts locally scoped VM and vCPU identities. -/
inductive GuestInstruction where
  | enterVm (vmId cpuId : Nat)
  | injectInterrupt (vmId cpuId : Nat) (vector : UInt32)
  | copyVm (copy : GuestCopySpan)
  | createNestedVcpu (vmId cpuId pc width : Nat)
  | enterNestedVm (vmId cpuId : Nat)
  | assignVmDevice (device : Objekt) (vmId : Nat)

abbrev GuestProgramInstruction := Sum MemInstruction GuestInstruction
abbrev GuestProgramChoice := Sum PUnit GuestDecision
abbrev GuestMemUnit :=
  Maschine.Einheit PUnit Nat UInt8 PUnit MemFrame PUnit PUnit GuestProgramChoice GuestProgramInstruction

def GuestProgramInstruction.host? : GuestProgramInstruction → Option MemInstruction
  | .inl host => some host
  | .inr _ => none

def checkedGuestHostOp (z : ZielDaten) (s : MemState) (c : Kontext) (op : MemInstruction) :
    Option GuestProgramInstruction :=
  if (op.evaluate z s c).isSome then some (.inl op) else none

def guestProgramRule (z : ZielDaten) :
    GuestProgramInstruction → Regel MemState Plan GuestProgramChoice
  | .inl op =>
    let step := fun c s w plans next => match w with
      | .inl ordinary => op.step z c s ordinary plans next
      | .inr _ => False
    ⟨step, step⟩
  | .inr (.enterVm vmId cpuId) =>
    let step := fun c s w plans next => match w with
      | .inl _ => False
      | .inr guest => guestMachineStep z vmId cpuId c s guest plans next
    ⟨step, step⟩
  | .inr (.injectInterrupt vmId cpuId vector) =>
    let step := fun c s w plans next => match w with
      | .inl _ => injectInterruptStep z vmId cpuId vector c s plans next
      | .inr _ => False
    ⟨step, step⟩
  | .inr (.copyVm copy) => ⟨copy.step z, copy.step z⟩
  | .inr (.createNestedVcpu vmId cpuId pc width) =>
    let step := fun c s w plans next => match w with
      | .inl _ => createNestedVcpuStep z vmId cpuId pc width c s plans next
      | .inr _ => False
    ⟨step, step⟩
  | .inr (.enterNestedVm vmId cpuId) =>
    ⟨nestedGuestProgramStep z vmId cpuId, nestedGuestProgramStep z vmId cpuId⟩
  | .inr (.assignVmDevice device vmId) =>
    let step := fun c s w plans next => match w with
      | .inl _ => assignVmDeviceStep z device vmId c s plans next
      | .inr _ => False
    ⟨step, step⟩

def GuestInstruction.enabled (z : ZielDaten) (s : MemState) (c : Kontext) : GuestInstruction → Bool
  | .enterVm vmId cpuId => (guestMachineLaunch z s c vmId cpuId).isSome
  | .injectInterrupt vmId cpuId vector => (enqueueVirtualInterrupt z s c vmId cpuId vector).isSome
  | .copyVm _ => true
  | .createNestedVcpu vmId cpuId pc width => (evaluateNestedVcpu z s c vmId cpuId pc width).isSome
  | .enterNestedVm vmId cpuId => (nestedGuestLaunch z s c vmId cpuId).isSome
  | .assignVmDevice device vmId => (evaluateAssignVmDevice z s c device vmId).isSome

def guestProgramHead (z : ZielDaten) (lookup : Nat → Option GuestProgramInstruction)
    (s : MemState) (c : Kontext) : Option GuestProgramInstruction :=
  match s.status c with
  | .ruht | .beendet _ => none
  | .laeuft =>
    let frame := s.lokal c
    if c = entryContext then
      match lookup frame.pc with
      | none => none
      | some (.inl op) => (op.dispatch frame).bind (checkedGuestHostOp z s c)
      | some (.inr instruction) =>
        if GuestInstruction.enabled z s c instruction then some (.inr instruction) else none
    else
      (memHandlerHeadFor (fun pc => (lookup pc).bind GuestProgramInstruction.host?) s c).bind
        (checkedGuestHostOp z s c)

theorem guestProgramHead_checked {z lookup s c instruction}
    (head : guestProgramHead z lookup s c = some (.inr instruction)) :
    GuestInstruction.enabled z s c instruction = true := by
  have hostCannotEnter {host : Option MemInstruction}
      (took : host.bind (checkedGuestHostOp z s c) = some (.inr instruction)) : False := by
    obtain ⟨op, _, evaluated⟩ := Option.bind_eq_some_iff.mp took
    unfold checkedGuestHostOp at evaluated
    split at evaluated <;> cases evaluated
  unfold guestProgramHead at head
  cases running : s.status c with
  | ruht | beendet => rw [running] at head; cases head
  | laeuft =>
    by_cases entry : c = entryContext
    · simp only [running, if_pos entry] at head
      cases site : lookup (s.lokal c).pc with
      | none => rw [site] at head; cases head
      | some op =>
        cases op with
        | inl host =>
          rw [site] at head
          exact (hostCannotEnter head).elim
        | inr op =>
          rw [site] at head
          change (if GuestInstruction.enabled z s c op then some (.inr op) else none) =
            (some (.inr instruction) : Option GuestProgramInstruction) at head
          split at head
          · rename_i ready
            cases Sum.inr.inj (Option.some.inj head)
            exact ready
          · cases head
    · simp only [running, if_neg entry] at head
      exact (hostCannotEnter head).elim

theorem guestProgramHead_launch {z lookup s c vmId cpuId}
    (head : guestProgramHead z lookup s c = some (.inr (.enterVm vmId cpuId))) :
    ∃ launch, guestMachineLaunch z s c vmId cpuId = some launch := by
  have ready := guestProgramHead_checked head
  change (guestMachineLaunch z s c vmId cpuId).isSome = true at ready
  exact Option.isSome_iff_exists.mp ready

/-- The guest's choices are independent of low inputs. The low-level host fragment can
    inspect them within its compartment, and has no release or public output form. -/
def guestCompartment : Beobachtung.Etikett := {0}

/-- The host and guest use the same machine, graph, boot booking and loader. The instruction
    type preserves the closed fragment used by results quantified over host-only programs. -/
def guestProgram (k : Katalog) (code : List GuestProgramInstruction)
    (virtHost : Option MemVirtHost) : GuestMemUnit :=
  let boot := memProgram k [] virtHost
  let head := guestProgramHead k.plattform.ziel (fun pc => code[pc]?)
  { katalog := boot.katalog
    bild := boot.bild
    einrichtung := guestMachineSetup
    system := ⟨guestProgramRule k.plattform.ziel, head, fun s c => head s c = none, fun _ _ _ => False, false⟩
    startdaten := boot.startdaten
    startmedium := boot.startmedium
    laden := boot.laden
    lokalerBezug := Eq
    stotterLaenge := fun _ => 0
    quelltabellen := boot.quelltabellen
    etiketten := { ort := fun _ => guestCompartment, ende := fun _ => guestCompartment }
    fluss := { lokal := fun _ => .ganz guestCompartment, kontrolle := fun _ => guestCompartment }
    startbuchung := boot.startbuchung }

theorem guestProgramRule_bestimmt (z : ZielDaten) (op : GuestProgramInstruction) :
    Ideal.RegelBestimmt (guestProgramRule z op) := by
  intro c s w plans plans' next next' left right
  rcases op with op | guest
  · cases w with
    | inl ordinary =>
      obtain ⟨frame, eval, rfl, rfl⟩ := (show MemInstruction.step z op c s ordinary plans next from left)
      obtain ⟨frame', eval', rfl, rfl⟩ := (show MemInstruction.step z op c s ordinary plans' next' from right)
      cases Option.some.inj (eval.symm.trans eval')
      exact ⟨rfl, rfl⟩
    | inr _ => exact False.elim left
  · cases guest with
    | enterVm vmId cpuId =>
      cases w with
      | inl _ => exact False.elim left
      | inr choice => exact guestMachineRule_bestimmt z vmId cpuId c s choice plans plans' next next' left right
    | injectInterrupt vmId cpuId vector =>
      cases w with
      | inl _ =>
        obtain ⟨frame, eval, rfl, rfl⟩ :=
          (show injectInterruptStep z vmId cpuId vector c s plans next from left)
        obtain ⟨frame', eval', rfl, rfl⟩ :=
          (show injectInterruptStep z vmId cpuId vector c s plans' next' from right)
        cases Option.some.inj (eval.symm.trans eval')
        exact ⟨rfl, rfl⟩
      | inr _ => exact False.elim left
    | copyVm copy => exact copy.step_bestimmt z c s w plans plans' next next' left right
    | createNestedVcpu vmId cpuId pc width =>
      cases w with
      | inl _ =>
        obtain ⟨frame, eval, rfl, rfl⟩ :=
          (show createNestedVcpuStep z vmId cpuId pc width c s plans next from left)
        obtain ⟨other, eval', rfl, rfl⟩ :=
          (show createNestedVcpuStep z vmId cpuId pc width c s plans' next' from right)
        cases Option.some.inj (eval.symm.trans eval')
        exact ⟨rfl, rfl⟩
      | inr _ => exact False.elim left
    | enterNestedVm vmId cpuId =>
      cases w with
      | inl _ => exact False.elim left
      | inr decision =>
        cases decision <;> try exact False.elim left
        case nested choice =>
          exact nestedGuestRule_bestimmt z vmId cpuId c s choice plans plans' next next' left right
    | assignVmDevice device vmId =>
      cases w with
      | inr _ => exact False.elim left
      | inl _ =>
        obtain ⟨frame, eval, rfl, rfl⟩ :=
          (show assignVmDeviceStep z device vmId c s plans next from left)
        obtain ⟨frame', eval', rfl, rfl⟩ :=
          (show assignVmDeviceStep z device vmId c s plans' next' from right)
        cases Option.some.inj (eval.symm.trans eval')
        exact ⟨rfl, rfl⟩

theorem guestProgramRule_local (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) (op : GuestProgramInstruction) :
    Annahme.RegelLokal (guestProgram k code host) op := by
  intro c s next w p rule
  rcases op with op | guest
  · cases w with
    | inl ordinary =>
      obtain ⟨_, _, eq, _⟩ :=
        (show MemInstruction.step k.plattform.ziel op c s ordinary [p] next from rule)
      cases (List.cons.inj eq).1
      exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
    | inr _ => exact False.elim rule
  · cases guest with
    | enterVm vmId cpuId =>
      cases w with
      | inl _ => exact False.elim rule
      | inr choice =>
        obtain ⟨launch, chosen, _, eq, action⟩ :=
          (show guestMachineStep k.plattform.ziel vmId cpuId c s choice [p] next from rule)
        cases (List.cons.inj eq).1
        cases action with
        | byte _ authority _ => exact guestMachineByte_local authority _ rfl
        | proceed _ | exit _ _ _ =>
          exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
    | injectInterrupt vmId cpuId vector =>
      cases w with
      | inl _ =>
        obtain ⟨_, _, eq, _⟩ :=
          (show injectInterruptStep k.plattform.ziel vmId cpuId vector c s [p] next from rule)
        cases (List.cons.inj eq).1
        exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
      | inr _ => exact False.elim rule
    | copyVm copy =>
      cases w with
      | inl _ =>
        obtain ⟨_, _, list, _⟩ :=
          (show copy.step k.plattform.ziel c s (.inl ()) [p] next from rule)
        cases (List.singleton_inj.mp list)
        exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
      | inr decision =>
        obtain ⟨_, _, _, _, _, _, byte, list, _⟩ :=
          (show copy.step k.plattform.ziel c s (.inr decision) [p] next from rule)
        cases (List.singleton_inj.mp list)
        exact byte.authorized _ rfl
    | createNestedVcpu vmId cpuId pc width =>
      cases w with
      | inl _ =>
        obtain ⟨_, _, eq, _⟩ :=
          (show createNestedVcpuStep k.plattform.ziel vmId cpuId pc width c s [p] next from rule)
        cases List.singleton_inj.mp eq
        exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
      | inr _ => exact False.elim rule
    | enterNestedVm vmId cpuId =>
      cases w with
      | inl _ => exact False.elim rule
      | inr decision =>
        cases decision <;> try exact False.elim rule
        case nested choice =>
          obtain ⟨_, _, _, eq, action⟩ :=
            (show nestedGuestStep k.plattform.ziel vmId cpuId c s choice [p] next from rule)
          cases List.singleton_inj.mp eq
          exact action.authorized _ rfl
    | assignVmDevice device vmId =>
      cases w with
      | inr _ => exact False.elim rule
      | inl _ =>
        obtain ⟨_, _, eq, _⟩ :=
          (show assignVmDeviceStep k.plattform.ziel device vmId c s [p] next from rule)
        cases (List.cons.inj eq).1
        exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem guestProgramRule_progress (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) (vmId cpuId : Nat) :
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.enterVm vmId cpuId)) := by
  intro s c head
  obtain ⟨launch, ready⟩ := guestProgramHead_launch head
  obtain ⟨_, _, _, _, _, _, _, _, _, pc, _⟩ := guestMachineLaunch_exact.mp ready
  let w := GuestDecision.exit .shutdown .shutdown launch.cpu
  have saved : launch.cpu.SavedImage launch.cpu := ⟨rfl, rfl, rfl, rfl, pc, List.Sublist.refl _⟩
  refine Or.inl ⟨.inr w, [plan], launch.save s c vmId launch.cpu .shutdown, ?_⟩
  exact ⟨launch, plan, ready, rfl, .exit rfl (Nat.two_pow_pos _) saved⟩

theorem injectInterrupt_progress (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) (vmId cpuId : Nat) (vector : UInt32) :
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.injectInterrupt vmId cpuId vector)) := by
  intro s c head
  have ready := guestProgramHead_checked head
  change (enqueueVirtualInterrupt k.plattform.ziel s c vmId cpuId vector).isSome = true at ready
  obtain ⟨frame, evaluate⟩ := Option.isSome_iff_exists.mp ready
  exact Or.inl ⟨.inl (), [plan], frame.advance c s, frame, evaluate, rfl, rfl⟩

theorem copyVm_progress (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) (copy : GuestCopySpan) :
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.copyVm copy)) := by
  intro s c _
  exact Or.inl (guestCopyProgress copy k.plattform.ziel s c)

theorem createNestedVcpu_progress (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) (vmId cpuId pc width : Nat) :
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.createNestedVcpu vmId cpuId pc width)) := by
  intro s c head
  have ready := guestProgramHead_checked head
  change (evaluateNestedVcpu k.plattform.ziel s c vmId cpuId pc width).isSome = true at ready
  obtain ⟨frame, evaluate⟩ := Option.isSome_iff_exists.mp ready
  exact Or.inl ⟨.inl (), [plan], frame.advance c s, frame, evaluate, rfl, rfl⟩

theorem nestedGuest_progress (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) (vmId cpuId : Nat) :
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.enterNestedVm vmId cpuId)) := by
  intro s c head
  have ready := guestProgramHead_checked head
  change (nestedGuestLaunch k.plattform.ziel s c vmId cpuId).isSome = true at ready
  obtain ⟨_, selected⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨choice, plans, next, step⟩ := nestedGuestStep_progress selected
  exact Or.inl ⟨.inr (.nested choice), plans, next, step⟩

theorem assignVmDevice_progress (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) (device : Objekt) (vmId : Nat) :
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.assignVmDevice device vmId)) := by
  intro s c head
  have ready := guestProgramHead_checked head
  simp only [GuestInstruction.enabled] at ready
  change (evaluateAssignVmDevice k.plattform.ziel s c device vmId).isSome = true at ready
  obtain ⟨frame, evaluate⟩ := Option.isSome_iff_exists.mp ready
  exact Or.inl ⟨.inl (), [plan], frame.advance c s, frame, evaluate, rfl, rfl⟩

/-- In a prefix of ordinary instructions, the guest-capable machine selects exactly the same
    host instruction as the host-only machine, including shootdown handlers. -/
theorem guestProgramHead_host {z code s c op}
    (head : memHead z code s c = some op) (suffix : List GuestProgramInstruction) :
    (guestProgramHead z (fun pc => ((code.map Sum.inl) ++ suffix)[pc]?) s c) = some (.inl op) := by
  obtain ⟨running, checked, selected⟩ := memHead_auswahl head
  have atHost {pc : Nat} {i : MemInstruction} (found : code[pc]? = some i) :
      ((code.map Sum.inl) ++ suffix)[pc]? = some (Sum.inl i : GuestProgramInstruction) := by
    have bound : pc < (code.map (Sum.inl : MemInstruction → GuestProgramInstruction)).length := by
      rw [List.length_map]
      exact (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_append_left bound, List.getElem?_map, found, Option.map_some]
  rcases selected with ⟨entry, source, fetched, dispatched⟩ | ⟨other, handler⟩
  · simp only [guestProgramHead, running, if_pos entry, atHost fetched, dispatched, checkedGuestHostOp,
      Option.bind_eq_bind, Option.bind_some, checked, if_true]
  · obtain ⟨name, _, _, _, fetched, _⟩ := memHandlerHead_site handler
    have sameHandler :
        memHandlerHeadFor (fun pc => (((code.map Sum.inl) ++ suffix)[pc]?).bind
          GuestProgramInstruction.host?) s c = some op := by
      cases c <;> try cases handler
      simpa only [memHandlerHead, Bool.not_false, if_true, memHandlerHeadFor, fetched, atHost fetched, Option.bind_eq_bind,
        Option.bind_some, GuestProgramInstruction.host?] using handler
    simp only [guestProgramHead, running, if_neg other]
    rw [sameHandler]
    simp only [Option.bind_some, checkedGuestHostOp, checked, if_true]

end Gabbro.Core.Ast.LowLevel
