module

public import Core.Ast.LowLevel.Mem.GuestMachine
import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- The core operation accepts locally scoped VM and vCPU identities. -/
inductive GuestInstruction where
  | enterVm (vmId cpuId : Nat)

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
      | some (.inr (.enterVm vmId cpuId)) =>
        if (guestMachineLaunch z s c vmId cpuId).isSome then
          some (.inr (.enterVm vmId cpuId))
        else none
    else
      (memHandlerHeadFor (fun pc => (lookup pc).bind GuestProgramInstruction.host?) s c).bind
        (checkedGuestHostOp z s c)

theorem guestProgramHead_launch {z lookup s c vmId cpuId}
    (head : guestProgramHead z lookup s c = some (.inr (.enterVm vmId cpuId))) :
    ∃ launch, guestMachineLaunch z s c vmId cpuId = some launch := by
  have hostCannotEnter {host : Option MemInstruction}
      (took : host.bind (checkedGuestHostOp z s c) = some (.inr (.enterVm vmId cpuId))) : False := by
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
          cases op with
          | enterVm vm cpu =>
            rw [site] at head
            cases ready : guestMachineLaunch z s c vm cpu with
            | none =>
              simp only [ready, Option.isSome_none, Bool.false_eq_true, if_false] at head
              cases head
            | some launch =>
              simp only [ready, Option.isSome_some, if_true] at head
              obtain ⟨rfl, rfl⟩ := GuestInstruction.enterVm.inj (Sum.inr.inj (Option.some.inj head))
              exact ⟨launch, ready⟩
    · simp only [running, if_neg entry] at head
      exact (hostCannotEnter head).elim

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
    system := ⟨guestProgramRule k.plattform.ziel, head, fun s c => head s c = none, fun _ _ _ => False⟩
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
  rcases op with op | ⟨vmId, cpuId⟩ <;> cases w
  · rename_i ordinary
    obtain ⟨frame, eval, rfl, rfl⟩ := (show MemInstruction.step z op c s ordinary plans next from left)
    obtain ⟨frame', eval', rfl, rfl⟩ := (show MemInstruction.step z op c s ordinary plans' next' from right)
    cases Option.some.inj (eval.symm.trans eval')
    exact ⟨rfl, rfl⟩
  · exact False.elim left
  · exact False.elim left
  · exact guestMachineRule_bestimmt z vmId cpuId c s _ plans plans' next next' left right

theorem guestProgramRule_local (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) (op : GuestProgramInstruction) :
    Annahme.RegelLokal (guestProgram k code host) op := by
  intro c s next w p rule
  rcases op with op | ⟨vmId, cpuId⟩ <;> cases w
  · rename_i ordinary
    obtain ⟨_, _, eq, _⟩ :=
      (show MemInstruction.step k.plattform.ziel op c s ordinary [p] next from rule)
    cases (List.cons.inj eq).1
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  · exact False.elim rule
  · exact False.elim rule
  · rename_i choice
    obtain ⟨launch, chosen, _, eq, action⟩ :=
      (show guestMachineStep k.plattform.ziel vmId cpuId c s choice [p] next from rule)
    cases (List.cons.inj eq).1
    cases action with
    | byte _ authority _ => exact guestMachineByte_local authority _ rfl
    | proceed _ | exit _ _ =>
      exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem guestProgramRule_progress (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) (vmId cpuId : Nat) :
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.enterVm vmId cpuId)) := by
  intro s c head
  obtain ⟨launch, ready⟩ := guestProgramHead_launch head
  obtain ⟨_, _, _, _, _, _, _, _, _, pc, _⟩ := guestMachineLaunch_exact.mp ready
  let w := GuestDecision.exit .shutdown launch.cpu
  have saved : launch.cpu.SavedImage launch.cpu := ⟨rfl, rfl, rfl, rfl, pc⟩
  refine Or.inl ⟨.inr w, [plan], launch.save s c vmId launch.cpu .shutdown, ?_⟩
  exact ⟨launch, plan, ready, rfl, .exit (resume := launch.entry.resumePc) rfl saved⟩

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
      simpa only [memHandlerHead, memHandlerHeadFor, fetched, atHost fetched, Option.bind_eq_bind,
        Option.bind_some, GuestProgramInstruction.host?] using handler
    simp only [guestProgramHead, running, if_neg other]
    rw [sameHandler]
    simp only [Option.bind_some, checkedGuestHostOp, checked, if_true]

end Gabbro.Core.Ast.LowLevel
