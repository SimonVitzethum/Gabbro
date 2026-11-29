module

public import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

abbrev MemRun (k : Katalog) (code : List MemInstruction)
    (virtHost : Option MemVirtHost := none) (iommu : Option (IommuDiscovery k) := none) :=
  Lauf (memProgram k code virtHost iommu)
abbrev MemLabel := SchrittWahl PUnit × SchrittSpur Nat UInt8

def MemStepAt {k : Katalog} {code : List MemInstruction}
    {virtHost : Option MemVirtHost} {iommu : Option (IommuDiscovery k)}
    (run : MemRun k code virtHost iommu)
    (cut : Nat) (before : MemState) (event : MemLabel) (after : MemState) : Prop :=
  run.zeit.zustand cut = some before ∧ run.zeit.spur cut = some event ∧
    run.zeit.zustand (cut + 1) = some after ∧
    ImplSchritt memSetup (memProgram k code virtHost iommu).system k run.hw cut before event after

def MemSendAt {k : Katalog} {code : List MemInstruction}
    {virtHost : Option MemVirtHost} (run : MemRun k code virtHost)
    (send : SoftwareUnterbrechung) : Prop :=
  ∃ before after c spur token,
    MemStepAt run send.schnitt before (.kontext c (), spur) after ∧
    (memProgram k code virtHost).system.kopf before c = some (.shootdownSend send.kern token) ∧
    send.vektor = shootdownVector ∧ send.shootdown = some ((before.lokal c).pc, token) ∧
    after.software = before.software ++ [send]

def MemDeliveryBefore {k : Katalog} {code : List MemInstruction}
    {virtHost : Option MemVirtHost} (run : MemRun k code virtHost)
    (bound : Nat) (id : Nat × Nat) (send : SoftwareUnterbrechung) : Prop :=
  MemSendAt run send ∧ ∃ cut < bound, ∃ before after spur,
    send.schnitt = id.1 ∧ send.schnitt < cut ∧
    MemStepAt run cut before (.interrupt id, spur) after ∧
    after.zustellungen = before.zustellungen ++ [⟨id, some send⟩] ∧
    (after.kerne send.kern).laeuft =
      some (.handler send.kern send.vektor (Nat.pair id.1 id.2))

def MemAckBefore {k : Katalog} {code : List MemInstruction}
    {virtHost : Option MemVirtHost} (run : MemRun k code virtHost)
    (bound : Nat) (owner : Kontext) (ack : ShootdownAck) : Prop :=
  ∃ cut < bound, ∃ before after spur send,
    let handler := Kontext.handler ack.core shootdownVector (Nat.pair ack.id.1 ack.id.2)
    MemDeliveryBefore run cut ack.id send ∧
    send.ist ack.id.1 ack.core shootdownVector = true ∧ send.shootdown = some (ack.site, ack.token) ∧
    MemStepAt run cut before (.kontext handler (), spur) after ∧
    (memProgram k code virtHost).system.kopf before handler =
      some (.shootdownAck owner ack.core ack.id ack.token) ∧
    (before.kerne ack.core).laeuft = some handler ∧
    (after.lokal owner).tlb = (before.lokal owner).invalidate ack.core ack.token

structure MemProtocolOrigins {k : Katalog} {code : List MemInstruction}
    {virtHost : Option MemVirtHost} (run : MemRun k code virtHost)
    (cut : Nat) (s : MemState) : Prop where
  queued : ∀ send ∈ s.software, send.schnitt < cut ∧ MemSendAt run send
  delivered : ∀ id send, (⟨id, some send⟩ : Zustellung) ∈ s.zustellungen →
    MemDeliveryBefore run cut id send
  acknowledged : ∀ c ack, ack ∈ (s.lokal c).shootdownAcks → MemAckBefore run cut c ack
  entry : (s.lokal entryContext).pc = 0 → (s.lokal entryContext).marken = []

private theorem MemDeliveryBefore.later {k code virtHost} {run : MemRun k code virtHost}
    {cut next id send} (history : MemDeliveryBefore run cut id send) (le : cut ≤ next) :
    MemDeliveryBefore run next id send := by
  obtain ⟨sent, external, earlier, rest⟩ := history
  exact ⟨sent, external, Nat.lt_of_lt_of_le earlier le, rest⟩

private theorem MemAckBefore.later {k code virtHost} {run : MemRun k code virtHost} {cut next c ack}
    (history : MemAckBefore run cut c ack) (le : cut ≤ next) :
    MemAckBefore run next c ack := by
  obtain ⟨handled, earlier, rest⟩ := history
  exact ⟨handled, Nat.lt_of_lt_of_le earlier le, rest⟩

private theorem MemProtocolOrigins.later {k code virtHost} {run : MemRun k code virtHost} {cut next s}
    (history : MemProtocolOrigins run cut s) (le : cut ≤ next) :
    MemProtocolOrigins run next s :=
  ⟨fun send mem => ⟨Nat.lt_of_lt_of_le (history.queued send mem).1 le, (history.queued send mem).2⟩,
    fun id send mem => (history.delivered id send mem).later le,
    fun c ack mem => (history.acknowledged c ack mem).later le, history.entry⟩

private theorem MemProtocolOrigins.advance {k code virtHost} {run : MemRun k code virtHost} {cut s}
    (history : MemProtocolOrigins run cut s) (c : Kontext) (frame : MemFrame)
    (resume : Option Nat := none) :
    MemProtocolOrigins run cut (frame.advance c s resume) := by
  refine ⟨history.queued, history.delivered, ?_, ?_⟩
  · intro d ack member
    by_cases same : d = c
    · subst d
      simp only [MemFrame.advance, Function.update_self, List.not_mem_nil] at member
    · apply history.acknowledged d ack
      simpa only [MemFrame.advance, Function.update_of_ne same] using member
  · intro atEntry
    by_cases same : entryContext = c
    · subst c
      simp only [MemFrame.advance, Function.update_self] at atEntry
      cases resume with
      | none => exact (Nat.add_one_ne_zero _ atEntry).elim
      | some handler =>
        have positive : 0 < max ((s.lokal entryContext).pc + 1) handler :=
          Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_max_left _ _)
        exact (Nat.ne_of_gt positive atEntry).elim
    · simp only [MemFrame.advance, Function.update_of_ne same] at atEntry ⊢
      exact history.entry atEntry

private theorem MemProtocolOrigins.contextStep {k code virtHost} {run : MemRun k code virtHost} {cut s next c spur}
    (history : MemProtocolOrigins run cut s) (event : MemStepAt run cut s (.kontext c (), spur) next) :
    MemProtocolOrigins run (cut + 1) next := by
  have prior := history.later (Nat.le_succ cut)
  obtain ⟨op, frame, head, eval, _, successor⟩ := memKontextSchrittGenau event.2.2.2
  cases op with
  | shootdownSend core token =>
    have installed := MemInstruction.shootdownSend_evaluate eval
    let send : SoftwareUnterbrechung := ⟨cut, core, shootdownVector, some ((s.lokal c).pc, token)⟩
    have queue : next.software = s.software ++ [send] := by rw [successor]; rfl
    have allLocal : ∀ d, (((MemInstruction.shootdownSend core token).successor frame cut c s).lokal d).pc =
        (s.lokal d).pc ∧
      (((MemInstruction.shootdownSend core token).successor frame cut c s).lokal d).marken =
        (s.lokal d).marken ∧
      (((MemInstruction.shootdownSend core token).successor frame cut c s).lokal d).shootdownAcks =
        (s.lokal d).shootdownAcks := by
      intro d
      by_cases same : d = c
      · subst d
        simp only [installed, MemInstruction.successor, MemInstruction.interior,
          MemFrame.installShootdown, Function.update_self, and_self]
      · simp only [MemInstruction.successor, MemInstruction.interior, MemFrame.installShootdown,
          Function.update_of_ne same, and_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro candidate member
      rw [queue, List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · exact prior.queued _ old
      · exact ⟨Nat.lt_succ_self cut, s, next, c, spur, token, event, head, rfl, rfl, queue⟩
    · intro id candidate member
      rw [successor] at member
      exact prior.delivered id candidate member
    · intro d ack member
      rw [successor, (allLocal d).2.2] at member
      exact prior.acknowledged d ack member
    · rw [successor, (allLocal entryContext).1, (allLocal entryContext).2.1]
      exact prior.entry
  | shootdownAck owner core id token =>
    change memHead k.plattform.ziel code s c = some (.shootdownAck owner core id token) at head
    obtain ⟨ownerEq, send, delivered, key, tagged, active⟩ := memHead_ack head
    obtain ⟨actor, installed⟩ := MemInstruction.shootdownAck_evaluate eval
    have findReceipt : (⟨id, some send⟩ : Zustellung) ∈ s.zustellungen := by
      obtain ⟨receipt, found, someSend⟩ := Option.bind_eq_some_iff.mp delivered
      have keyEq := beq_iff_eq.mp (List.find?_some
        (p := fun delivery : Zustellung => delivery.id == id) found)
      have member := List.mem_of_find?_eq_some found
      cases receipt with
      | mk r payload =>
        change r = id at keyEq
        subst r
        change payload = some send at someSend
        subst payload
        exact member
    let ack : ShootdownAck := ⟨core, id, (s.lokal owner).pc, token⟩
    have finished : MemAckBefore run (cut + 1) owner ack := by
      refine ⟨cut, Nat.lt_succ_self cut, s, next, spur, send, history.delivered id send findReceipt,
        key, tagged, ?_, ?_, ?_, ?_⟩
      · rw [← actor]
        exact event
      · rw [← actor]
        exact head
      · rw [← actor]
        exact active
      · rw [successor, installed]
        simp only [ack, MemInstruction.successor, MemInstruction.interior, Abschlussrueckkehr,
          MemFrame.installShootdown, Function.update_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro candidate member
      rw [successor] at member
      exact prior.queued _ member
    · intro delivery candidate member
      rw [successor] at member
      exact prior.delivered delivery candidate member
    · intro d considered member
      rw [successor, installed] at member
      by_cases same : d = owner
      · subst d
        simp only [MemInstruction.successor, MemInstruction.interior, Abschlussrueckkehr,
          MemFrame.installShootdown, Function.update_self, List.mem_cons] at member
        rcases member with equal | old
        · cases equal
          exact finished
        · exact prior.acknowledged _ _ old
      · apply prior.acknowledged d considered
        simpa only [MemInstruction.successor, MemInstruction.interior, Abschlussrueckkehr,
          MemFrame.installShootdown, Function.update_of_ne same] using member
    · subst owner
      rw [successor, installed]
      simpa only [MemInstruction.successor, MemInstruction.interior, Abschlussrueckkehr,
        MemFrame.installShootdown, Function.update_self] using prior.entry
  | ioGroupOf device handler =>
    rw [successor]
    exact prior.advance c frame frame.ioContinuation
  | enterDmaFault core vector id body fault =>
    rw [successor]
    exact prior.advance c frame (some body)
  | finishDmaFault core vector id =>
    rw [successor]
    have moved := prior.advance c frame
    exact ⟨moved.queued, moved.delivered, moved.acknowledged, moved.entry⟩
  | selectRegion slot a n handler | deviceAt slot a n _ handler =>
    rw [successor]
    exact prior.advance c frame frame.regionContinuation
  | _ =>
    rw [successor]
    exact prior.advance c frame

private theorem MemProtocolOrigins.interruptStep {k code virtHost} {run : MemRun k code virtHost}
    {cut s next id spur} (history : MemProtocolOrigins run cut s)
    (event : MemStepAt run cut s (.interrupt id, spur) next)
    (delivery : UnterbrechungsSchritt memSetup run.hw cut id s spur next) :
    MemProtocolOrigins run (cut + 1) next := by
  have prior := history.later (Nat.le_succ cut)
  obtain ⟨core, irq, c, nmi, _, _, _, _, _, _, post⟩ := (show _ from delivery)
  have locals : next.lokal = s.lokal := by rw [post]; rfl
  have subset : ∀ send ∈ next.software, send ∈ s.software := by
    intro send member
    rw [post] at member
    simp only [Zustellzustand] at member
    split at member
    · cases irq
      case maskierbar => exact List.mem_of_mem_eraseP member
      all_goals exact member
    · exact member
  refine ⟨fun send member => prior.queued send (subset send member), ?_, ?_, ?_⟩
  · intro foundId send member
    cases mode : (run.hw.angebot cut).softwareAuswahl
    · have external := zustellzustand_extern (s := s) (k := core) (id := id) (irq := irq)
        (c := c) (nmi := nmi) mode
      rw [post, external] at member
      simp only [Zustandseintritt, List.mem_append, List.mem_singleton] at member
      rcases member with old | wrong
      · exact prior.delivered foundId send old
      · cases wrong
    · obtain ⟨actual, queued, key, before, receipts, handler⟩ :=
        UnterbrechungsSchritt.software_ursprung memSetup delivery mode
      rw [receipts, List.mem_append, List.mem_singleton] at member
      rcases member with old | newest
      · exact prior.delivered foundId send old
      · have sameId := congrArg Zustellung.id newest
        have sameSend := Option.some.inj (congrArg Zustellung.software newest)
        change foundId = id at sameId
        change send = actual at sameSend
        subst foundId
        subst send
        exact ⟨(history.queued actual queued).2, cut, Nat.lt_succ_self cut,
          s, next, spur, key, by rw [key]; exact before, event, receipts, handler⟩
  · rw [locals]
    exact prior.acknowledged
  · rw [locals]
    exact prior.entry

private theorem MemProtocolOrigins.blank {k code virtHost} {run : MemRun k code virtHost} {cut s}
    (queue : s.software = []) (delivered : s.zustellungen = [])
    (acks : ∀ c, (s.lokal c).shootdownAcks = [])
    (marks : (s.lokal entryContext).marken = []) :
    MemProtocolOrigins run cut s := by
  refine ⟨?_, ?_, ?_, fun _ => marks⟩
  · intro send member
    rw [queue] at member
    exact (List.not_mem_nil member).elim
  · intro _ _ member
    rw [delivered] at member
    exact (List.not_mem_nil member).elim
  · intro c ack member
    rw [acks c] at member
    exact (List.not_mem_nil member).elim

theorem memProtocolOrigins_amSchnitt {k code virtHost} {h : Katalog.Umgebung} {run : MemRun k code virtHost}
    (real : Laeufe (memProgram k code virtHost) h run) {cut s}
    (here : run.zeit.zustand cut = some s) : MemProtocolOrigins run cut s := by
  induction cut generalizing s with
  | zero =>
    rw [real.anfang] at here
    change (memProgram k code virtHost).laden run.start (h.lade image) = some s at here
    rw [memProgram_geladen (k := k) (code := code) real.1 real.2.2.1] at here
    cases Option.some.inj here
    refine MemProtocolOrigins.blank rfl rfl ?_ ?_
    · intro c
      by_cases entry : c = entryContext <;>
        simp only [memLoadedStart, memBoot, Zustand.start, entry, if_true, if_false]
    · simp only [memLoadedStart, memBoot, Zustand.start, ↓reduceIte]
  | succ cut ih =>
    have tick := run.zeit.takt cut
    rw [here] at tick
    cases before : run.zeit.zustand cut with
    | none =>
      rw [before] at tick
      cases tick with
      | wartet _ equal _ => cases equal
      | schritt _ took => cases took
    | some prev =>
      rw [before] at tick
      have history := ih before
      cases tick with
      | wartet _ equal _ =>
        cases Option.some.inj equal
        exact history.later (Nat.le_succ cut)
      | schritt label took =>
        cases took with
        | schritt step =>
          have event : MemStepAt run cut prev _ s := ⟨before, label, here, step⟩
          cases step with
          | kontext _ _ _ _ =>
            rename_i w
            cases w
            exact history.contextStep event
          | antwort _ delivered =>
            obtain ⟨_, _, _, post⟩ := delivered
            rw [post]
            have prior := history.later (Nat.le_succ cut)
            exact ⟨prior.queued, prior.delivered, prior.acknowledged, prior.entry⟩
          | interrupt _ delivered => exact history.interruptStep event delivered
          | iommu dma =>
            rw [dma.frame]
            have prior := history.later (Nat.le_succ cut)
            exact ⟨prior.queued, prior.delivered, prior.acknowledged, prior.entry⟩
          | absturz crash =>
            rw [crash.genau.2]
            refine MemProtocolOrigins.blank rfl rfl ?_ ?_
            · intro c
              change ((memBoot [] (some 0) (physicalCores := some 0)).lokal c).shootdownAcks = []
              by_cases entry : c = entryContext <;> simp only [memBoot, entry, if_true, if_false]
            · change ((memBoot [] (some 0) (physicalCores := some 0)).lokal entryContext).marken = []
              simp only [memBoot, ↓reduceIte]

/-- Every concrete flush completion requires a matching send, delivery and local invalidation
    for each physical core supplied by the catalogue. Only actual cuts of the same run count. -/
def MemShootdownRunAussage : Prop :=
  ∀ {k code virtHost} {h : Katalog.Umgebung} {run : MemRun k code virtHost} {cut before after token},
    Laeufe (memProgram k code virtHost) h run →
    MemStepAt run cut before
      (.kontext entryContext (), ⟨[], [.ruecknahmeAbgeschlossen before.epoche token]⟩) after →
    ∀ core < h.kernzahl, ∃ ack ∈ (before.lokal entryContext).shootdownAcks,
      ack.core = core ∧ ack.site = (before.lokal entryContext).pc ∧ ack.token = token ∧
      MemAckBefore run cut entryContext ack

theorem mem_shootdown_run : MemShootdownRunAussage := by
  intro k code virtHost h run cut before after token real completion core target
  obtain ⟨op, _, head, _, recorded, _⟩ := memKontextSchrittGenau completion.2.2.2
  have operation : ∃ name, op = .flushSpace name := by
    cases op with
    | flushSpace name => exact ⟨name, rfl⟩
    | _ => cases recorded
  obtain ⟨name, rfl⟩ := operation
  let frame := before.lokal entryContext
  have bound : frame.boundToken name = some token := by
    cases lookup : frame.boundToken name with
    | none =>
      change (⟨[], [.ruecknahmeAbgeschlossen before.epoche token]⟩ : SchrittSpur Nat UInt8) =
        ⟨[], (Option.map (.ruecknahmeAbgeschlossen before.epoche) (frame.boundToken name)).toList⟩ at recorded
      rw [lookup] at recorded
      cases recorded
    | some selected =>
      change (⟨[], [.ruecknahmeAbgeschlossen before.epoche token]⟩ : SchrittSpur Nat UInt8) =
        ⟨[], (Option.map (.ruecknahmeAbgeschlossen before.epoche) (frame.boundToken name)).toList⟩ at recorded
      rw [lookup] at recorded
      cases recorded
      rfl
  have history := memProtocolOrigins_amSchnitt real completion.1
  have site : frame.pc ≠ 0 := by
    intro initial
    have empty := history.entry initial
    change ((frame.marken.find? (fun p => p.1.val == name.val)).map Prod.snd) = some token at bound
    change frame.marken = [] at empty
    rw [empty] at bound
    cases bound
  have topology := memPhysicalCores_amSchnitt real completion.1
  change memHead k.plattform.ziel code before entryContext = some (.flushSpace name) at head
  rcases (memHead_auswahl head).2.2 with ⟨_, source, _, selected⟩ | ⟨wrong, _⟩
  · rcases topology with physical | restart
    · obtain ⟨_, chosen, lookup, _, all⟩ := MemInstruction.dispatch_flush site physical selected
      cases Option.some.inj (lookup.symm.trans bound)
      have acknowledged := List.all_eq_true.mp all core (List.mem_range.mpr target)
      obtain ⟨ack, member, matchFields⟩ := List.any_eq_true.mp acknowledged
      obtain ⟨sameCore, sameSite, sameToken⟩ := decide_eq_true_eq.mp matchFields
      exact ⟨ack, member, sameCore, sameSite, sameToken, history.acknowledged entryContext ack member⟩
    · obtain ⟨_, _, _, positive, _⟩ := MemInstruction.dispatch_flush site restart selected
      exact (positive rfl).elim
  · exact (wrong rfl).elim

end Gabbro.Core.Ast.LowLevel
