module

public import Core.Ast.LowLevel.Iommu.Run.Fault
public import Core.Ast.LowLevel.Iommu.DiscoveryReach

public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

namespace IommuFaultReach

private def k := Plattform.x86_64.katalog
private def unit := exampleDiscovery true
private def declaration := MemInstruction.declareDmaFaultEntry 1
private def code := [declaration]
private def E := memProgram k code (iommu := some unit)
private def irq : Unterbrechung := .maskierbar unit.faultVector 0
private def receipt : Nat × Nat := (2, 0)
private def unrelated : Nat × Nat := (2, 1)
private def handler := Kontext.handler 0 unit.faultVector (Nat.pair receipt.1 receipt.2)
private def entry : IommuRequest := ⟨⟨exampleDevice, 0⟩, some 2, 0, .read 1⟩
private def issue : IommuOffer := ⟨unit.unitId, .attempt entry⟩
private def request : IommuRequestId := ⟨unit.unitId, 0, 1, 0⟩
private def notify : IommuOffer := ⟨unit.unitId, .notify request 0 0 0 0⟩
private def fault : IoPendingFault := ⟨request, 0, ⟨entry.access 0 .read, .blockedRequester⟩⟩

private def reference := Katalog.Umgebung.referenz k 1 (fun _ _ => AussenSicht.leer)
private def env : Katalog.Umgebung :=
  { reference with politik := { reference.politik with
    iommu := fun | 1 => some issue | 2 => some notify | _ => none } }
private def start : AussenStart := ⟨0, (fun i => if i = 0 then some 0 else none), [],
  (fun _ => none), env.politik.sicht 0 []⟩
private def offer (core : Option Nat) (signals : List InterruptSignal := []) : Gelegenheit :=
  ⟨core, (fun i => i == 0), signals, fun _ => false, false, false, 0⟩
private def schedule : HwLauf :=
  ⟨(fun
    | 0 | 4 | 5 => offer (some 0)
    | 2 => offer none [.erhoben 0 irq, .erhoben 0 irq]
    | 3 => offer none [.zustellen 0 receipt irq]
    | 6 => offer none [.zustellen 0 unrelated irq]
    | _ => offer none), env.politik, (fun t => (env.politik.iommu t).isSome)⟩

private theorem hardware : Hardware k env := by
  have ref := Katalog.Umgebung.referenz_hardware k 1 (fun _ _ => AussenSicht.leer)
    (Plattform.katalog_wohlgeformt .x86_64)
    (Nat.zero_lt_succ 0)
  exact ⟨ref.katalog, ref.ziel, ref.abi, ref.kerne, ref.float, ref.lader, ref.mmu, ref.pages,
    ref.interrupts, ref.persistence, ref.antwort, ref.dma⟩

private theorem conform : schedule.konform k env := by
  refine ⟨rfl, fun t => ?_⟩
  have validCore : ∀ c, c = 0 → c < 1 := fun _ same => same ▸ Nat.zero_lt_succ 0
  have supported : env.ziel.unterstuetzt irq := by
    change 1 < 256 ∧ 0 < 256
    omega
  have selected (cut position : Nat) (signal : (schedule.angebot cut).interruptAuswahl =
      some (0, (2, position), irq)) (origin : schedule.interruptUrsprung cut (2, position) 0 irq)
      (quiet : (schedule.angebot cut).core = none)
      (irqOffer : (schedule.angebot cut).interrupt 0 = true)
      (answers : ∀ e, (schedule.angebot cut).delivery e = false) :
      (schedule.angebot cut).interruptGueltig env (schedule.interruptUrsprung cut)
        (.zustellen 0 (2, position) irq) :=
    ⟨Nat.zero_lt_succ 0, supported, irqOffer, signal, origin, quiet, answers⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro core present
    apply validCore core
    match t with
    | 0 | 4 | 5 => exact (Option.some.inj present).symm
    | 1 | 2 | 3 | 6 | _ + 7 => cases present
  · intro core active
    apply validCore core
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => exact beq_iff_eq.mp active
  · intro signal present
    match t with
    | 0 | 1 | 4 | 5 | _ + 7 => exact (List.not_mem_nil present).elim
    | 2 =>
      simp only [schedule, offer, List.mem_cons, List.not_mem_nil, or_false, or_self] at present
      cases present
      exact ⟨Nat.zero_lt_succ 0, supported⟩
    | 3 =>
      cases List.mem_singleton.mp present
      exact selected 3 0 rfl ⟨by change 2 ≤ 3; omega, rfl⟩ rfl rfl (fun _ => rfl)
    | 6 =>
      cases List.mem_singleton.mp present
      exact selected 6 1 rfl ⟨by change 2 ≤ 6; omega, rfl⟩ rfl rfl (fun _ => rfl)
  · intro endpoint active
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => cases active
  · intro active
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 =>
      rcases active with changed | crashed
      · cases changed
      · cases crashed

private def contextTrace : MemLabel := (.kontext entryContext (), ⟨[], []⟩)
private def attemptTrace : MemLabel := (.iommu issue none, ⟨[], []⟩)
private def notifyTrace : MemLabel := (.iommu notify none, ⟨[], []⟩)
private def handlerTrace : MemLabel := (.kontext handler (), ⟨[], []⟩)

def DmaFaultRunJointAussage : Prop :=
  ∃ (run : MemRun k code (iommu := some unit)) (s1 s2 s3 s4 s5 s6 s7 : MemState)
      (delivery otherDelivery : SchrittSpur Nat UInt8),
    Laeufe E env run ∧
    MemStepAt run 1 s1 attemptTrace s2 ∧
    MemStepAt run 2 s2 notifyTrace s3 ∧
    MemStepAt run 3 s3 (.interrupt receipt, delivery) s4 ∧
    MemStepAt run 4 s4 handlerTrace s5 ∧
    MemStepAt run 5 s5 handlerTrace s6 ∧
    MemStepAt run 6 s6 (.interrupt unrelated, otherDelivery) s7 ∧
    memDeliveredIoFault s4 receipt = some fault ∧
    (s5.lokal handler).result = some (.ioFault fault.info) ∧ s6.status handler = .beendet (.wert 0) ∧
    (s6.kerne 0).laeuft = some entryContext ∧ memDeliveredIoFault s7 unrelated = none

theorem dmaFaultRun_erfuellbar : DmaFaultRunJointAussage := by
  let s0 := memLoadedStart k start 1 (iommu := some unit)
  let frame : MemFrame := { s0.lokal entryContext with ioFaultEntry := some 1, result := some (.ioFaultDeclared 1) }
  let s1 := declaration.successor frame 0 entryContext s0
  have allowed : declaration.evaluate k.plattform.ziel s0 entryContext = some frame :=
    MemFrame.declareDmaFaultEntry_exact.mpr
      ⟨k, unit.load, rfl, rfl, iommuSelected, rfl, Nat.zero_lt_succ 0, rfl⟩
  have head : E.system.kopf s0 entryContext = some declaration := ioHeadAt rfl rfl rfl allowed
  have step0 : ImplSchritt memSetup E.system k schedule 0 s0 contextTrace s1 :=
    .kontext rfl ⟨0, rfl, rfl, rfl⟩ ⟨declaration, head, frame, allowed, rfl, rfl⟩
      (declaration.vollzug frame 0 entryContext s0)
  let bus := s1.iommu.get (by rfl)
  let issued := bus.issue s1 1 entry
  let s2 : MemState := { s1 with iommu := some issued }
  have ingress : unit.paths.admitsIngress entry.ingress :=
    ⟨examplePasid, ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩, rfl⟩
  have step1 : ImplSchritt memSetup E.system k schedule 1 s1 attemptTrace s2 :=
    .iommu (enabled := rfl) ⟨⟨iommuSelected, rfl, rfl, rfl, rfl, (fun _ => rfl), rfl⟩, bus, rfl, rfl, rfl, rfl,
      ingress, rfl, rfl, rfl⟩
  let notified : IoTransport UInt8 :=
    { issued with
      faults := issued.faults.eraseIdx 0
      notifications := issued.notifications ++ [(receipt, fault)] }
  let s3 : MemState := { s2 with iommu := some notified }
  have step2 : ImplSchritt memSetup E.system k schedule 2 s2 notifyTrace s3 :=
    .iommu (enabled := rfl) ⟨⟨iommuSelected, rfl, rfl, rfl, rfl, (fun _ => rfl), rfl⟩, issued, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, 0, fault, rfl, rfl, rfl⟩
  let event := Ereignis.interrupt 0 irq .handler
  let label := aussenEtikett memSetup event
  let ext : SchrittSpur Nat UInt8 := ⟨[(.aussen, label)], [event]⟩
  have silent : ¬ label.art.liest := False.elim
  obtain ⟨g, graph⟩ := Speicher.Zustand.schritt_ohne_lesen
    (Z := s3.graph) Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig .aussen label silent
  let s4 := { Zustellzustand s3 (schedule.angebot 3) 0 receipt irq handler false with graph := g }
  have firstPending : UnterbrechungAusstehend s3 schedule 3 0 receipt irq :=
    ⟨by change 0 ≤ 2; omega, by change 2 ≤ 3; omega, rfl, List.not_mem_nil, rfl⟩
  have step3 : ImplSchritt memSetup E.system k schedule 3 s3 (.interrupt receipt, ext) s4 :=
    .interrupt rfl ⟨0, irq, handler, false, rfl, firstPending,
      NimmtUnterbrechung.handler_bei ⟨rfl, rfl⟩ (Nat.le_refl 0), rfl, rfl,
      .cons (.ohne (Or.inl rfl)) graph (.nil _), rfl⟩
  let activate := MemInstruction.enterDmaFault 0 unit.faultVector receipt 1 fault.info
  let body : MemFrame := { s4.lokal handler with result := some (.ioFault fault.info), ioFaultPayload := some receipt }
  let s5 := activate.successor body 4 handler s4
  have argument : memDeliveredIoFault s4 receipt = some fault := rfl
  have step4 : ImplSchritt memSetup E.system k schedule 4 s4 handlerTrace s5 := by
    have selected : E.system.kopf s4 handler = some activate := by
      change memHead k.plattform.ziel code s4 handler true = some activate
      simp only [memHead, show s4.status handler = .laeuft from rfl,
        if_neg (show handler ≠ entryContext from fun h => nomatch h), memHandlerHead,
        handler, Nat.unpair_pair, argument] <;> rfl
    exact .kontext rfl ⟨0, rfl, rfl, rfl⟩ ⟨activate, selected, body, rfl, rfl, rfl⟩
      (activate.vollzug body 4 handler s4)
  let finish := MemInstruction.finishDmaFault 0 unit.faultVector receipt
  let s6 := finish.successor (s5.lokal handler) 5 handler s5
  have step5 : ImplSchritt memSetup E.system k schedule 5 s5 handlerTrace s6 := by
    have selected : E.system.kopf s5 handler = some finish := by
      change memHead k.plattform.ziel code s5 handler true = some finish
      simp only [memHead, show s5.status handler = .laeuft from rfl,
        if_neg (show handler ≠ entryContext from fun h => nomatch h), memHandlerHead,
        handler, Nat.unpair_pair, show memDeliveredIoFault s5 receipt = some fault from argument] <;> rfl
    exact .kontext rfl ⟨0, rfl, rfl, rfl⟩ ⟨finish, selected, s5.lokal handler, rfl, rfl, rfl⟩
      (finish.vollzug (s5.lokal handler) 5 handler s5)
  let other := Kontext.handler 0 unit.faultVector (Nat.pair unrelated.1 unrelated.2)
  obtain ⟨g', graph'⟩ := Speicher.Zustand.schritt_ohne_lesen (Z := s6.graph)
    graph.konsistent graph.vollstaendig .aussen label silent
  let s7 := { Zustellzustand s6 (schedule.angebot 6) 0 unrelated irq other false with graph := g' }
  have notDelivered : unrelated ∉ s6.geliefert := by
    intro delivered
    have same := List.mem_singleton.mp (show unrelated ∈ [receipt] from delivered)
    cases same
  have otherPending : UnterbrechungAusstehend s6 schedule 6 0 unrelated irq :=
    ⟨by change 0 ≤ 2; omega, by change 2 ≤ 6; omega, rfl, notDelivered, rfl⟩
  have step6 : ImplSchritt memSetup E.system k schedule 6 s6 (.interrupt unrelated, ext) s7 :=
    .interrupt rfl ⟨0, irq, other, false, rfl, otherPending,
      NimmtUnterbrechung.handler_bei ⟨rfl, rfl⟩ (Nat.le_refl 0), rfl, rfl,
      .cons (.ohne (Or.inl rfl)) graph' (.nil _), rfl⟩
  obtain ⟨tail, tailStart⟩ := Zeitlauf.existiert (fun t => Lauffolge E schedule (t + 7)) (some s7)
  let run : MemRun k code (iommu := some unit) :=
    ⟨start, schedule, ⟨(fun
        | 0 => some s0 | 1 => some s1 | 2 => some s2 | 3 => some s3
        | 4 => some s4 | 5 => some s5 | 6 => some s6 | later + 7 => tail.zustand later),
      (fun
        | 0 => some contextTrace | 1 => some attemptTrace | 2 => some notifyTrace
        | 3 => some (.interrupt receipt, ext) | 4 | 5 => some handlerTrace
        | 6 => some (.interrupt unrelated, ext) | later + 7 => tail.spur later), fun t => by
          match t with
          | 0 => exact .schritt rfl (.schritt step0)
          | 1 => exact .schritt rfl (.schritt step1)
          | 2 => exact .schritt rfl (.schritt step2)
          | 3 => exact .schritt rfl (.schritt step3)
          | 4 => exact .schritt rfl (.schritt step4)
          | 5 => exact .schritt rfl (.schritt step5)
          | 6 =>
            apply Takt.schritt rfl
            change Lauffolge E schedule 6 (some s6) (.interrupt unrelated, ext) (tail.zustand 0)
            rw [tailStart]
            exact .schritt step6
          | later + 7 =>
            rcases tail.takt later with ⟨trace, step⟩ | ⟨trace, unchanged, idle⟩
            · exact .schritt trace step
            · exact .wartet trace unchanged idle⟩⟩
  have allowedStart : E.ZulStart env start :=
    MemUnit.referenceStartAdmitted hardware MemUnit.referenceImageValid List.Pairwise.nil
      (fun _ member => (List.not_mem_nil member).elim)
  have real : Laeufe E env run :=
    ⟨hardware, conform, allowedStart, (memProgram_geladen hardware allowedStart).symm, rfl⟩
  exact ⟨run, s1, s2, s3, s4, s5, s6, s7, ext, ext, real,
    ⟨rfl, rfl, rfl, step1⟩, ⟨rfl, rfl, rfl, step2⟩, ⟨rfl, rfl, rfl, step3⟩,
    ⟨rfl, rfl, rfl, step4⟩, ⟨rfl, rfl, rfl, step5⟩, ⟨rfl, rfl, tailStart, step6⟩,
    argument, rfl, rfl, rfl, rfl⟩

end IommuFaultReach

end Gabbro.Core.Ast.LowLevel
