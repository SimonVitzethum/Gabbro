module

public import Core.Ast.LowLevel.Iommu.DiscoveryReach
public import Core.Ast.LowLevel.Iommu.Run.ByteAuthorization
public import Core.Ast.LowLevel.Iommu.Run.ByteCommit

public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

namespace IommuRouteReach

private def k := Plattform.x86_64.katalog
private def unit := exampleDiscovery true
private def env := Katalog.Umgebung.referenz k 1 (fun _ _ => AussenSicht.leer)
private def tables : Strecke := ⟨0, 4096⟩
private def frames : Strecke := ⟨4096, 8192⟩
private def start : AussenStart :=
  ⟨0, (fun i => if i = 0 then some 0 else none), [tables, frames], (fun _ => none), env.politik.sicht 0 []⟩
private def allocate := MemInstruction.newIoSpace 0
private def discover := MemInstruction.ioGroupOf exampleDevice 2
private def attach := MemInstruction.attachIoGroup 0 0 true
private def rights : List Speicherdienst := [.read, .write]
private def mapping := MemInstruction.mapIoSpace 0 0 1 rights
private def code := [allocate, discover, attach, mapping]
private def E := memProgram k code (iommu := some unit)
private def hw : HwLauf :=
  ⟨fun cut => ⟨if cut < 4 then some 0 else none, fun _ => false, [], fun _ => false, false, false, 0⟩,
    env.politik, (fun _ => false)⟩

private def s0 := memLoadedStart k start 1 (iommu := some unit)
private def space : Adressraum := ⟨tables, [], 0, [], false⟩
private def frame0 : MemFrame := { s0.lokal entryContext with result := some (.ioSpace 0), ioSpaces := [space] }
private def s1 := allocate.successor frame0 0 entryContext s0
private def frame1 := (s1.lokal entryContext).reportIoGroup 2 (some exampleGroup)
private def s2 := discover.successor frame1 1 entryContext s1
private def binding : IoAttachment := ⟨exampleGroup, 0, true⟩
private def frame2 := (s2.lokal entryContext).bindIoGroup binding
private def s3 := attach.successor frame2 2 entryContext s2
private def mappedRoot : Adressraum := { space with entries := [(0, ⟨1, rights, 0, .normal⟩)] }
private def frame3 : MemFrame := { s3.lokal entryContext with result := some .mapped, ioSpaces := [mappedRoot] }
private def s4 := mapping.successor frame3 3 entryContext s3
private def label : MemLabel := (.kontext entryContext (), ⟨[], []⟩)

private theorem eval0 : allocate.evaluate k.plattform.ziel s0 entryContext = some frame0 := by
  have aligned : tables.seiten k.plattform.ziel := by
    change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat) ∧ 0 % 4096 = 0 ∧ 4096 % 4096 = 0
    omega
  exact allocateIoSpace_exact.mpr ⟨k, ⟨tables, [⟨0, 0⟩]⟩, rfl, rfl, rfl, iommuSelected, aligned, rfl⟩

private theorem eval1 : discover.evaluate k.plattform.ziel s1 entryContext = some frame1 :=
  MemFrame.discoverIoGroup_exact.mpr ⟨k, unit.load, rfl, rfl, iommuSelected,
    List.mem_singleton_self _, Nat.lt_succ_self 1, rfl⟩

private theorem eval2 : (s2.lokal entryContext).attachIoGroup 0 0 true = some frame2 :=
  MemFrame.attachIoGroup_exact.mpr ⟨k, unit.load, space, exampleGroup, rfl, rfl, rfl, rfl,
    ⟨iommuSelected, List.mem_singleton_self _, fun _ => rfl, rfl, rfl⟩, rfl⟩

private theorem head2 : E.system.kopf s2 entryContext = some attach :=
  ioHeadAt (selection := unit) (code := code) rfl rfl rfl eval2

private theorem eval3 : mapping.evaluate k.plattform.ziel s3 entryContext = some frame3 := by
  have held : heldMemRegion k.plattform.ziel s3 entryContext 1 = some ⟨frames, [⟨1, 0⟩]⟩ := rfl
  have aligned : frames.seiten k.plattform.ziel := by
    change 4096 < 8192 ∧ 8192 ≤ 2 ^ (52 : Nat) ∧ 4096 % 4096 = 0 ∧ 8192 % 4096 = 0
    omega
  have virtual : validVirtualRange k.plattform.ziel 0 1 := by
    have zero : k.plattform.ziel.virtuell 0 := by
      left
      change 0 < 2 ^ (48 - 1 : Nat)
      exact Nat.pow_pos (by omega)
    simp only [validVirtualRange, show k.plattform.ziel.seitengranule = 4096 by rfl,
      Nat.zero_mod, Nat.zero_lt_one, true_and, decide_true, List.range_one, List.all_cons,
      List.all_nil, Bool.true_and, zero_add, zero_mul, decide_eq_true zero]
  have loaded : (s3.lokal entryContext).ioLoad = some unit.load := rfl
  have table : (s3.lokal entryContext).ioSpaces[0]? = some space := rfl
  simp only [mapping, MemInstruction.evaluate, loaded, table, held, Option.bind_eq_bind,
    Option.bind_some, MemFrame.installMapping, aligned, show k.plattform.ziel.seitengranule = 4096 by rfl,
    show (8192 - 4096) / 4096 = 1 by rfl, frames, virtual, Nat.zero_div, List.range_one] <;> rfl

private theorem head3 : E.system.kopf s3 entryContext = some mapping :=
  ioHeadAt (selection := unit) (code := code) rfl rfl rfl eval3

private theorem occurs {schedule : HwLauf} {op : MemInstruction} {cut : Nat} {s : MemState} {next : MemFrame}
    (quiet : (schedule.angebot cut).crash = false)
    (ready : KannSchreiten schedule cut entryContext s) (head : E.system.kopf s entryContext = some op)
    (evaluated : op.evaluate k.plattform.ziel s entryContext = some next)
    (trace : op.schrittSpur s entryContext = label.2) :
    ImplSchritt memSetup E.system k schedule cut s label (op.successor next cut entryContext s) := by
  change ImplSchritt memSetup E.system k schedule cut s (.kontext entryContext (), label.2)
    (op.successor next cut entryContext s)
  rw [← trace]
  exact .kontext quiet ready ⟨op, head, ⟨next, evaluated, rfl, rfl⟩⟩ (op.vollzug next cut entryContext s)

private theorem step2 : ImplSchritt memSetup E.system k hw 2 s2 label s3 :=
  occurs rfl ⟨0, rfl, rfl, rfl⟩ head2 eval2 rfl

private theorem step3 : ImplSchritt memSetup E.system k hw 3 s3 label s4 :=
  occurs rfl ⟨0, rfl, rfl, rfl⟩ head3 eval3 rfl

private theorem idle (cut : Nat) : KeinSchritt (Lauffolge E hw) (cut + 4) (some s4) := by
  intro event after tick
  have noCore : (hw.angebot (cut + 4)).core = none := by
    change (if cut + 4 < 4 then some 0 else none) = none
    exact if_neg (Nat.not_lt.mpr (Nat.le_add_left 4 cut))
  cases tick with
  | schritt step =>
    cases step with
    | kontext _ ready _ _ =>
      obtain ⟨core, opportunity, _, _⟩ := ready
      change (hw.angebot (cut + 4)).core = some core at opportunity
      rw [noCore] at opportunity
      cases opportunity
    | antwort _ arrived =>
      obtain ⟨q, member, _⟩ := arrived.1.2.2.2.1
      change q ∈ [] at member
      exact (List.not_mem_nil member).elim
    | interrupt _ arrived =>
      obtain ⟨_, _, _, _, opportunity, _⟩ := arrived
      cases opportunity
    | absturz crash =>
      have offered := crash.1.2
      cases offered
    | iommu dma =>
      have absent := dma.1.2.1
      change none = some _ at absent
      cases absent

private def run : MemRun k code (iommu := some unit) :=
  ⟨start, hw, ⟨(fun
      | 0 => some s0 | 1 => some s1 | 2 => some s2 | 3 => some s3 | _ => some s4),
    (fun cut => if cut < 4 then some label else none), fun cut => by
      match cut with
      | 0 =>
        exact .schritt rfl (.schritt
          (occurs rfl ⟨0, rfl, rfl, rfl⟩
            (ioHeadAt (selection := unit) (code := code) rfl rfl rfl eval0) eval0 rfl))
      | 1 =>
        exact .schritt rfl (.schritt
          (occurs rfl ⟨0, rfl, rfl, rfl⟩
            (ioHeadAt (selection := unit) (code := code) rfl rfl rfl eval1) eval1 rfl))
      | 2 => exact .schritt rfl (.schritt step2)
      | 3 => exact .schritt rfl (.schritt step3)
      | later + 4 =>
        exact .wartet (if_neg (Nat.not_lt.mpr (Nat.le_add_left 4 later))) rfl (idle later)⟩⟩

private theorem real : Laeufe E env run := by
  have hardware : Hardware k env :=
    Katalog.Umgebung.referenz_hardware _ _ _ (Plattform.katalog_wohlgeformt .x86_64) (Nat.zero_lt_succ 0)
  have admitted : E.ZulStart env start := by
    apply MemUnit.referenceStartAdmitted hardware MemUnit.referenceImageValid
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons (by intro a absent; cases absent) List.Pairwise.nil)
      intro other member
      obtain rfl := List.mem_singleton.mp member
      exact Or.inl (by change 4096 ≤ 4096; omega)
    · intro region member
      rcases List.mem_cons.mp member with rfl | inFrames
      · refine ⟨by change 0 < 4096; omega, by change 4096 ≤ 2 ^ (52 : Nat); omega, ?_⟩
        intro endpoint device enabled mmio
        cases endpoint <;> cases enabled
        · cases mmio
        · exact Or.inl (by change 4096 ≤ 0x10000000; omega)
      · obtain rfl := List.mem_singleton.mp inFrames
        refine ⟨by change 4096 < 8192; omega, by change 8192 ≤ 2 ^ (52 : Nat); omega, ?_⟩
        intro endpoint device enabled mmio
        cases endpoint <;> cases enabled
        · cases mmio
        · exact Or.inl (by change 8192 ≤ 0x10000000; omega)
  refine ⟨hardware, ⟨rfl, fun cut => ?_⟩, admitted, (memProgram_geladen hardware admitted).symm, rfl⟩
  refine ⟨?_, (fun _ eq => nomatch eq), (fun _ mem => (List.not_mem_nil mem).elim),
    (fun _ eq => nomatch eq), (fun h => h.elim (fun eq => nomatch eq) (fun eq => nomatch eq))⟩
  intro core scheduled
  change (if cut < 4 then some 0 else none) = some core at scheduled
  split at scheduled
  · cases scheduled
    exact Nat.zero_lt_succ 0
  · cases scheduled

theorem iommuGroupRoute_erfuellbar : IommuGroupRouteJointAussage := by
  obtain ⟨selected, groupId, domain, ats, route⟩ := iommuGroupRoute unit
    (s2.lokal entryContext) frame2 0 0 true rfl eval2
  have found : selected = binding := by
    have member := route.attached
    change selected ∈ [binding] at member
    exact List.mem_singleton.mp member
  subst selected
  refine ⟨k, unit, env, code, run, 2, 0, 0, s2, s3, frame2, binding, exampleDevice, examplePasid,
    real, memProgramAkzeptiert k code (Plattform.katalog_wohlgeformt .x86_64) (iommu := some unit),
    ⟨rfl, rfl, rfl, step2⟩, head2, rfl, eval2, rfl, rfl, ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩,
    List.Mem.head _, ?_, rfl⟩
  exact ⟨route.loaded, route.discovered, route.attached, route.root, route.granted,
    route.routed, route.peers, route.aliases, route.trusted⟩

theorem ioMappingRun_erfuellbar : IoMappingRunJointAussage := by
  let access : IommuAccess := ⟨exampleDevice, examplePasid, 0, .read⟩
  refine ⟨k, code, unit, env, run, 3, s3, s4, 0, 0, 1, rights, access, 4096, 0,
    memProgramAkzeptiert k code (Plattform.katalog_wohlgeformt .x86_64) (iommu := some unit),
    ⟨real, ⟨rfl, rfl, rfl, step3⟩, head3⟩, rfl,
    ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩, rfl, ?_⟩
  have bounds : 4096 < 2 ^ k.plattform.ziel.physicalBits := by change 4096 < 2 ^ (52 : Nat); omega
  have found : mappedRoot.abbildung (access.address / k.plattform.ziel.seitengranule) =
      some ⟨1, rights, 0, .normal⟩ := by
    change mappedRoot.abbildung (0 / k.plattform.ziel.seitengranule) = _
    simp only [Nat.zero_div, mappedRoot, Adressraum.abbildung, List.find?_cons, beq_self_eq_true, ↓reduceIte,
      Option.map_some]
  exact MemFrame.checkIoAccess_mapped (binding := binding) (root := mappedRoot)
    rfl (List.mem_singleton_self _) rfl found bounds (fun equal => nomatch equal) (List.Mem.head _)

private def mappedExtent : MemRegion := ⟨frames, [⟨1, 0⟩]⟩
private def mappedAddress : Sicherheit.Adresse := ⟨⟨1, 0⟩, 0⟩
private def mappedTranslation : IoTranslation := ⟨binding, ⟨1, rights, 0, .normal⟩, 4096⟩

private theorem mappedBooking (op : IommuByteOperation) :
    IoByteBooking s4 entryContext mappedExtent 4096 op mappedAddress := by
  have covers : frames.enthaelt ⟨4096, 4097⟩ := by
    change 4096 ≤ 4096 ∧ 4096 < 4097 ∧ 4097 ≤ 8192
    omega
  refine ⟨List.Mem.tail _ (List.Mem.head _), rfl, covers, List.mem_singleton_self _,
    ⟨frames, rfl, covers, rfl⟩, ?_, ⟨rfl, rfl⟩, ⟨rfl, rfl, Nat.lt_succ_self _⟩⟩
  change (Beobachtung.handoffCellsWith guestByte 1 [tables, frames] 1)[0]? = some (guestByte 1 0)
  exact Beobachtung.handoffCellsWith_lookup guestByte rfl (by
    change 0 < (8192 - 4096) / 1
    omega)

/-- A loaded, attached and mapped PASID has both byte permissions. An offer
    from that physical path with a different PASID reaches routing refusal. -/
theorem ioByteAuthorization_erfuellbar :
    ∃ (k : Katalog) (code : List MemInstruction) (unit : IommuDiscovery k)
      (env : Katalog.Umgebung) (run : MemRun k code (iommu := some unit))
      (cut : Nat) (before after : MemState) (domain virt slot : Nat) (rights : List Speicherdienst)
      (read write denied : IommuRequest) (value : UInt8) (translation : IoTranslation)
      (extent : MemRegion) (address : Sicherheit.Adresse),
      IoMapCut env run cut before after ⟨[], []⟩ domain virt slot rights ∧
      IoByteAuthorization k unit after read 0 .read translation extent address ∧
      IoByteAuthorization k unit after write 0 (.write value) translation extent address ∧
      denied.ingress = read.ingress ∧ unit.paths.admitsIngress denied.ingress ∧
      (after.lokal entryContext).translateIoAccess k.plattform.ziel (denied.access 0 .read) =
        .error .blockedRequester := by
  let input : IommuIngress := ⟨exampleDevice, 0⟩
  let read : IommuRequest := ⟨input, some 1, 0, .read 1⟩
  let write : IommuRequest := ⟨input, some 1, 0, .write [173]⟩
  let denied : IommuRequest := ⟨input, some 2, 0, .read 1⟩
  have ingress : unit.paths.admitsIngress input :=
    ⟨examplePasid, ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩, rfl⟩
  refine ⟨k, code, unit, env, run, 3, s3, s4, 0, 0, 1, rights, read, write, denied, 173,
    mappedTranslation, mappedExtent, mappedAddress, ⟨real, ⟨rfl, rfl, rfl, step3⟩, head3⟩,
    ⟨rfl, ingress, rfl, ?_, mappedBooking .read⟩,
    ⟨rfl, ingress, rfl, ?_, mappedBooking (.write 173)⟩, rfl, ingress, ?_⟩ <;> rfl

private def dmaBus : IoTransport UInt8 := s4.iommu.get (by rfl)
private def input : IommuIngress := ⟨exampleDevice, 0⟩
private def writeRequest : IommuRequest := ⟨input, some 1, 0, .write [173]⟩
private def readRequest : IommuRequest := ⟨input, some 1, 0, .read 1⟩
private def deniedRequest : IommuRequest := ⟨input, some 2, 0, .read 1⟩
private def writeId : IommuRequestId := ⟨0, 0, 4, 0⟩
private def readId : IommuRequestId := ⟨0, 0, 6, 0⟩

private def issueWrite : IommuOffer := ⟨0, .attempt writeRequest⟩
private def completeWrite : IommuOffer := ⟨0, .complete writeId 0⟩
private def issueRead : IommuOffer := ⟨0, .attempt readRequest⟩
private def completeRead : IommuOffer := ⟨0, .complete readId 0⟩
private def issueDenied : IommuOffer := ⟨0, .attempt deniedRequest⟩

private def dmaPolicy : AussenPolitik := { env.politik with iommu := fun
  | 4 => some issueWrite | 5 => some completeWrite | 6 => some issueRead
  | 7 => some completeRead | 8 => some issueDenied | _ => none }
private def dmaEnv : Katalog.Umgebung := { env with politik := dmaPolicy }
private def dmaHw : HwLauf :=
  { hw with politik := dmaPolicy, iommuGelegenheit := fun t => (dmaPolicy.iommu t).isSome }

private theorem physicalIngress : unit.paths.admitsIngress input :=
  ⟨examplePasid, ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩, rfl⟩

private theorem resolveSample (op : IommuByteOperation) :
    dmaBus.visible.resolveByte s4 4096 op = some (frames, mappedAddress) := by
  have first : ¬ tables.enthaelt ⟨4096, 4096 + 1⟩ := by
    change ¬ (0 ≤ 4096 ∧ 4096 < 4097 ∧ 4097 ≤ 4096)
    omega
  have regions : dmaBus.visible.regions = [(tables, [⟨0, 0⟩]), (frames, [⟨1, 0⟩])] := rfl
  have origin : dmaBus.visible.arrival[1]? = some frames := rfl
  have offset : 4096 - frames.von = 0 := rfl
  have booking := mappedBooking op
  have held : s4.buchung.haelt dmaBus.visible.owner mappedAddress.griff (ioSpeicherrecht op) := by
    cases op <;> exact booking.held
  have value : (s4.buchung.umfang 1)[0]? = some (guestByte 1 0) := booking.booked
  have active : (s4.leihen 1).Zugriff := trivial
  simp only [IoVisible.resolveByte, regions, List.findSome?_cons, if_neg first, if_pos booking.covers,
    origin, Option.bind_eq_bind, Option.bind_some, offset, value, if_pos ⟨booking.covers, booking.valid, active, held⟩]

private def written : IoPendingByte :=
  ⟨writeId, writeRequest, 0, .write 173, mappedTranslation, frames, mappedAddress⟩
private def loaded : IoPendingByte :=
  ⟨readId, readRequest, 0, .read, mappedTranslation, frames, mappedAddress⟩

private def permits (bus : IoTransport UInt8) (s : MemState) (request : IommuRequest)
    (cut : Nat) (decision : Except IoPendingFault IoPendingByte) : Prop :=
  request.transfer.length = 1 ∧
  bus.visible.admitByte s request ⟨bus.visible.unit, s.epoche, cut, 0⟩ 0 = some decision

private theorem pendingAtIssue {bus : IoTransport UInt8} {s : MemState} {request cut item}
    (permitted : permits bus s request cut (.ok item)) :
    (bus.issue s cut request).pending = bus.pending ++ [item] := by
  rcases permitted with ⟨length, decision⟩
  simp only [IoTransport.issue, length, List.range_one, List.filterMap_cons, List.filterMap_nil,
    decision, Except.toOption, Option.map_some]

private theorem resolvesIssued {s : MemState} {bus : IoTransport UInt8} {item : IoPendingByte}
    (listed : bus.pending = [item]) (epoch : item.request.epoch = s.epoche)
    (active : bus.visible.resolveByte s item.translation.physical item.operation =
      some (item.extent, item.address))
    (offered : item.issued.transfer.byte item.index = some item.operation)
    (key : (s.buchung.umfang item.address.griff.objekt)[item.address.offset]? = some (guestByte 1 0)) :
    bus.resolveCompletion s item.request item.index = some (0, item, guestByte 1 0) := by
  have position : bus.pending.findIdx?
      (fun pending => decide (pending.request = item.request ∧ pending.index = item.index)) = some 0 := by
    rw [listed]
    exact List.findIdx?_eq_some_iff_getElem.mpr
      ⟨Nat.zero_lt_succ _, decide_eq_true ⟨rfl, rfl⟩, fun j h => (Nat.not_lt_zero _ h).elim⟩
  have itemAt : bus.pending[0]? = some item := by rw [listed]; rfl
  simp only [IoTransport.resolveCompletion, if_neg (fun h => h epoch), position, itemAt,
    Option.bind_eq_bind, Option.bind_some, active, offered, ne_eq, reduceCtorEq,
    not_true_eq_false, or_false, if_false, key]

private theorem dmaEnvironment : Hardware k dmaEnv := by
  have h := real.1
  exact ⟨h.katalog, h.ziel, h.abi, h.kerne, h.float, h.lader, h.mmu, h.pages,
    h.interrupts, h.persistence, h.antwort, h.dma⟩

private theorem dmaConform : dmaHw.konform k dmaEnv :=
  ⟨rfl, real.2.1.2⟩

private theorem dmaCut {t : Nat} {offer : IommuOffer} {read : Option UInt8} {before after : MemState}
    {spur : SchrittSpur Nat UInt8} (step : IommuSchritt k dmaHw t offer read before spur after) :
    ImplSchritt memSetup E.system k dmaHw t before (.iommu offer read, spur) after :=
  .iommu (enabled := rfl) step

private theorem controllerScheduled {cut offer}
    (programmed : dmaPolicy.iommu cut = some offer) (outside : 4 ≤ cut) :
    dmaHw.iommuAngeboten k cut offer := by
  refine ⟨iommuSelected, programmed, rfl, ?_, rfl, (fun _ => rfl), ?_⟩
  · change (if cut < 4 then some 0 else none) = none
    exact if_neg (Nat.not_lt.mpr outside)
  · change (dmaPolicy.iommu cut).isSome = true
    rw [programmed]
    rfl

/-- Both commits and the blocked alternate PASID occur in one loaded run.
    The source program has no enabled context at any of the device cuts. -/
def DmaByteCommitJointAussage : Prop :=
  ∃ (env : Katalog.Umgebung) (run : MemRun k code (iommu := some unit))
      (mapped writtenBefore writtenAfter readBefore readAfter deniedAfter : MemState)
      (readValue : UInt8) (writeTrace readTrace : SchrittSpur Nat UInt8),
    Laeufe E env run ∧
    MemStepAt run 4 mapped (.iommu issueWrite none, ⟨[], []⟩) writtenBefore ∧
    MemStepAt run 5 writtenBefore (.iommu completeWrite none, writeTrace) writtenAfter ∧
    MemStepAt run 6 writtenAfter (.iommu issueRead none, ⟨[], []⟩) readBefore ∧
    MemStepAt run 7 readBefore (.iommu completeRead (some readValue), readTrace) readAfter ∧
    MemStepAt run 8 readAfter (.iommu issueDenied none, ⟨[], []⟩) deniedAfter ∧
    dmaGraphSuffix writtenBefore writtenAfter =
      [⟨.iommu 0 input entryContext, ioByteLabel mappedAddress (.write 173) 0⟩] ∧
    dmaGraphSuffix readBefore readAfter =
      [⟨.iommu 0 input entryContext, ioByteLabel mappedAddress .read readValue⟩] ∧
    dmaGraphSuffix readAfter deniedAfter = [] ∧
    ∃ bus fault, deniedAfter.iommu = some bus ∧ fault ∈ bus.faults ∧
      fault.info.reason = .blockedRequester

theorem dmaByteCommit_erfuellbar : DmaByteCommitJointAussage := by
  let actor : SpeicherAkteur Nat := .iommu 0 input entryContext
  let writes := dmaBus.issue s4 4 writeRequest
  let s5 : MemState := { s4 with iommu := some writes }
  have writeAdmitted : permits dmaBus s4 writeRequest 4 (.ok written) := by
    refine ⟨rfl, ?_⟩
    have translated : translateIoByte dmaBus.visible.route dmaBus.visible.table k.plattform.ziel
        (writeRequest.access 0 (.write 173)) = .ok mappedTranslation := rfl
    simp only [IoVisible.admitByte, show writeRequest.transfer.byte 0 = some (.write 173) from rfl,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, translated,
      show mappedTranslation.physical = 4096 from rfl, resolveSample] <;> rfl
  have writeQueued : writes.pending = [written] := pendingAtIssue writeAdmitted
  have writeResolves : writes.resolveCompletion s5 writeId 0 = some (0, written, guestByte 1 0) :=
    resolvesIssued writeQueued rfl (resolveSample _) rfl (mappedBooking (.write 173)).booked
  obtain ⟨writeEvents, writtenGraph, writeAppend⟩ := ioByteAppend_write_exists s5.initial actor
    Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig mappedAddress 173
  let s6 := writes.commitState s5 0 written writtenGraph
  let afterWrite : IoTransport UInt8 := { writes with pending := writes.pending.eraseIdx 0 }
  let reads := afterWrite.issue s6 6 readRequest
  let s7 : MemState := { s6 with iommu := some reads }
  have readAdmitted : permits afterWrite s6 readRequest 6 (.ok loaded) := by
    refine ⟨rfl, ?_⟩
    have translated : translateIoByte afterWrite.visible.route afterWrite.visible.table k.plattform.ziel
        (readRequest.access 0 .read) = .ok mappedTranslation := rfl
    have checked : afterWrite.visible.resolveByte s6 4096 .read = some (frames, mappedAddress) := resolveSample _
    simp only [IoVisible.admitByte, show readRequest.transfer.byte 0 = some .read from rfl,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, translated,
      show mappedTranslation.physical = 4096 from rfl, checked] <;> rfl
  have readQueued : reads.pending = [loaded] := by
    have empty : afterWrite.pending = [] := by
      change writes.pending.eraseIdx 0 = []
      rw [writeQueued]
      rfl
    change (afterWrite.issue s6 6 readRequest).pending = [loaded]
    rw [pendingAtIssue readAdmitted, empty]
    rfl
  have readResolves : reads.resolveCompletion s7 readId 0 = some (0, loaded, guestByte 1 0) :=
    resolvesIssued readQueued rfl (resolveSample _) rfl (mappedBooking .read).booked
  have graphGood := writeAppend.viele.gut Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig
  obtain ⟨readValue, readEvents, readGraph, readAppend⟩ :=
    ioByteAppend_read_exists s7.initial actor graphGood.1 graphGood.2 mappedAddress
  let s8 := reads.commitState s7 0 loaded readGraph
  let afterRead : IoTransport UInt8 := { reads with pending := reads.pending.eraseIdx 0 }
  let denied := afterRead.issue s8 8 deniedRequest
  let s9 : MemState := { s8 with iommu := some denied }
  let writeTrace : SchrittSpur Nat UInt8 := ⟨writeEvents, []⟩
  let readTrace : SchrittSpur Nat UInt8 := ⟨readEvents, []⟩
  let denyTrace : SchrittSpur Nat UInt8 := ⟨[], []⟩
  have issueWriteStep : ImplSchritt memSetup E.system k dmaHw 4 s4 (.iommu issueWrite none, denyTrace) s5 :=
    dmaCut ⟨controllerScheduled rfl (Nat.le_refl _), dmaBus, rfl, rfl, rfl, rfl,
      physicalIngress, rfl, rfl, rfl⟩
  have writeStep : ImplSchritt memSetup E.system k dmaHw 5 s5 (.iommu completeWrite none, writeTrace) s6 := by
    apply dmaCut
    refine ⟨controllerScheduled rfl (by omega), writes, rfl, rfl, rfl, rfl, ?_⟩
    change (match writes.resolveCompletion s5 writeId 0 with | none => _ | some _ => _)
    rw [writeResolves]
    exact ⟨_, rfl, writeAppend, rfl⟩
  have issueReadStep : ImplSchritt memSetup E.system k dmaHw 6 s6 (.iommu issueRead none, denyTrace) s7 :=
    dmaCut ⟨controllerScheduled rfl (by omega), afterWrite, rfl, rfl, rfl, rfl, physicalIngress, rfl, rfl, rfl⟩
  have readStep : ImplSchritt memSetup E.system k dmaHw 7 s7 (.iommu completeRead (some readValue), readTrace) s8 := by
    apply dmaCut
    refine ⟨controllerScheduled rfl (by omega), reads, rfl, rfl, rfl, rfl, ?_⟩
    change (match reads.resolveCompletion s7 readId 0 with | none => _ | some _ => _)
    rw [readResolves]
    exact ⟨_, rfl, readAppend, rfl⟩
  have deniedStep : ImplSchritt memSetup E.system k dmaHw 8 s8 (.iommu issueDenied none, denyTrace) s9 :=
    dmaCut ⟨controllerScheduled rfl (by omega), afterRead, rfl, rfl, rfl, rfl, physicalIngress, rfl, rfl, rfl⟩
  obtain ⟨tail, initialTail⟩ :=
    Zeitlauf.existiert (fun t => Lauffolge E dmaHw (t + 9)) (some s9)
  let reached : MemRun k code (iommu := some unit) :=
    ⟨start, dmaHw, ⟨(fun
        | 0 => some s0 | 1 => some s1 | 2 => some s2 | 3 => some s3 | 4 => some s4
        | 5 => some s5 | 6 => some s6 | 7 => some s7 | 8 => some s8
        | later + 9 => tail.zustand later),
      (fun
        | 0 | 1 | 2 | 3 => some label
        | 4 => some (.iommu issueWrite none, denyTrace)
        | 5 => some (.iommu completeWrite none, writeTrace)
        | 6 => some (.iommu issueRead none, denyTrace)
        | 7 => some (.iommu completeRead (some readValue), readTrace)
        | 8 => some (.iommu issueDenied none, denyTrace)
        | later + 9 => tail.spur later), fun t => by
          match t with
          | 0 => exact .schritt rfl (.schritt (occurs rfl ⟨0, rfl, rfl, rfl⟩
              (ioHeadAt (selection := unit) (code := code) rfl rfl rfl eval0) eval0 rfl))
          | 1 => exact .schritt rfl (.schritt (occurs rfl ⟨0, rfl, rfl, rfl⟩
              (ioHeadAt (selection := unit) (code := code) rfl rfl rfl eval1) eval1 rfl))
          | 2 => exact .schritt rfl (.schritt (occurs rfl ⟨0, rfl, rfl, rfl⟩ head2 eval2 rfl))
          | 3 => exact .schritt rfl (.schritt (occurs rfl ⟨0, rfl, rfl, rfl⟩ head3 eval3 rfl))
          | 4 => exact .schritt rfl (.schritt issueWriteStep)
          | 5 => exact .schritt rfl (.schritt writeStep)
          | 6 => exact .schritt rfl (.schritt issueReadStep)
          | 7 => exact .schritt rfl (.schritt readStep)
          | 8 =>
            apply Takt.schritt rfl
            change Lauffolge E dmaHw 8 (some s8) (.iommu issueDenied none, denyTrace) (tail.zustand 0)
            rw [initialTail]
            exact .schritt deniedStep
          | later + 9 => exact tail.takt later⟩⟩
  have runValid : Laeufe E dmaEnv reached :=
    ⟨dmaEnvironment, dmaConform, real.2.2.1, (memProgram_geladen dmaEnvironment real.2.2.1).symm, rfl⟩
  refine ⟨dmaEnv, reached, s4, s5, s6, s7, s8, s9, readValue, writeTrace, readTrace, runValid,
    ⟨rfl, rfl, rfl, issueWriteStep⟩, ⟨rfl, rfl, rfl, writeStep⟩,
    ⟨rfl, rfl, rfl, issueReadStep⟩, ⟨rfl, rfl, rfl, readStep⟩, ⟨rfl, rfl, initialTail, deniedStep⟩,
    ?_, ?_, ?_, ?_⟩
  · exact (dmaSuffix_commit writeAppend).1
  · exact (dmaSuffix_commit readAppend).1
  · exact dmaSuffix_empty s8
  · let fault : IoPendingFault :=
      ⟨⟨0, 0, 8, 0⟩, 0, ⟨deniedRequest.access 0 .read, .blockedRequester⟩⟩
    have blocked : afterRead.visible.admitByte s8 deniedRequest ⟨0, 0, 8, 0⟩ 0 = some (.error fault) := rfl
    refine ⟨denied, fault, rfl, ?_, rfl⟩
    apply List.mem_append_right
    change fault ∈ ((List.range deniedRequest.transfer.length).filterMap
      (afterRead.visible.admitByte s8 deniedRequest ⟨0, 0, 8, 0⟩)).filterMap _
    simp only [show deniedRequest.transfer.length = 1 from rfl, List.range_one,
      List.filterMap_cons, List.filterMap_nil, blocked, Option.map_some, List.mem_singleton]

end IommuRouteReach

theorem ioMappingRunCorePacket :
    Waechter.RegistryPacketProof ``MemInstruction.mapIoSpace IoMappingRunCoreAussage :=
  ⟨⟨ioMappingRun, IommuRouteReach.ioMappingRun_erfuellbar⟩⟩

end Gabbro.Core.Ast.LowLevel
