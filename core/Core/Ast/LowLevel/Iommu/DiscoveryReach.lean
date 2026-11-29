module

public import Core.Ast.LowLevel.Iommu.DiscoveryProof
public import Core.Ast.LowLevel.Iommu.AttachmentProof
public import Core.Ast.LowLevel.Iommu.FaultActivation
public import Core.Ast.LowLevel.Iommu.MapRun
public import Core.Ast.LowLevel.Mem.Proofs.NewSpace
import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol

public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine Speicher

private def deviceName : Identifier :=
  ⟨['d'], ⟨'d', [], rfl, by
    unfold isNameStart isLetter
    left
    left
    constructor <;> decide, by intro a h; cases h⟩⟩

private def failureName : Identifier :=
  ⟨['n'], ⟨'n', [], rfl, by
    unfold isNameStart isLetter
    left
    left
    constructor <;> decide, by intro a h; cases h⟩⟩

private def exampleDevice : Objekt := ⟨.virtio, 0⟩

private def exampleRequester : IommuRequester := ⟨0, none⟩

private def examplePasid : IommuRequester := ⟨0, some 1⟩

private def exampleGroup : IommuGroup := ⟨0, [exampleDevice], [exampleRequester, examplePasid], true⟩

private theorem iommuSelected : Plattform.x86_64.katalog.enthaelt .iommu := by
  change Zeile.iommu ∈ Plattform.x86_64.zeilen
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.Mem.tail _ (List.mem_singleton_self _)

private def exampleDiscovery (isolated : Bool) : IommuDiscovery Plattform.x86_64.katalog where
  paths := ⟨fun d r => d = exampleDevice ∧ r ∈ exampleGroup.requesters,
    fun _ _ => False, fun d => d = exampleDevice⟩
  load := ⟨⟨if isolated then [exampleGroup] else []⟩, [exampleDevice]⟩
  covered := by
    constructor
    · exact iommuSelected
    · cases isolated
      · exact ⟨List.nodup_nil, fun _ present => (List.not_mem_nil present).elim⟩
      · refine ⟨List.nodup_singleton _, ?_⟩
        intro group present
        cases List.mem_singleton.mp present
        refine ⟨?_, ?_, List.nodup_singleton _, ?_, ?_, ?_, ?_⟩
        · intro h
          cases h
        · intro h
          cases h
        · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
          intro found
          cases List.mem_singleton.mp found
        · intro other found distinct
          exact (distinct (congrArg IommuGroup.id (List.mem_singleton.mp found))).elim
        · intro requester found
          exact ⟨exampleDevice, List.mem_singleton_self _, rfl, found⟩
        · intro device found
          cases List.mem_singleton.mp found
          refine ⟨⟨exampleRequester, rfl, List.Mem.head _⟩, ?_, ?_, ?_, ?_⟩
          · intro requester eq
            exact eq.2
          · intro peer impossible
            exact (impossible.elim id id).elim
          · intro other requester otherRequester own matched sameRequester
            cases matched.1
            exact List.mem_singleton_self _
          · intro _
            rfl
  faultVector := 1

theorem ioGroupOf_erfuellbar : IoGroupOfJointAussage := by
  intro isolated
  let k := Plattform.x86_64.katalog
  let chosen := exampleDiscovery isolated
  let scope : MemScope := {
    regionen := []
    raeume := []
    marken := []
    ioDevices := [(deviceName, exampleDevice)]
    ioHandlers := [(failureName, 2)] }
  let tree := MemTree.ioGroupOf deviceName failureName
  let op := MemInstruction.ioGroupOf exampleDevice 2
  let env := Katalog.Umgebung.referenz k 1 (fun _ _ => AussenSicht.leer)
  let start : AussenStart := ⟨0, (fun i => if i = 0 then some 0 else none), [],
    (fun _ => none), env.politik.sicht 0 []⟩
  let E := memProgram k [op] (iommu := some chosen)
  let before := (I.startzustand E start).2
  let next := (before.lokal entryContext).reportIoGroup 2 (chosen.load.grantedGroup exampleDevice)
  let after := op.interior next entryContext before
  have wellFormed := Plattform.katalog_wohlgeformt .x86_64
  have hardware : Hardware k env := Katalog.Umgebung.referenz_hardware _ _ _ wellFormed (Nat.zero_lt_succ 0)
  have startOk : E.ZulStart env start :=
    MemUnit.referenceStartAdmitted hardware MemUnit.referenceImageValid List.Pairwise.nil
      (fun _ present => (List.not_mem_nil present).elim)
  have accepted : Annahme.Akzeptiert E := memProgramAkzeptiert k [op] wellFormed (iommu := some chosen)
  have loaded : (before.lokal entryContext).ioLoad = some chosen.load := rfl
  have evaluated : op.evaluate k.plattform.ziel before entryContext = some next :=
    MemFrame.discoverIoGroup_exact.mpr ⟨k, chosen.load, rfl, loaded, iommuSelected,
      by cases isolated <;> exact List.mem_singleton_self _, Nat.zero_lt_succ 1, rfl⟩
  have head : E.system.kopf before entryContext = some op := by
    change memHead k.plattform.ziel [op] before entryContext = some op
    exact memHead_singleton.mpr ⟨rfl, rfl, rfl, by rw [evaluated]; rfl⟩
  have step : op.step k.plattform.ziel entryContext before () [op.schrittPlan before entryContext] after :=
    ⟨next, evaluated, rfl, rfl⟩
  have resolved : elaborateMemIn k scope tree = some op := rfl
  refine ⟨k, chosen, scope, tree, exampleDevice, 2, env, start, next, hardware, startOk, accepted,
    (memDruckKern _ tree).2, resolved, .start, head, evaluated, ⟨op, head, step⟩,
    ⟨op, head, step⟩, ?_⟩
  cases isolated
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨0, rfl, List.mem_singleton_self 0, rfl⟩

private theorem ioHeadAt {k : Katalog} {code : List MemInstruction} {selection : IommuDiscovery k}
    {s : MemState} {op : MemInstruction} {frame : MemFrame}
    (running : s.status entryContext = .laeuft)
    (here : code[(s.lokal entryContext).pc]? = some op)
    (dispatch : op.dispatch (s.lokal entryContext) = some op)
    (evaluated : op.evaluate k.plattform.ziel s entryContext = some frame) :
    (memProgram k code (iommu := some selection)).system.kopf s entryContext = some op := by
  change memHead k.plattform.ziel code s entryContext = some op
  simp only [memHead, running, ↓reduceIte, here, dispatch, evaluated,
    Option.bind_eq_bind, Option.bind_some, Option.isSome_some, if_true]

theorem attachIoGroup_erfuellbar : AttachIoGroupJointAussage := by
  intro policy
  let k := Plattform.x86_64.katalog
  let selected := exampleDiscovery true
  let env := Katalog.Umgebung.referenz k 1 (fun _ _ => AussenSicht.leer)
  let extent : Strecke := ⟨0, 4096⟩
  let start : AussenStart := ⟨0, (fun i => if i = 0 then some 0 else none), [extent],
    (fun _ => none), env.politik.sicht 0 []⟩
  let scope : MemScope := {
    regionen := []
    raeume := []
    marken := []
    ioGroupNames := [(deviceName, 0)]
    ioSpaceNames := [failureName] }
  let tree := MemTree.attachIoGroup deviceName failureName policy
  let op := MemInstruction.attachIoGroup 0 0 (policy.getD false)
  let alloc := MemInstruction.newIoSpace 0
  let discover := MemInstruction.ioGroupOf exampleDevice 2
  let setup := [alloc, discover]
  let E := memProgram k (setup ++ [op]) (iommu := some selected)
  let s0 := (I.startzustand E start).2
  let root : Adressraum := ⟨extent, [], 0, [], false⟩
  let frame1 : MemFrame := { (s0.lokal entryContext) with result := some (.ioSpace 0), ioSpaces := [root] }
  let s1 := alloc.interior frame1 entryContext s0
  let frame2 := (s1.lokal entryContext).reportIoGroup 2 (some exampleGroup)
  let s2 := discover.interior frame2 entryContext s1
  let binding : IoAttachment := ⟨exampleGroup, 0, policy.getD false⟩
  let frame3 := (s2.lokal entryContext).bindIoGroup binding
  let after := op.interior frame3 entryContext s2
  have wellFormed := Plattform.katalog_wohlgeformt .x86_64
  have hardware : Hardware k env := Katalog.Umgebung.referenz_hardware _ _ _ wellFormed (Nat.zero_lt_succ 0)
  have startOk : E.ZulStart env start := by
    apply MemUnit.referenceStartAdmitted hardware MemUnit.referenceImageValid
    · exact List.Pairwise.cons (by intro a absent; cases absent) List.Pairwise.nil
    · intro region member
      cases List.mem_singleton.mp member
      refine ⟨by change 0 < 4096; omega, by change 4096 ≤ 2 ^ (52 : Nat); omega, ?_⟩
      intro endpoint device enabled mmio
      cases endpoint <;> cases enabled
      · cases mmio
      · exact Or.inl (by change 4096 ≤ 0x10000000; omega)
  have accepted : Annahme.Akzeptiert E :=
    memProgramAkzeptiert k (setup ++ [op]) wellFormed (iommu := some selected)
  have aligned : extent.seiten k.plattform.ziel := by
    change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat) ∧ 0 % 4096 = 0 ∧ 4096 % 4096 = 0
    omega
  have eval0 : alloc.evaluate k.plattform.ziel s0 entryContext = some frame1 :=
    allocateIoSpace_exact.mpr ⟨k, ⟨extent, [⟨0, 0⟩]⟩, rfl, rfl, rfl, iommuSelected, aligned, rfl⟩
  have head0 : E.system.kopf s0 entryContext = some alloc :=
    ioHeadAt rfl rfl rfl eval0
  have run0 : E.system.IErreichbar s0 s1 :=
    .schritt entryContext () [alloc.schrittPlan s0 entryContext] .start
      ⟨alloc, head0, ⟨frame1, eval0, rfl, rfl⟩⟩
  have eval1 : discover.evaluate k.plattform.ziel s1 entryContext = some frame2 :=
    MemFrame.discoverIoGroup_exact.mpr ⟨k, selected.load, rfl, rfl, iommuSelected,
      List.mem_singleton_self _, Nat.lt_succ_self 1, rfl⟩
  have head1 : E.system.kopf s1 entryContext = some discover :=
    ioHeadAt rfl rfl rfl eval1
  have run1 : E.system.IErreichbar s0 s2 :=
    .schritt entryContext () [discover.schrittPlan s1 entryContext] run0
      ⟨discover, head1, ⟨frame2, eval1, rfl, rfl⟩⟩
  have eval2 : op.evaluate k.plattform.ziel s2 entryContext = some frame3 := by
    refine MemFrame.attachIoGroup_exact.mpr ⟨k, selected.load, root, exampleGroup, rfl, rfl, rfl, rfl,
      ⟨iommuSelected, List.mem_singleton_self _, fun _ => rfl, rfl, rfl⟩, rfl⟩
  have head2 : E.system.kopf s2 entryContext = some op :=
    ioHeadAt rfl rfl (by cases policy <;> rfl) eval2
  have step : op.step k.plattform.ziel entryContext s2 () [op.schrittPlan s2 entryContext] after :=
    ⟨frame3, eval2, rfl, rfl⟩
  refine ⟨k, selected, scope, tree, env, start, setup, s2, frame3, 0, 0, exampleGroup, hardware, startOk,
    accepted, (memDruckKern _ tree).2, rfl, run1, head2, eval2, ⟨op, head2, step⟩, ⟨op, head2, step⟩,
    rfl, rfl, rfl⟩

theorem dmaFaultEntryMeaning : DmaFaultEntryMeaningAussage :=
  fun _ _ _ _ _ => MemFrame.declareDmaFaultEntry_exact

theorem dmaFaultEntryOrigin : DmaFaultEntryOriginAussage := by
  intro form k scope tree body checked
  cases tree
  case dmaFaultEntry parameter =>
    obtain ⟨offset, binding, equal⟩ := Option.map_eq_some_iff.mp checked
    cases equal
    exact ⟨parameter, HEq.rfl, binding⟩
  case mapSpace space address frames rights kind =>
    cases kind <;> simp only [elaborateMemIn, elaborateMemAt] at checked
    all_goals first
      | (split at checked <;> simp only [elaborateMem, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, and_false,
          exists_false] at checked)
      | simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, reduceCtorEq, and_false, exists_false, ite_eq_right_iff] at checked
  all_goals
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem, Option.map_eq_some_iff,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at checked
  case vmNew =>
    split at checked
    · simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at checked
    · cases checked

theorem dmaFaultEntry_erfuellbar : DmaFaultEntryJointAussage := by
  let k := Plattform.x86_64.katalog
  let unit := exampleDiscovery true
  let env := Katalog.Umgebung.referenz k 1 (fun _ _ => AussenSicht.leer)
  let start : AussenStart := ⟨0, (fun i => if i = 0 then some 0 else none), [],
    (fun _ => none), env.politik.sicht 0 []⟩
  let scope : MemScope := { regionen := [], raeume := [], marken := [], ioFaultBody := some 1 }
  let tree := MemTree.dmaFaultEntry failureName
  let op := MemInstruction.declareDmaFaultEntry 1
  let code := [op, .newIoSpace 0]
  let E := memProgram k code (iommu := some unit)
  let initial := (I.startzustand E start).2
  let frame : MemFrame := { (initial.lokal entryContext) with
    ioFaultEntry := some 1, result := some (.ioFaultDeclared 1) }
  let installed := op.interior frame entryContext initial
  let irq := Unterbrechung.maskierbar unit.faultVector 0
  let event := Ereignis.interrupt 0 irq .handler
  let info : IommuFaultInfo := ⟨⟨exampleDevice, exampleRequester, 0, .read⟩, .blockedRequester⟩
  let cut : Gelegenheit :=
    ⟨none, fun _ => true, [.erhoben 0 irq, .zustellen 0 (1, 0) irq], fun _ => false, false, false, 0⟩
  let hw : HwLauf := ⟨fun _ => cut, env.politik⟩
  let handler := Kontext.handler 0 unit.faultVector (Nat.pair 1 0)
  have wellFormed := Plattform.katalog_wohlgeformt .x86_64
  have hardware : Hardware k env := Katalog.Umgebung.referenz_hardware _ _ _ wellFormed (Nat.zero_lt_succ 0)
  have startOk : E.ZulStart env start :=
    MemUnit.referenceStartAdmitted hardware MemUnit.referenceImageValid List.Pairwise.nil
      (fun _ member => (List.not_mem_nil member).elim)
  have accepted : Annahme.Akzeptiert E := memProgramAkzeptiert k code wellFormed (iommu := some unit)
  have evaluated : op.evaluate k.plattform.ziel initial entryContext = some frame :=
    MemFrame.declareDmaFaultEntry_exact.mpr
      ⟨k, unit.load, rfl, rfl, iommuSelected, rfl, Nat.zero_lt_succ 0, rfl⟩
  have head : E.system.kopf initial entryContext = some op :=
    ioHeadAt rfl rfl rfl evaluated
  have localStep : op.step k.plattform.ziel entryContext initial () [op.schrittPlan initial entryContext] installed :=
    ⟨frame, evaluated, rfl, rfl⟩
  have initialGraph : installed.graph = Speicher.Zustand.leer := rfl
  have consistent : installed.graph.graph.Konsistent := by
    rw [initialGraph]
    exact Speicher.Zustand.leer_konsistent
  have complete : installed.graph.graph.Vollstaendig := by
    rw [initialGraph]
    exact Speicher.Zustand.leer_vollstaendig
  let label := aussenEtikett memSetup event
  obtain ⟨graph, written⟩ := Speicher.Zustand.schritt_ohne_lesen consistent complete
    (.aussen : SpeicherAkteur Nat) label (by intro impossible; cases impossible)
  let spur : SchrittSpur Nat UInt8 := ⟨[(.aussen, label)], [event]⟩
  let delivered := { Zustellzustand installed cut 0 (1, 0) irq handler false with graph := graph }
  have recorded : Speicherfolge installed.initial .aussen installed.graph [label] spur.speicher graph :=
    .cons (.ohne (Or.inl rfl)) written (.nil _)
  have pending : UnterbrechungAusstehend installed hw 1 0 (1, 0) irq := by
    refine ⟨Nat.zero_le 1, Nat.le_refl 1, rfl, ?_, rfl⟩
    intro absent
    cases absent
  have actual : UnterbrechungsSchritt memSetup hw 1 (1, 0) installed spur delivered :=
    ⟨0, irq, handler, false, rfl, pending, NimmtUnterbrechung.handler_bei ⟨rfl, rfl⟩ (Nat.le_refl 0),
      rfl, rfl, recorded, rfl⟩
  let after := installFaultArgument delivered handler 1 info
  have activated : DmaFaultEntryStep unit hw (fun _ => some info) (fun _ => installed) 1 0 unit.faultVector
      (1, 0) installed info spur after :=
    ⟨rfl, ⟨rfl, ⟨rfl, List.Mem.head _⟩, rfl⟩, rfl, rfl, Nat.succ_ne_zero 0,
      1, 0, delivered, rfl, rfl, actual, rfl⟩
  refine ⟨k, unit, scope, tree, env, start, 1, frame, hw, info, spur, after, hardware, startOk, accepted,
    (memDruckKern _ tree).2, rfl, evaluated, ⟨op, head, localStep⟩, ⟨op, head, localStep⟩, activated, ?_⟩
  change (after.lokal handler).result = some (.ioFault info)
  simp only [after, installFaultArgument, Function.update_self]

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
private def mapping := MemInstruction.mapIoSpace 0 0 1 [.read]
private def code := [allocate, discover, attach, mapping]
private def E := memProgram k code (iommu := some unit)
private def hw : HwLauf :=
  ⟨fun cut => ⟨if cut < 4 then some 0 else none, fun _ => false, [], fun _ => false, false, false, 0⟩,
    env.politik⟩

private def s0 := memLoadedStart k start 1 (ioLoad := some unit.load)
private def space : Adressraum := ⟨tables, [], 0, [], false⟩
private def frame0 : MemFrame := { s0.lokal entryContext with result := some (.ioSpace 0), ioSpaces := [space] }
private def s1 := allocate.successor frame0 0 entryContext s0
private def frame1 := (s1.lokal entryContext).reportIoGroup 2 (some exampleGroup)
private def s2 := discover.successor frame1 1 entryContext s1
private def binding : IoAttachment := ⟨exampleGroup, 0, true⟩
private def frame2 := (s2.lokal entryContext).bindIoGroup binding
private def s3 := attach.successor frame2 2 entryContext s2
private def mappedRoot : Adressraum := { space with entries := [(0, ⟨1, [.read], 0, .normal⟩)] }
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

private theorem occurs {op : MemInstruction} {cut : Nat} {s : MemState} {next : MemFrame}
    (ready : KannSchreiten hw cut entryContext s) (head : E.system.kopf s entryContext = some op)
    (evaluated : op.evaluate k.plattform.ziel s entryContext = some next)
    (trace : op.schrittSpur s entryContext = label.2) :
    ImplSchritt memSetup E.system k hw cut s label (op.successor next cut entryContext s) := by
  change ImplSchritt memSetup E.system k hw cut s (.kontext entryContext (), label.2)
    (op.successor next cut entryContext s)
  rw [← trace]
  exact .kontext rfl ready ⟨op, head, ⟨next, evaluated, rfl, rfl⟩⟩ (op.vollzug next cut entryContext s)

private theorem step2 : ImplSchritt memSetup E.system k hw 2 s2 label s3 :=
  occurs ⟨0, rfl, rfl, rfl⟩ head2 eval2 rfl

private theorem step3 : ImplSchritt memSetup E.system k hw 3 s3 label s4 :=
  occurs ⟨0, rfl, rfl, rfl⟩ head3 eval3 rfl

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

private def run : MemRun k code (iommu := some unit) :=
  ⟨start, hw, ⟨(fun
      | 0 => some s0 | 1 => some s1 | 2 => some s2 | 3 => some s3 | _ => some s4),
    (fun cut => if cut < 4 then some label else none), fun cut => by
      match cut with
      | 0 =>
        exact .schritt rfl (.schritt
          (occurs ⟨0, rfl, rfl, rfl⟩ (ioHeadAt (selection := unit) (code := code) rfl rfl rfl eval0) eval0 rfl))
      | 1 =>
        exact .schritt rfl (.schritt
          (occurs ⟨0, rfl, rfl, rfl⟩ (ioHeadAt (selection := unit) (code := code) rfl rfl rfl eval1) eval1 rfl))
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
  refine ⟨k, code, unit, env, run, 3, s3, s4, 0, 0, 1, [.read], access, 4096, 0,
    memProgramAkzeptiert k code (Plattform.katalog_wohlgeformt .x86_64) (iommu := some unit),
    ⟨real, ⟨rfl, rfl, rfl, step3⟩, head3⟩, rfl,
    ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩, rfl, ?_⟩
  have bounds : 4096 < 2 ^ k.plattform.ziel.physicalBits := by change 4096 < 2 ^ (52 : Nat); omega
  have found : mappedRoot.abbildung (access.address / k.plattform.ziel.seitengranule) =
      some ⟨1, [.read], 0, .normal⟩ := by
    change mappedRoot.abbildung (0 / k.plattform.ziel.seitengranule) = _
    simp only [Nat.zero_div, mappedRoot, Adressraum.abbildung, List.find?_cons, beq_self_eq_true, ↓reduceIte,
      Option.map_some]
  exact MemFrame.checkIoAccess_mapped (binding := binding) (root := mappedRoot)
    rfl (List.mem_singleton_self _) rfl found bounds (fun equal => nomatch equal) (List.mem_singleton_self _)

end IommuRouteReach

theorem ioMappingRunCorePacket :
    Waechter.RegistryPacketProof ``MemInstruction.mapIoSpace IoMappingRunCoreAussage :=
  ⟨⟨ioMappingRun, IommuRouteReach.ioMappingRun_erfuellbar⟩⟩

end Gabbro.Core.Ast.LowLevel
