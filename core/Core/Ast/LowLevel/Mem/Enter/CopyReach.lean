module

public import Core.Ast.LowLevel.Mem.Enter.CopySource
import Core.Ast.LowLevel.Mem.Enter.Reach

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text

/-- The loader provides separate live grants for the stage-two root, mapped RAM
    and ordinary host buffer. The same accepted prefix serves both copy directions. -/
def GuestCopySetupAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (unit : VirtUnit) (start : AussenStart)
    (hw : HwLauf) (code : List MemInstruction) (s : MemState) (entry : VirtEntry),
    let c := entryContext
    let root : Strecke := ⟨0, 4096⟩
    let ram : Strecke := ⟨4096, 8192⟩
    let buf : Strecke := ⟨8192, 12288⟩
    let E := memProgram k code (some (MemVirtHost.ofUnit h unit))
    Hardware k h ∧ VirtUnitAussage k h unit ∧ E.ZulStart h start ∧ hw.konform k h ∧
    E.system.ImplErreichbar (I.startzustand E start).2 s ∧
    (s.kerne 0).laeuft = some c ∧ s.status c = .laeuft ∧ (s.lokal c).pc = code.length ∧
    (s.lokal c).result = some (.vm 0) ∧ s.SpeicherGut ∧
    (∀ cut, hw.gelegenheit cut 0 ∧ (hw.angebot cut).crash = false) ∧
    start.regions = [root, ram, buf] ∧ (s.lokal c).arrivalRegions = start.regions ∧
    s.buchung = memStartBooking start ∧
    heldMemRegion k.plattform.ziel s c 2 = some ⟨buf, [⟨2, 0⟩]⟩ ∧
    guestMachineSetup.speicherGriff s c (guestByte 2 0) = some ⟨2, 0⟩ ∧
    (∀ direction, (⟨direction, 0, 0, 1, 2, 0, code.length + 1⟩ : GuestCopySpan).bind
      k.plattform.ziel s c = some ⟨entry, ⟨buf, [⟨2, 0⟩]⟩⟩) ∧
    (∀ access : GuestByteAccess,
      GuestMachineByteRight s c access 4096 (guestByte 1 0) ∧
      GuestMachineByteRight s c access 8192 (guestByte 2 0)) ∧
    entry.translated k.plattform.ziel 0 .read = .ok (4096, 0) ∧
    entry.translated k.plattform.ziel 0 .write = .ok (4096, 0)

private theorem copyRangeBound (z : ZielDaten) (bits : z.physicalBits = 52)
    (root ram buf : Strecke)
    (rootFixed : root = ⟨0, 4096⟩) (ramFixed : ram = ⟨4096, 8192⟩)
    (bufFixed : buf = ⟨8192, 12288⟩) :
    ∀ region ∈ [root, ram, buf], region.von < region.bis ∧ region.bis ≤ 2 ^ z.physicalBits := by
  subst root
  subst ram
  subst buf
  intro region member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · change 0 < 4096 ∧ 4096 ≤ 2 ^ z.physicalBits
    rw [bits]
    omega
  · change 4096 < 8192 ∧ 8192 ≤ 2 ^ z.physicalBits
    rw [bits]
    omega
  · change 8192 < 12288 ∧ 12288 ≤ 2 ^ z.physicalBits
    rw [bits]
    omega

theorem guestCopySetup_erfuellbar : GuestCopySetupAussage := by
  let k := Plattform.x86_64.katalog
  let z := k.plattform.ziel
  let h := Katalog.Umgebung.referenz k 1 (fun _ _ => AussenSicht.leer)
  let supports := fun (core : Nat) (_ : VirtConfig) => core == 0
  let unit : VirtUnit := ⟨supports, fun entry request result =>
    k.enthaelt .virtUnit ∧ entry.core < h.kernzahl ∧ supports entry.core entry.config = true ∧
      entry.permits h.ziel request result⟩
  let root : Strecke := ⟨0, 4096⟩
  let ram : Strecke := ⟨4096, 8192⟩
  let buf : Strecke := ⟨8192, 12288⟩
  let start : AussenStart := ⟨0, (fun i => if i = 0 then some 0 else none), [root, ram, buf],
    (fun _ => none), AussenSicht.leer⟩
  let hw : HwLauf := ⟨fun _ => ⟨some 0, fun _ => false, [], fun _ => false, false, false, 0⟩, h.politik, fun _ => false⟩
  let create := MemInstruction.newGuestSpace 0
  let rights : List Speicherdienst := [.read, .write]
  let map := MemInstruction.mapSpace 0 0 1 rights
  let new := MemInstruction.vmNew 0 []
  let code := [create, map, new]
  let host := some (MemVirtHost.ofUnit h unit)
  let E := memProgram k code host
  let c := entryContext
  let s0 := (I.startzustand E start).2
  let space0 : Adressraum := ⟨root, [], 0, [], true⟩
  let f1 : MemFrame := { s0.lokal c with result := some (.space 0), spaces := [space0] }
  let s1 := f1.advance c s0
  let cell : Seiteneintrag := ⟨1, rights, 0, .normal⟩
  let space2 : Adressraum := { space0 with entries := [(0, cell)] }
  let f2 : MemFrame := { s1.lokal c with result := some .mapped, spaces := [space2] }
  let s2 := f2.advance c s1
  let config := VirtConfig.ofClauses z.physicalBits []
  let vm : MemVm := { space := 0, config := config }
  let f3 : MemFrame := { s2.lokal c with result := some (.vm 0), vms := [vm] }
  let s := f3.advance c s2
  let entry : VirtEntry := ⟨0, config, root, space2.abbildung, 4⟩
  have granule : z.seitengranule = 4096 := rfl
  have bits : z.physicalBits = 52 := rfl
  have rootAligned : root.seiten z := by
    change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat) ∧ 0 % 4096 = 0 ∧ 4096 % 4096 = 0
    omega
  have ramAligned : ram.seiten z := by
    change 4096 < 8192 ∧ 8192 ≤ 2 ^ (52 : Nat) ∧ 4096 % 4096 = 0 ∧ 8192 % 4096 = 0
    omega
  have virtualZero : z.virtuell 0 := Or.inl (Nat.two_pow_pos _)
  have valid : validVirtualRange z 0 1 := by
    simp only [validVirtualRange, granule, Nat.zero_mod, Nat.zero_lt_one, true_and, decide_true,
      List.range_one, List.all_cons, List.all_nil, Bool.true_and, zero_add, zero_mul,
      decide_eq_true virtualZero]
  have allocate : create.evaluate z s0 c = some f1 := by
    have held : heldMemRegion z s0 c 0 = some ⟨root, [⟨0, 0⟩]⟩ := rfl
    simp only [create, MemInstruction.evaluate, allocateAddressSpace, held,
      Option.bind_eq_bind, Option.bind_some, if_pos rootAligned]
    rfl
  have maps : map.evaluate z s1 c = some f2 := by
    have found : (s1.lokal c).spaces[0]? = some space0 := by
      simp only [s1, MemFrame.advance, Function.update_self]
      rfl
    have held : heldMemRegion z s1 c 1 = some ⟨ram, [⟨1, 0⟩]⟩ := by
      simp only [heldMemRegion, s1, MemFrame.advance, Function.update_self]
      rfl
    have enabled : z.ramMappingKind .normal = true ∧ rights ≠ [] ∧
        ram.seiten z ∧ (validVirtualRange z 0 1 = true ∧
          ((List.range 1).all fun i => (space0.abbildung (0 / z.seitengranule + i)).isNone) = true ∧
          (space0.ausstehend.all fun token =>
            (List.range 1).all fun i => decide (¬ token.contains (0 / z.seitengranule + i))) = true) :=
      ⟨rfl, List.cons_ne_nil _ _, ramAligned, valid, rfl, rfl⟩
    simp only [map, MemInstruction.evaluate, found, held, Option.bind_eq_bind, Option.bind_some,
      MemFrame.installMapping]
    have pages : (ram.bis - ram.von) / z.seitengranule = 1 := by
      change (8192 - 4096) / 4096 = 1
      omega
    have base : ram.von / z.seitengranule = 1 := by
      change 4096 / 4096 = 1
      omega
    rw [pages, if_pos enabled]
    simp only [s1, MemFrame.advance, Function.update_self, base, Nat.zero_div, Nat.zero_add,
      Nat.add_zero, List.range_one, List.map_cons, List.map_nil]
    rfl
  have wf : space2.Wohlgeformt z := by
    refine ⟨rootAligned, List.nodup_singleton _, ?_⟩
    intro item member
    cases List.mem_singleton.mp member
    refine ⟨?_, ?_, List.cons_ne_nil _ _, Nat.le_refl _, fun token absent => ?_⟩
    · simpa only [Nat.zero_mul] using virtualZero
    · change (1 + 1) * z.seitengranule ≤ 2 ^ z.physicalBits
      rw [granule, bits]
      omega
    · cases absent
  have pagesReady (state : MemState) (covered : (state.lokal c).covered state ram = true)
      (roots : (state.lokal c).spaces = [space2]) :
      (space2.entries.all fun (_, e) => (state.lokal c).stageTwoPageReady z state e) = true := by
    have extent : (⟨1 * z.seitengranule, (1 + 1) * z.seitengranule⟩ : Strecke) = ram := by
      rw [granule, show 1 * 4096 = 4096 by omega, show (1 + 1) * 4096 = 8192 by omega]
    simp only [space2, List.all_cons, List.all_nil, Bool.and_true, MemFrame.stageTwoPageReady,
      show cell.frame = 1 by rfl, extent, roots, covered]
    rfl
  have twoReady : stageTwoTableReady z s2 c 0 space2 := by
    refine ⟨rfl, ?_, wf, rfl, pagesReady s2 rfl rfl, rfl, rfl⟩
    intro impossible; cases impossible
  have supported : (s2.lokal c).virtSupported z config = true := by
    simp only [MemFrame.virtSupported, show (s2.lokal c).virtHost = some (0, MemVirtHost.ofUnit h unit) from rfl,
      Option.any_some, show (s2.lokal c).deviceCatalogue = some k from rfl, MemVirtHost.ofUnit,
      show k.enthaelt .virtUnit from virtSelected, show 0 < h.kernzahl from Nat.zero_lt_succ _,
      decide_true, Bool.true_and, and_self, true_and, unit, supports]
    rfl
  have createsVm : new.evaluate z s2 c = some f3 := by
    apply (vmNewMeaning _ _ _ _ _ _).mpr
    refine ⟨0, MemVirtHost.ofUnit h unit, space2, rfl, rfl, rfl, rfl, twoReady, rfl, ?_⟩
    simp only [MemFrame.vmCreation, supported, if_true]
    rfl
  have head {before : MemState} {command : MemInstruction} {result : MemFrame}
      (running : before.status c = .laeuft)
      (site : code[(before.lokal c).pc]? = some command)
      (dispatch : command.dispatch (before.lokal c) = some command)
      (accepted : command.evaluate z before c = some result) :
      E.system.kopf before c = some command := by
    change memHead z code before c = some command
    simp only [memHead, running, if_pos (show c = entryContext from rfl), site,
      Option.bind_eq_bind, Option.bind_some, dispatch, accepted, Option.isSome_some, if_true]
  have head0 := head (before := s0) (command := create) rfl rfl rfl allocate
  have head1 := head (before := s1) (command := map) rfl rfl rfl maps
  have head2 := head (before := s2) (command := new) rfl rfl rfl createsVm
  have reached : E.system.ImplErreichbar s0 s :=
    .schritt c () [new.schrittPlan s2 c]
      (.schritt c () [map.schrittPlan s1 c]
        (.schritt c () [create.schrittPlan s0 c] .start ⟨create, head0, ⟨f1, allocate, rfl, rfl⟩⟩)
        ⟨map, head1, ⟨f2, maps, rfl, rfl⟩⟩)
      ⟨new, head2, ⟨f3, createsVm, rfl, rfl⟩⟩
  have hardware : Hardware k h :=
    Katalog.Umgebung.referenz_hardware _ _ _ (Plattform.katalog_wohlgeformt .x86_64) (Nat.zero_lt_succ 0)
  have pairwise : [root, ram, buf].Pairwise Strecke.getrennt := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · intro later member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Or.inl (Nat.le_refl 4096)
      · exact Or.inl (show 4096 ≤ 8192 by omega)
    · intro later member
      cases List.mem_singleton.mp member
      exact Or.inl (Nat.le_refl 8192)
  have admitted : E.ZulStart h start := by
    apply MemUnit.referenceStartAdmitted (k := k) (h := h) (regions := [root, ram, buf]) hardware
      MemUnit.referenceImageValid pairwise
    intro extent member
    obtain ⟨ordered, bounded⟩ := copyRangeBound z bits root ram buf rfl rfl rfl extent member
    refine ⟨ordered, bounded, ?_⟩
    intro endpoint device selected mmio
    cases endpoint <;> cases selected
    · cases mmio
    · refine Or.inl ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · change 4096 ≤ 0x10000000
        omega
      · change 8192 ≤ 0x10000000
        omega
      · change 12288 ≤ 0x10000000
        omega
  have conform : hw.konform k h := by
    refine ⟨rfl, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro core selected
      change some 0 = some core at selected
      cases selected
      exact Nat.zero_lt_succ 0
    · intro _ absent; cases absent
    · intro _ absent; cases absent
    · intro _ absent; cases absent
    · rintro (absent | absent) <;> cases absent
  have bound : bindVirtEntry z s c 0 0 config = some entry := by
    apply (stageTwoBinding _ _ _ _ _ _ _).mpr
    refine ⟨space2, rfl, ⟨rfl, rfl, ?_, wf, rfl, pagesReady s rfl rfl, rfl, rfl⟩, rfl⟩
    intro impossible; cases impossible
  have bufferHeld : heldMemRegion z s c 2 = some ⟨buf, [⟨2, 0⟩]⟩ := by
    let region : MemRegion := ⟨buf, [⟨2, 0⟩]⟩
    have installed : ((s.lokal c).regions[2]?).join = some region := rfl
    have live : region.live s = true := rfl
    have tables : (s.lokal c).spaces = [space2] := rfl
    have io : (s.lokal c).ioSpaces = [] := rfl
    have separateRoot : buf.getrennt root := Or.inr (show 4096 ≤ 8192 by omega)
    have separateRam : buf.getrennt ram := Or.inr (Nat.le_refl 8192)
    have extent : (⟨1 * z.seitengranule, (1 + 1) * z.seitengranule⟩ : Strecke) = ram := by
      rw [granule, show 1 * 4096 = 4096 by omega, show (1 + 1) * 4096 = 8192 by omega]
    have free : (s.lokal c).unreserved z.seitengranule buf = true := by
      simp only [MemFrame.unreserved, tables, io, List.all_cons, List.all_nil, Bool.and_true,
        Adressraum.unreserved, space2, show space0.tabellen = root from rfl,
        show space0.ausstehend = [] from rfl, show cell.frame = 1 from rfl, extent,
        decide_eq_true separateRoot, decide_eq_true separateRam] <;> rfl
    have freeRegion : (s.lokal c).unreserved z.seitengranule region.extent = true := free
    simp only [heldMemRegion, installed, Option.bind_eq_bind, Option.bind_some, live, freeRegion,
      Bool.and_self, if_true] <;> rfl
  have setup (direction : GuestCopyDirection) :
      (⟨direction, 0, 0, 1, 2, 0, code.length + 1⟩ : GuestCopySpan).bind z s c =
        some ⟨entry, ⟨buf, [⟨2, 0⟩]⟩⟩ := by
    have support : (s.lokal c).virtSupported z config = true := supported
    have ready : MemFrame.virtCoreReady s c = true := rfl
    have localHost : (s.lokal c).virtHost = some (0, MemVirtHost.ofUnit h unit) := rfl
    have localVm : (s.lokal c).vms[0]? = some vm := rfl
    have range : 0 + 1 ≤ 2 ^ config.guestPhysicalBits ∧ buf.von + 0 + 1 ≤ buf.bis := by
      change 1 ≤ 2 ^ (52 : Nat) ∧ 8193 ≤ 12288
      omega
    simp only [GuestCopySpan.bind, ready, if_true, localHost, localVm, Option.bind_eq_bind,
      Option.bind_some, show vm.space = 0 from rfl, show vm.config = config from rfl, bound, bufferHeld,
      support, decide_eq_true range, Bool.and_self]
  have slots : (s.lokal c).regions =
      [some ⟨root, [⟨0, 0⟩]⟩, some ⟨ram, [⟨1, 0⟩]⟩, some ⟨buf, [⟨2, 0⟩]⟩] := rfl
  have booked {slot extent} (atSlot : [root, ram, buf][slot]? = some extent)
      (nonempty : 0 < extent.bis - extent.von) :
      (s.buchung.umfang slot)[0]? = some (Nat.pair slot 0) := by
    change (Beobachtung.handoffCellsWith guestByte 1 [root, ram, buf] slot)[0]? = some (guestByte slot 0)
    exact Beobachtung.handoffCellsWith_lookup guestByte atSlot (by
      simpa only [Nat.div_one] using nonempty)
  have ramNonempty : 0 < ram.bis - ram.von := Nat.sub_pos_of_lt ramAligned.1
  have bufferOrdered : buf.von < buf.bis := by
    change 8192 < 12288
    omega
  have bufNonempty : 0 < buf.bis - buf.von := Nat.sub_pos_of_lt bufferOrdered
  have ramBook := booked (slot := 1) (extent := ram) rfl ramNonempty
  have bufBook := booked (slot := 2) (extent := buf) rfl bufNonempty
  have rootMissRam : ¬ (root.enthaelt ⟨ram.von, ram.von + 1⟩ ∧
      (⟨root, [⟨0, 0⟩]⟩ : MemRegion).live s = true) := by
    change ¬ ((0 ≤ 4096 ∧ 4096 < 4096 + 1 ∧ 4096 + 1 ≤ 4096) ∧ _)
    omega
  have rootMissBuf : ¬ (root.enthaelt ⟨buf.von, buf.von + 1⟩ ∧
      (⟨root, [⟨0, 0⟩]⟩ : MemRegion).live s = true) := by
    change ¬ ((0 ≤ 8192 ∧ 8192 < 8192 + 1 ∧ 8192 + 1 ≤ 4096) ∧ _)
    omega
  have ramMissBuf : ¬ (ram.enthaelt ⟨buf.von, buf.von + 1⟩ ∧
      (⟨ram, [⟨1, 0⟩]⟩ : MemRegion).live s = true) := by
    change ¬ ((4096 ≤ 8192 ∧ 8192 < 8192 + 1 ∧ 8192 + 1 ≤ 8192) ∧ _)
    omega
  have ramHit : ram.enthaelt ⟨ram.von, ram.von + 1⟩ := by
    change 4096 ≤ 4096 ∧ 4096 < 4096 + 1 ∧ 4096 + 1 ≤ 8192
    omega
  have bufHit : buf.enthaelt ⟨buf.von, buf.von + 1⟩ := by
    change 8192 ≤ 8192 ∧ 8192 < 8192 + 1 ∧ 8192 + 1 ≤ 12288
    omega
  have ramHandle : guestMachineSetup.speicherGriff s c (guestByte 1 0) = some ⟨1, 0⟩ := by
    change guestByteHandle [root, ram, buf] s c (guestByte 1 0) = some ⟨1, 0⟩
    have live : (⟨ram, [⟨1, 0⟩]⟩ : MemRegion).live s = true := rfl
    simp only [guestByteHandle, guestByte, Nat.unpair_pair, slots, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, if_pos (And.intro ramNonempty ramBook),
      Nat.add_zero, List.findSome?_cons, if_neg rootMissRam, if_pos (And.intro ramHit live)] <;> rfl
  have bufHandle : guestMachineSetup.speicherGriff s c (guestByte 2 0) = some ⟨2, 0⟩ := by
    change guestByteHandle [root, ram, buf] s c (guestByte 2 0) = some ⟨2, 0⟩
    have live : (⟨buf, [⟨2, 0⟩]⟩ : MemRegion).live s = true := rfl
    simp only [guestByteHandle, guestByte, Nat.unpair_pair, slots, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, if_pos (And.intro bufNonempty bufBook),
      Nat.add_zero, List.findSome?_cons, if_neg rootMissBuf, if_neg ramMissBuf, if_pos (And.intro bufHit live)] <;> rfl
  have authorized {physical index extent} (found : (s.lokal c).arrivalRegions[index]? = some extent)
      (base : physical = extent.von) (held : guestMachineSetup.speicherGriff s c (guestByte index 0) =
        some ⟨index, 0⟩) (within : index < 3) (live : s.rechte.Gueltig ⟨index, 0⟩)
      (owned : (s.leihen index).Zugriff) (access : GuestByteAccess) :
      GuestMachineByteRight s c access physical (guestByte index 0) := by
    refine ⟨⟨extent, ?_, ?_, ⟨⟨index, 0⟩, held, ?_, live, owned⟩, rfl⟩,
      ⟨index, 0⟩, held, ?_⟩
    · simpa only [guestByte, Nat.unpair_pair] using found
    · simpa only [guestByte, Nat.unpair_pair, Nat.add_zero] using base
    · simp only [guestMemSetup, guestByte, Nat.unpair_pair]
    · exact ⟨rfl, rfl, within⟩
  have both (access : GuestByteAccess) :
      GuestMachineByteRight s c access 4096 (guestByte 1 0) ∧
      GuestMachineByteRight s c access 8192 (guestByte 2 0) :=
    ⟨authorized (extent := ram) rfl rfl ramHandle (by omega) ⟨rfl, rfl⟩ trivial access,
      authorized (extent := buf) rfl rfl bufHandle (by omega) ⟨rfl, rfl⟩ trivial access⟩
  have translated (right : Speicherdienst) (granted : right ∈ rights) :
      entry.translated z 0 right = .ok (4096, 0) := by
    have table : entry.table (0 / z.seitengranule) = some cell := by rw [Nat.zero_div]; rfl
    have guest : ¬ 0 ≥ 2 ^ entry.config.guestPhysicalBits := Nat.not_le_of_gt (Nat.two_pow_pos _)
    have physical : cell.frame * z.seitengranule + 0 % z.seitengranule = 4096 := by
      change 1 * z.seitengranule + 0 % z.seitengranule = 4096
      simp only [Nat.zero_mod, Nat.one_mul, Nat.add_zero, granule]
    have hostBound : ¬ 4096 ≥ 2 ^ z.physicalBits := by rw [bits]; omega
    simp only [VirtEntry.translated, if_neg guest, table, physical, if_neg hostBound,
      show cell.rights = rights from rfl, if_pos granted, show cell.generation = 0 from rfl]
  refine ⟨k, h, unit, start, hw, code, s, entry, hardware, (fun _ _ _ => Iff.rfl), admitted, conform,
    reached, rfl, rfl, rfl, rfl, ⟨Speicher.Zustand.leer_konsistent, Speicher.Zustand.leer_vollstaendig⟩,
    (fun _ => ⟨rfl, rfl⟩), rfl, rfl, rfl, bufferHeld, bufHandle, setup, both, ?_, ?_⟩
  · exact translated .read (.head _)
  · exact translated .write (.tail _ (.head _))

end Gabbro.Core.Ast.LowLevel
