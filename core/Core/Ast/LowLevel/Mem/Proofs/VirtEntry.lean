module

public import Core.Ast.LowLevel.Mem.Proofs.Tabelle.Deckung
public import Core.Ast.LowLevel.Mem.Proofs.NewSpace
public import Core.Ast.LowLevel.Mem.GuestMemory

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Entry installs exactly the table found in the acting frame and saves that frame's
    continuation. A stale slot, a host table or unfinished invalidation cannot bind. -/
def StageTwoBindingAussage : Prop :=
  ∀ z s c core slot config entry,
    bindVirtEntry z s c core slot config = some entry ↔
      ∃ space, (s.lokal c).spaces[slot]? = some space ∧ stageTwoReady z s c core slot space ∧
        entry = ⟨core, config, space.tabellen, space.abbildung, (s.lokal c).pc + 1⟩

theorem stageTwoBinding : StageTwoBindingAussage := by
  intro z s c core slot config entry
  constructor
  · intro bind
    unfold bindVirtEntry at bind
    cases found : (s.lokal c).spaces[slot]? with
    | none => rw [found] at bind; cases bind
    | some space =>
      rw [found, Option.bind_eq_bind, Option.bind_some] at bind
      split at bind
      · rename_i ready
        exact ⟨space, rfl, ready, (Option.some.inj bind).symm⟩
      · cases bind
  · rintro ⟨space, found, ready, rfl⟩
    simp only [bindVirtEntry, found, Option.bind_eq_bind, Option.bind_some, if_pos ready]

/-- Hardware translations are justified by a right of the live stage-two table, with the
    translated byte still reserved. Every modeled exit targets the acting frame's continuation. -/
def StageTwoIsolationAussage : Prop :=
  ∀ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) s c core slot config,
    VirtUnitAussage k h u →
    (∀ addr right phys gen,
      BoundVirtStep h u s c core slot config (.memory addr right) (.translated phys gen) →
      ∃ space cell, (s.lokal c).spaces[slot]? = some space ∧
        space.guestPhysical = true ∧ space.abbildung (addr / h.ziel.seitengranule) = some cell ∧
        right ∈ cell.rights ∧ phys = cell.frame * h.ziel.seitengranule + addr % h.ziel.seitengranule ∧
        gen = cell.generation ∧ (s.lokal c).unreserved h.ziel.seitengranule ⟨phys, phys + 1⟩ = false ∧
        (∀ other ∈ (s.lokal c).spaces, ¬ other.tabellen.drin phys)) ∧
    (∀ request resume reason,
      BoundVirtStep h u s c core slot config request (.exit resume reason) →
      resume = (s.lokal c).pc + 1) ∧
    (∀ access outcome, BoundVirtStep h u s c core slot config (.host access) outcome →
      outcome = .exit ((s.lokal c).pc + 1) (.mandatory access))

theorem stageTwoIsolation : StageTwoIsolationAussage := by
  intro k h u s c core slot config row
  refine ⟨?_, ?_, ?_⟩
  · rintro addr right phys gen ⟨entry, bind, step⟩
    obtain ⟨space, found, ready, rfl⟩ := (stageTwoBinding _ _ _ _ _ _ _).mp bind
    have exactStep := ((row _ _ _).mp step).2.2.2
    obtain ⟨cell, hit, rights, physical, generation, _, _⟩ :=
      VirtEntry.translated_source (VirtEntry.memory_translated exactStep.symm)
    have positive : 0 < h.ziel.seitengranule := Nat.two_pow_pos _
    have offset := Nat.mod_lt addr positive
    have reserved := Adressraum.eintrag_reserviert found hit physical offset
    refine ⟨space, cell, found, ready.2.1, hit, rights, physical, generation, reserved, ?_⟩
    intro other otherMem
    have cells := ready.2.2.2.2.2.1
    unfold Adressraum.abbildung at hit
    cases lookup : space.entries.find? (fun e => e.1 == addr / h.ziel.seitengranule) with
    | some pair =>
      have member := List.mem_of_find?_eq_some lookup
      have covered := List.all_eq_true.mp cells pair member
      simp only [lookup, Option.map_some] at hit
      change (s.lokal c).stageTwoPageReady h.ziel s pair.2 = true at covered
      rw [Option.some.inj hit] at covered
      simp only [MemFrame.stageTwoPageReady, Bool.and_eq_true] at covered
      have separated := decide_eq_true_eq.mp (List.all_eq_true.mp covered.2 other otherMem)
      change (cell.frame + 1) * h.ziel.seitengranule ≤ other.tabellen.von ∨
        other.tabellen.bis ≤ cell.frame * h.ziel.seitengranule at separated
      have pageLow : cell.frame * h.ziel.seitengranule ≤ phys := by
        rw [physical]
        exact Nat.le_add_right _ _
      have pageHigh : phys < (cell.frame + 1) * h.ziel.seitengranule := by
        rw [physical, Nat.add_mul, Nat.one_mul]
        omega
      intro inside
      obtain ⟨lo, hi⟩ := inside
      rcases separated with before | after
      · omega
      · omega
    | none => simp only [lookup, Option.map_none] at hit; cases hit
  · rintro request resume reason ⟨entry, bind, step⟩
    obtain ⟨_, _, _, rfl⟩ := (stageTwoBinding _ _ _ _ _ _ _).mp bind
    exact VirtEntry.permits_exit_resume (((row _ _ _).mp step).2.2.2)
  · rintro access outcome ⟨entry, bind, step⟩
    obtain ⟨_, _, _, rfl⟩ := (stageTwoBinding _ _ _ _ _ _ _).mp bind
    exact ((row _ _ _).mp step).2.2.2

/-- The premises hold jointly after a reachable allocation and mapping. The entry distinguishes
    granted and denied access, mandatory isolation and configured intercepts. -/
def StageTwoEntryErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) (code : List MemInstruction)
    (start : AussenStart) (s : MemState) (config : VirtConfig),
    Hardware k h ∧ VirtUnitAussage k h u ∧ (memProgram k code).ZulStart h start ∧
    (memProgram k code).system.IErreichbar (I.startzustand (memProgram k code) start).2 s ∧
    BoundVirtStep h u s entryContext 0 0 config (.memory 0 .read) (.translated 4096 0) ∧
    BoundVirtStep h u s entryContext 0 0 config (.memory 0 .write) (.exit 3 (.memoryFault 0 .write .rights)) ∧
    BoundVirtStep h u s entryContext 0 0 config (.host .translationControl)
      (.exit 3 (.mandatory .translationControl)) ∧
    BoundVirtStep h u s entryContext 0 0 config (.operation .hypercall) (.exit 3 (.requested .hypercall)) ∧
    BoundVirtStep h u s entryContext 0 0 config (.operation .halt) .proceed

/-- An admitted execution reaches a stage-two mapping and a real byte read through it.
    The read-only mapping reaches a rights fault on the corresponding store request. -/
def GuestMemoryErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) (code : List MemInstruction)
    (start : AussenStart) (s : MemState) (config : VirtConfig)
    (value : UInt8) (trace : SchrittSpur Nat UInt8) (next : MemState),
    Hardware k h ∧ VirtUnitAussage k h u ∧ (memProgram k code).ZulStart h start ∧
    Annahme.Akzeptiert (memProgram k code) ∧
    (memProgram k code).system.IErreichbar (I.startzustand (memProgram k code) start).2 s ∧
    (memProgram k code).system.ImplErreichbar (I.startzustand (memProgram k code) start).2 s ∧
    GuestMemoryStep h u start.regions 2 s entryContext 0 0 config 0 (.read value) trace next ∧
    BoundVirtStep h u s entryContext 0 0 config (.memory 0 .write) (.exit 3 (.memoryFault 0 .write .rights)) ∧
    BoundVirtStep h u s entryContext 0 0 config (.operation .halt) .proceed

private theorem stageTwoEntryAndGuestMemory_erfuellbar :
    StageTwoEntryErfuellbarAussage ∧ GuestMemoryErfuellbarAussage := by
  let k := Plattform.x86_64.katalog
  let z := k.plattform.ziel
  have granule : z.seitengranule = 4096 := rfl
  let h := Katalog.Umgebung.referenz k 1 (fun _ _ => AussenSicht.leer)
  let root : Strecke := ⟨0, 4096⟩
  let ram : Strecke := ⟨4096, 8192⟩
  let start : AussenStart := ⟨0, (fun i => if i = 0 then some 0 else none), [root, ram],
    (fun _ => none), AussenSicht.leer⟩
  let create := MemInstruction.newGuestSpace 0
  let map := MemInstruction.mapSpace 0 0 1 [.read]
  let code := [create, map]
  let E := memProgram k code
  let s0 := (I.startzustand E start).2
  let space0 : Adressraum := ⟨root, [], 0, [], true⟩
  let f1 : MemFrame := { s0.lokal entryContext with result := some (.space 0), spaces := [space0] }
  have rootAligned : root.seiten z := by
    change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat) ∧ 0 % 4096 = 0 ∧ 4096 % 4096 = 0
    omega
  have allocates : create.evaluate z s0 entryContext = some f1 := by
    have held : heldMemRegion z s0 entryContext 0 = some ⟨root, [⟨0, 0⟩]⟩ := rfl
    simp only [create, MemInstruction.evaluate, allocateAddressSpace, held,
      Option.bind_eq_bind, Option.bind_some, if_pos rootAligned]
    rfl
  let s1 := f1.advance entryContext s0
  let cell : Seiteneintrag := ⟨1, [.read], 0, .normal⟩
  let space2 : Adressraum := { space0 with entries := [(0, cell)] }
  let f2 : MemFrame := { s1.lokal entryContext with result := some .mapped, spaces := [space2] }
  have ramAligned : ram.seiten z := by
    change 4096 < 8192 ∧ 8192 ≤ 2 ^ (52 : Nat) ∧ 4096 % 4096 = 0 ∧ 8192 % 4096 = 0
    omega
  have virtualZero : z.virtuell 0 := Or.inl (Nat.two_pow_pos _)
  have valid : validVirtualRange z 0 1 := by
    simp only [validVirtualRange, granule, Nat.zero_mod, Nat.zero_lt_one, true_and, decide_true,
      List.range_one, List.all_cons, List.all_nil, Bool.true_and, zero_add, zero_mul,
      decide_eq_true virtualZero]
  have maps : map.evaluate z s1 entryContext = some f2 := by
    have found : (s1.lokal entryContext).spaces[0]? = some space0 := by
      simp only [s1, MemFrame.advance, Function.update_self]
      rfl
    have held : heldMemRegion z s1 entryContext 1 = some ⟨ram, [⟨1, 0⟩]⟩ := by
      simp only [heldMemRegion, s1, MemFrame.advance, Function.update_self]
      rfl
    have enabled : z.ramMappingKind .normal = true ∧ ([.read] : List Speicherdienst) ≠ [] ∧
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
  let s2 := f2.advance entryContext s1
  have head0 : E.system.kopf s0 entryContext = some create := by
    change (if (create.evaluate z s0 entryContext).isSome then some create else none) = some create
    rw [allocates]
    rfl
  have head1 : E.system.kopf s1 entryContext = some map := by
    have pc : (s1.lokal entryContext).pc = 1 := by
      simp only [s1, MemFrame.advance, Function.update_self]
      rfl
    have status : s1.status entryContext = .laeuft := rfl
    have dispatched : map.dispatch (s1.lokal entryContext) = some map := by
      simp only [MemInstruction.dispatch, map, pc, Nat.reduceEqDiff, if_false]
    simp only [E, memProgram, memHead, status, pc, code, List.getElem?_cons_zero,
      List.getElem?_cons_succ, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, dispatched]
    rw [show map.evaluate k.plattform.ziel s1 entryContext = some f2 from maps]
    rfl
  have reach : E.system.IErreichbar s0 s2 := by
    exact System.IErreichbar.schritt entryContext () [map.schrittPlan s1 entryContext]
      (System.IErreichbar.schritt entryContext () [create.schrittPlan s0 entryContext] .start
        ⟨create, head0, ⟨f1, allocates, rfl, rfl⟩⟩)
      ⟨map, head1, ⟨f2, maps, rfl, rfl⟩⟩
  let config : VirtConfig := { guestPhysicalBits := 16, intercepts := [.hypercall] }
  let supports := fun (core : Nat) (_ : VirtConfig) => core == 0
  let u : VirtUnit := ⟨supports, fun entry request result =>
    k.enthaelt .virtUnit ∧ entry.core < h.kernzahl ∧ supports entry.core entry.config = true ∧
      entry.permits h.ziel request result⟩
  have row : VirtUnitAussage k h u := fun _ _ _ => Iff.rfl
  have selected : k.enthaelt .virtUnit := by
    change Zeile.virtUnit ∈ Plattform.x86_64.zeilen
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    apply List.mem_append_right
    exact List.Mem.head _
  have found : (s2.lokal entryContext).spaces[0]? = some space2 := by
    simp only [s2, MemFrame.advance, Function.update_self]
    rfl
  have pc : (s2.lokal entryContext).pc = 2 := by
    simp only [s2, s1, MemFrame.advance, Function.update_self]
    rfl
  have wf : space2.Wohlgeformt z := by
    refine ⟨rootAligned, List.nodup_singleton _, ?_⟩
    intro e mem
    have eq : e = (0, cell) := List.mem_singleton.mp mem
    subst e
    refine ⟨?_, ?_, List.cons_ne_nil _ _, Nat.le_refl _, fun token absent => ?_⟩
    · change z.virtuell (0 * z.seitengranule)
      simpa only [Nat.zero_mul] using virtualZero
    · change (1 + 1) * z.seitengranule ≤ 2 ^ z.physicalBits
      rw [granule, show z.physicalBits = 52 by rfl]
      omega
    · cases absent
  have ready : stageTwoReady z s2 entryContext 0 0 space2 := by
    refine ⟨rfl, rfl, ?_, wf, ?_, ?_, rfl, ?_⟩
    · simp only [s2, s1, f2, MemFrame.advance, Function.update_self]
      intro impossible
      cases impossible
    · simp only [s2, s1, f2, MemFrame.advance, Function.update_self]
      rfl
    · simp only [space2, List.all_cons, List.all_nil, Bool.and_true]
      have frameExtent : (⟨1 * z.seitengranule, (1 + 1) * z.seitengranule⟩ : Strecke) = ram := by
        rw [granule, show 1 * 4096 = 4096 by omega, show (1 + 1) * 4096 = 8192 by omega]
      simp only [MemFrame.stageTwoPageReady, show cell.frame = 1 by rfl, frameExtent, s2, s1,
        f2, MemFrame.advance, Function.update_self]
      rfl
    · simp only [s2, s1, f2, MemFrame.advance, Function.update_self]
      rfl
  let entry : VirtEntry := ⟨0, config, root, space2.abbildung, 3⟩
  have bind : bindVirtEntry h.ziel s2 entryContext 0 0 config = some entry :=
    (stageTwoBinding _ _ _ _ _ _ _).mpr ⟨space2, found, ready, by rw [pc]⟩
  have hardware : Hardware k h :=
    Katalog.Umgebung.referenz_hardware _ _ _ (Plattform.katalog_wohlgeformt .x86_64) (Nat.zero_lt_succ 0)
  have admitted : E.ZulStart h start := by
    apply MemUnit.referenceStartAdmitted (k := k) (h := h) (regions := [root, ram]) hardware
      MemUnit.referenceImageValid
    · refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
      intro other mem
      obtain rfl := List.mem_singleton.mp mem
      exact Or.inl (Nat.le_refl 4096)
    · intro extent mem
      have bounds : extent.seiten z := by
        rcases List.mem_cons.mp mem with rfl | tail
        · exact rootAligned
        · obtain rfl := List.mem_singleton.mp tail
          exact ramAligned
      refine ⟨bounds.1, bounds.2.1, ?_⟩
      intro endpoint device selected mmio
      cases endpoint <;> cases selected
      · cases mmio
      · refine Or.inl ?_
        rcases List.mem_cons.mp mem with rfl | tail
        · change 4096 ≤ 0x10000000
          omega
        · obtain rfl := List.mem_singleton.mp tail
          change 8192 ≤ 0x10000000
          omega
  have hit : entry.table (0 / z.seitengranule) = some cell := by rw [Nat.zero_div]; rfl
  have physical : cell.frame * z.seitengranule + 0 % z.seitengranule = 4096 := by
    change 1 * z.seitengranule + 0 % z.seitengranule = 4096
    simp only [Nat.zero_mod, Nat.one_mul, Nat.add_zero, granule]
  have guestRange : ¬ 0 ≥ 2 ^ entry.config.guestPhysicalBits :=
    Nat.not_le_of_gt (Nat.two_pow_pos _)
  have hostRange : ¬ 4096 ≥ 2 ^ z.physicalBits := by
    change ¬ 4096 ≥ 2 ^ (52 : Nat)
    omega
  have readAllowed : Speicherdienst.read ∈ cell.rights := List.Mem.head _
  have writeDenied : Speicherdienst.write ∉ cell.rights := by
    change Speicherdienst.write ∉ [Speicherdienst.read]
    simp only [List.mem_singleton, reduceCtorEq, not_false_eq_true]
  have readTranslation : entry.translated z 0 .read = .ok (4096, 0) := by
    simp only [VirtEntry.translated, if_neg guestRange, hit, physical, if_neg hostRange, if_pos readAllowed] <;> rfl
  have writeTranslation : entry.translated z 0 .write = .error .rights := by
    simp only [VirtEntry.translated, if_neg guestRange, hit, physical, if_neg hostRange, if_neg writeDenied]
  have reads : BoundVirtStep h u s2 entryContext 0 0 config (.memory 0 .read) (.translated 4096 0) := by
    refine ⟨entry, bind, selected, Nat.zero_lt_succ 0, rfl, ?_⟩
    change _ = entry.perform z (.memory 0 .read)
    simp only [VirtEntry.perform, readTranslation]
  have writeFault : BoundVirtStep h u s2 entryContext 0 0 config
      (.memory 0 .write) (.exit 3 (.memoryFault 0 .write .rights)) := by
    refine ⟨entry, bind, selected, Nat.zero_lt_succ 0, rfl, ?_⟩
    change _ = entry.perform z (.memory 0 .write)
    simp only [VirtEntry.perform, writeTranslation] <;> rfl
  have haltProceed : BoundVirtStep h u s2 entryContext 0 0 config (.operation .halt) .proceed := by
    refine ⟨entry, bind, selected, Nat.zero_lt_succ 0, rfl, ?_⟩
    have pass : VirtIntercept.halt ∉ entry.config.intercepts := by
      change VirtIntercept.halt ∉ [VirtIntercept.hypercall]
      simp only [List.mem_singleton, reduceCtorEq, not_false_eq_true]
    simp only [VirtEntry.permits, VirtEntry.perform, if_neg pass]
  constructor
  · refine ⟨k, h, u, code, start, s2, config, hardware, row, admitted, reach, reads, writeFault,
      ⟨entry, bind, selected, Nat.zero_lt_succ 0, rfl, rfl⟩, ?_, haltProceed⟩
    refine ⟨entry, bind, selected, Nat.zero_lt_succ 0, rfl, ?_⟩
    have intercept : VirtIntercept.hypercall ∈ entry.config.intercepts := List.Mem.head _
    simp only [VirtEntry.permits, VirtEntry.perform, if_pos intercept] <;> rfl
  · have implReach : E.system.ImplErreichbar s0 s2 :=
      System.ImplErreichbar.schritt entryContext () [map.schrittPlan s1 entryContext]
        (System.ImplErreichbar.schritt entryContext () [create.schrittPlan s0 entryContext] .start
          ⟨create, head0, ⟨f1, allocates, rfl, rfl⟩⟩)
        ⟨map, head1, ⟨f2, maps, rfl, rfl⟩⟩
    have grantByte : GuestByteBinding start.regions s2 entryContext 4096 (guestByte 1 0) := by
      refine ⟨ram, ?_, ?_, ⟨⟨1, 0⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [guestByte, Nat.unpair_pair] <;> rfl
      · simp only [guestByte, Nat.unpair_pair] <;> rfl
      · change guestByteHandle [root, ram] s2 entryContext (guestByte 1 0) = some ⟨1, 0⟩
        have slots : (s2.lokal entryContext).regions =
            [some ⟨root, [⟨0, 0⟩]⟩, some ⟨ram, [⟨1, 0⟩]⟩] := by
          simp only [s2, s1, f2, f1, MemFrame.advance, Function.update_self]
          rfl
        have nonempty : 0 < ram.bis - ram.von := by change 0 < 8192 - 4096; omega
        have booked : (s2.buchung.umfang 1)[0]? = some (guestByte 1 0) := by
          change (Beobachtung.handoffCellsWith guestByte 1 [root, ram] 1)[0]? = some (guestByte 1 0)
          exact Beobachtung.handoffCellsWith_lookup guestByte (extent := ram) rfl
            (by simpa only [Nat.div_one] using nonempty)
        simp only [guestByte] at booked
        have rootMiss : ¬ root.enthaelt ⟨ram.von, ram.von + 1⟩ := by
          change ¬ (0 ≤ 4096 ∧ 4096 < 4096 + 1 ∧ 4096 + 1 ≤ 4096)
          omega
        have ramHit : ram.enthaelt ⟨ram.von, ram.von + 1⟩ := by
          change 4096 ≤ 4096 ∧ 4096 < 4096 + 1 ∧ 4096 + 1 ≤ 8192
          omega
        have live : (⟨ram, [⟨1, 0⟩]⟩ : MemRegion).live s2 = true := rfl
        have rootDenied : ¬ (root.enthaelt ⟨ram.von, ram.von + 1⟩ ∧
            (⟨root, [⟨0, 0⟩]⟩ : MemRegion).live s2 = true) :=
          fun h => rootMiss h.1
        simp only [guestByteHandle, guestByte, Nat.unpair_pair, slots, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, if_pos (And.intro nonempty booked),
          Nat.add_zero, List.findSome?_cons, if_neg rootDenied,
          if_pos (And.intro ramHit live)] <;> rfl
      · simp only [guestMemSetup, guestByte, Nat.unpair_pair]
      · exact ⟨rfl, rfl⟩
      · trivial
      · simp only [s2, s1, MemFrame.advance, Function.update_self]
        rfl
    obtain ⟨value, trace, next, read⟩ := guestMemoryStep_exists (t := 2) reads grantByte
      Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig
    exact ⟨k, h, u, code, start, s2, config, value, trace, next, hardware, row, admitted,
      memProgramAkzeptiert k code hardware.katalog, reach, implReach, read, writeFault, haltProceed⟩

theorem stageTwoEntry_erfuellbar : StageTwoEntryErfuellbarAussage :=
  stageTwoEntryAndGuestMemory_erfuellbar.1

theorem guestMemory_erfuellbar : GuestMemoryErfuellbarAussage :=
  stageTwoEntryAndGuestMemory_erfuellbar.2

end Gabbro.Core.Ast.LowLevel
