module

public import Core.Ast.LowLevel.Mem.Proofs.VirtNew
public import Core.Ast.LowLevel.Mem.Proofs.NewSpace

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine

private def guestName : Identifier :=
  ⟨['g'], ⟨'g', [], rfl, by
    unfold isNameStart isLetter
    left
    left
    constructor <;> decide, by
      intro a h
      cases h⟩⟩

theorem virtSelected : Plattform.x86_64.katalog.enthaelt .virtUnit := by
  change Zeile.virtUnit ∈ Plattform.x86_64.zeilen
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.Mem.head _

def VmNewExitSetupAussage : Prop :=
  ∀ available : Bool,
    ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) (start : AussenStart) (hw : HwLauf)
      (scope : MemScope) (tree : MemTree .vmNew) (text : RawText)
      (tables : Nat) (op : MemInstruction) (s : MemState) (frame : MemFrame),
      let c := entryContext
      let E := memProgram k [.newGuestSpace tables, op] (some (MemVirtHost.ofUnit h u))
      let initial := (I.startzustand E start).2
      let createSpur := (MemInstruction.newGuestSpace tables).schrittSpur initial c
      let next := frame.advance c s
      Hardware k h ∧ VirtUnitAussage k h u ∧ E.ZulStart h start ∧ hw.konform k h ∧
      Annahme.Akzeptiert E ∧ BezeichnetMem k scope text (memUnit k op) .vmNew ∧
      MemParse text tree ∧ elaborateMemIn k scope tree = some op ∧
      (I.start E start).2 = .ok initial ∧ E.laden start (h.lade E.bild) = some initial ∧
      I.Schritt memSetup E.system k hw 0 initial (.kontext c (), createSpur) s ∧
      ImplSchritt memSetup E.system k hw 0 initial (.kontext c (), createSpur) s ∧
      E.system.IErreichbar initial s ∧ E.system.ImplErreichbar initial s ∧
      E.system.kopf s c = some op ∧ op.evaluate k.plattform.ziel s c = some frame ∧
      I.Schritt memSetup E.system k hw 1 s (.kontext c (), op.schrittSpur s c) next ∧
      ImplSchritt memSetup E.system k hw 1 s (.kontext c (), op.schrittSpur s c) next ∧
      (next.lokal c).result = some (if available then .vm 0 else .virtUnsupported) ∧
      op = .vmNew 0 [.hypercall, .halt] ∧ k.plattform.ziel.physicalBits = 52

theorem vmNewExitSetup_erfuellbar : VmNewExitSetupAussage := by
  intro available
  let k := Plattform.x86_64.katalog
  let z := k.plattform.ziel
  let h := Katalog.Umgebung.referenz k 1 (fun _ _ => AussenSicht.leer)
  let supports := fun (core : Nat) (config : VirtConfig) =>
    core == 0 && decide (VirtIntercept.hypercall ∈ config.intercepts) && available
  let unit : VirtUnit := ⟨supports, fun entry request result =>
    k.enthaelt .virtUnit ∧ entry.core < h.kernzahl ∧ supports entry.core entry.config = true ∧
      entry.permits h.ziel request result⟩
  let root : Strecke := ⟨0, 4096⟩
  let start : AussenStart := ⟨0, (fun i => if i = 0 then some 0 else none), [root],
    (fun _ => none), AussenSicht.leer⟩
  let hw : HwLauf := ⟨fun _ => ⟨some 0, fun _ => false, [], fun _ => false, false, false, 0⟩, h.politik, (fun _ => false)⟩
  let scope : MemScope := { regionen := [], raeume := [guestName], marken := [] }
  let clauses : List VirtInterceptClause := [.hypercall, .halt]
  let tree := MemTree.vmNew guestName clauses
  let create := MemInstruction.newGuestSpace 0
  let op := MemInstruction.vmNew 0 clauses
  let host := some (MemVirtHost.ofUnit h unit)
  let E := memProgram k [create, op] host
  let c := entryContext
  let s0 := (I.startzustand E start).2
  let space : Adressraum := ⟨root, [], 0, [], true⟩
  let f0 : MemFrame := { s0.lokal c with result := some (.space 0), spaces := [space] }
  let s := f0.advance c s0
  let config := VirtConfig.ofClauses z.physicalBits clauses
  let frame := (s.lokal c).vmCreation z 0 config
  have kWf := Plattform.katalog_wohlgeformt .x86_64
  have hardware : Hardware k h :=
    Katalog.Umgebung.referenz_hardware _ _ _ kWf (Nat.zero_lt_succ 0)
  have aligned : root.seiten z := by
    change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat) ∧ 0 % 4096 = 0 ∧ 4096 % 4096 = 0
    omega
  have admitted : E.ZulStart h start := by
    apply MemUnit.referenceStartAdmitted hardware MemUnit.referenceImageValid (List.pairwise_singleton _ _)
    intro extent member
    cases List.mem_singleton.mp member
    refine ⟨aligned.1, aligned.2.1, ?_⟩
    intro endpoint device found mmio
    cases endpoint <;> cases found
    · cases mmio
    · exact Or.inl (by change 4096 ≤ 0x10000000; omega)
  have conformance : hw.konform k h := by
    refine ⟨rfl, fun i => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro core chosen
      change some 0 = some core at chosen
      cases chosen
      exact Nat.zero_lt_succ 0
    · intro core impossible
      cases impossible
    · intro signal impossible
      cases impossible
    · intro endpoint impossible
      cases impossible
    · rintro (impossible | impossible) <;> cases impossible
  have allocate : create.evaluate z s0 c = some f0 := by
    have held : heldMemRegion z s0 c 0 = some ⟨root, [⟨0, 0⟩]⟩ := rfl
    simp only [create, MemInstruction.evaluate, allocateAddressSpace, held, Option.bind_eq_bind,
      Option.bind_some, if_pos aligned]
    rfl
  have initialHead : E.system.kopf s0 c = some create := by
    change (if (create.evaluate z s0 c).isSome then some create else none) = some create
    rw [allocate]
    rfl
  have rule0 : create.step z c s0 () [create.schrittPlan s0 c] s := ⟨f0, allocate, rfl, rfl⟩
  have tableReady : stageTwoTableReady z s c 0 space := by
    refine ⟨rfl, ?_, ⟨aligned, List.nodup_nil, ?_⟩, ?_, rfl, rfl, ?_⟩
    · intro impossible
      cases impossible
    · intro entry absent
      cases absent
    · rfl
    · rfl
  have eval : op.evaluate z s c = some frame :=
    (vmNewMeaning _ _ _ _ _ _).mpr
      ⟨0, MemVirtHost.ofUnit h unit, space, rfl, rfl, rfl, rfl, tableReady, rfl, rfl⟩
  have head : E.system.kopf s c = some op := by
    change (if (op.evaluate z s c).isSome then some op else none) = some op
    rw [eval]
    rfl
  have rule : op.step z c s () [op.schrittPlan s c] (frame.advance c s) := ⟨frame, eval, rfl, rfl⟩
  have ready0 : KannSchreiten hw 0 c s0 := ⟨0, rfl, rfl, rfl⟩
  have ready : KannSchreiten hw 1 c s := ⟨0, rfl, rfl, rfl⟩
  have elaborated : elaborateMemIn k scope tree = some op := rfl
  have parsed : MemParse tree.print tree := (memDruckKern .vmNew tree).2
  have supported : (s.lokal c).virtSupported z config = available := by
    have intercept : VirtIntercept.hypercall ∈ config.intercepts := List.Mem.head _
    have hostAtStart : (s.lokal c).virtHost = some (0, MemVirtHost.ofUnit h unit) := rfl
    have catalogue : (s.lokal c).deviceCatalogue = some k := rfl
    simp only [MemFrame.virtSupported, hostAtStart, Option.any_some, catalogue, MemVirtHost.ofUnit,
      and_self, true_and, show k.plattform.ziel = z from rfl, show k.enthaelt .virtUnit from virtSelected,
      show 0 < h.kernzahl from Nat.zero_lt_succ _, decide_true, Bool.true_and,
      show ((0 : Nat) == 0) = true from rfl, unit, supports, intercept]
  refine ⟨k, h, unit, start, hw, scope, tree, tree.print, 0, op, s, frame, hardware, (fun _ _ _ => Iff.rfl),
    admitted, conformance, memProgramAkzeptiert k [create, op] kWf host, ⟨tree, parsed, op, elaborated, rfl⟩,
    parsed, elaborated, rfl, rfl,
    .kontext rfl ready0 ⟨create, initialHead, rule0⟩ (create.vollzug f0 0 c s0),
    .kontext rfl ready0 ⟨create, initialHead, rule0⟩ (create.vollzug f0 0 c s0),
    .schritt c () [create.schrittPlan s0 c] .start ⟨create, initialHead, rule0⟩,
    .schritt c () [create.schrittPlan s0 c] .start ⟨create, initialHead, rule0⟩, head, eval,
    .kontext rfl ready ⟨op, head, rule⟩ (op.vollzug frame 1 c s),
    .kontext rfl ready ⟨op, head, rule⟩ (op.vollzug frame 1 c s), ?_, rfl, rfl⟩
  simp only [MemFrame.advance, Function.update_self, frame, MemFrame.vmCreation, supported]
  cases available <;> rfl

theorem vmNew_erfuellbar : VmNewJointAussage := by
  intro available
  obtain ⟨k, h, unit, start, hw, scope, tree, text, tables, op, s, frame,
    hardware, row, admitted, conforms, accepted, denotes, parsed, elaborated, started, loaded,
    idealFirst, implFirst, idealReach, implReach, head, eval, idealNew, implNew, result, _, _⟩ :=
    vmNewExitSetup_erfuellbar available
  exact ⟨k, h, unit, start, hw, scope, tree, text, tables, op, s, frame,
    hardware, row, admitted, conforms, accepted, denotes, parsed, elaborated, started, loaded,
    idealFirst, implFirst, idealReach, implReach, head, eval, idealNew, implNew, result⟩

end Gabbro.Core.Ast.LowLevel
