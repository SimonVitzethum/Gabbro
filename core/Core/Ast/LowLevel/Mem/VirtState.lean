module

public import Core.Ast.LowLevel.Mem.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- A guest RAM page must have live backing and lie outside every table reservation. -/
def MemFrame.stageTwoPageReady (frame : MemFrame) (z : ZielDaten) (s : MemState)
    (entry : Seiteneintrag) : Bool :=
  let extent : Strecke := ⟨entry.frame * z.seitengranule, (entry.frame + 1) * z.seitengranule⟩
  z.ramMappingKind entry.kind && frame.covered s extent &&
    frame.spaces.all (fun space => decide (extent.getrennt space.tabellen))

/-- A stage-two table used by the running guest may have neither kind of pending invalidation. -/
def stageTwoTableReady (z : ZielDaten) (s : MemState) (c : Kontext) (slot : Nat)
    (space : Adressraum) : Prop :=
  let frame := s.lokal c
  space.guestPhysical = true ∧ frame.active ≠ some slot ∧
    space.Wohlgeformt z ∧ frame.covered s space.tabellen = true ∧
    (space.entries.all fun (_, e) => frame.stageTwoPageReady z s e) = true ∧
    space.ausstehend = [] ∧ (frame.verengt.all fun token => token.raum != slot) = true

instance (z : ZielDaten) (s : MemState) (c : Kontext) (slot : Nat) (space : Adressraum) :
    Decidable (stageTwoTableReady z s c slot space) := by
  unfold stageTwoTableReady
  infer_instance

def MemFrame.virtCoreReady (s : MemState) (c : Kontext) : Bool :=
  (s.lokal c).virtHost.any fun (core, _) =>
    decide ((s.kerne core).laeuft = some c ∧ (s.kerne core).stufe = .hyper)

def MemFrame.virtSupported (frame : MemFrame) (z : ZielDaten) (config : VirtConfig) : Bool :=
  frame.virtHost.any fun (core, host) =>
    (frame.deviceCatalogue.any fun k => decide (k.plattform.ziel = z ∧ k.enthaelt .virtUnit)) &&
      decide (core < host.coreCount) && host.supports core config

def MemFrame.vmCreation (frame : MemFrame) (z : ZielDaten) (slot : Nat)
    (config : VirtConfig) : MemFrame :=
  if frame.virtSupported z config then
    { frame with
      vms := frame.vms ++ [{ space := slot, config := config }]
      result := some (.vm frame.vms.length) }
  else { frame with result := some .virtUnsupported }

def evaluateVmNew (z : ZielDaten) (s : MemState) (c : Kontext) (slot : Nat)
    (clauses : List VirtInterceptClause) : Option MemFrame := do
  let frame := s.lokal c
  if MemFrame.virtCoreReady s c then
    let space ← frame.spaces[slot]?
    if stageTwoTableReady z s c slot space ∧ clauses.all VirtInterceptClause.valid then
      some (frame.vmCreation z slot (VirtConfig.ofClauses z.physicalBits clauses))
    else none
  else none

def initialVcpu (z : ZielDaten) (id pc width : Nat) : VirtVcpu :=
  { id := id, pc := pc, width := width, registers := z.vcpuRegisterNames.map fun name => (name, 0) }

def evaluateVmVcpu (z : ZielDaten) (s : MemState) (c : Kontext) (vmId id pc width : Nat) :
    Option MemFrame := do
  let frame := s.lokal c
  if MemFrame.virtCoreReady s c then
    let vm ← frame.vms[vmId]?
    if z.vcpuWidth width ∧ pc < 2 ^ width ∧ (vm.vcpus.all fun vcpu => vcpu.id != id) then
      let updated := { vm with vcpus := vm.vcpus ++ [initialVcpu z id pc width] }
      some { frame with vms := frame.vms.set vmId updated, result := some (.vcpu vmId id) }
    else none
  else none

theorem evaluateVmVcpu_exact {z s c vmId id pc width next} :
    evaluateVmVcpu z s c vmId id pc width = some next ↔
      ∃ vm, MemFrame.virtCoreReady s c = true ∧ (s.lokal c).vms[vmId]? = some vm ∧
        z.vcpuWidth width = true ∧ pc < 2 ^ width ∧
        (vm.vcpus.all fun vcpu => vcpu.id != id) = true ∧
        next = { s.lokal c with
          vms := (s.lokal c).vms.set vmId
            { vm with vcpus := vm.vcpus ++ [initialVcpu z id pc width] }
          result := some (.vcpu vmId id) } := by
  constructor
  · intro evaluated
    unfold evaluateVmVcpu at evaluated
    split at evaluated
    · rename_i authorized
      cases found : (s.lokal c).vms[vmId]? with
      | none => simp only [found, Option.bind_eq_bind, Option.bind_none] at evaluated; cases evaluated
      | some vm =>
        simp only [found, Option.bind_eq_bind, Option.bind_some] at evaluated
        split at evaluated
        · rename_i ready
          exact ⟨vm, authorized, rfl, ready.1, ready.2.1, ready.2.2,
            (Option.some.inj evaluated).symm⟩
        · cases evaluated
    · cases evaluated
  · rintro ⟨vm, authorized, found, bits, entry, unique, rfl⟩
    simp only [evaluateVmVcpu, authorized, if_true, found, Option.bind_eq_bind,
      Option.bind_some, if_pos (And.intro bits (And.intro entry unique))]

theorem evaluateVmVcpu_frame {z s c vmId id pc width next}
    (eval : evaluateVmVcpu z s c vmId id pc width = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := evaluateVmVcpu_exact.mp eval
  exact ⟨rfl, rfl, rfl⟩

theorem evaluateVmNew_frame {z s c slot clauses next}
    (eval : evaluateVmNew z s c slot clauses = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.regions = (s.lokal c).regions ∧ next.verengt = (s.lokal c).verengt := by
  unfold evaluateVmNew at eval
  split at eval
  · cases found : (s.lokal c).spaces[slot]? with
    | none => simp only [found, Option.bind_eq_bind, Option.bind_none] at eval; cases eval
    | some space =>
      simp only [found, Option.bind_eq_bind, Option.bind_some] at eval
      split at eval
      · cases Option.some.inj eval
        unfold MemFrame.vmCreation
        split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · cases eval
  · cases eval


/-- Only the current core's frame can supply the stage-two table. Both kinds of pending
    invalidation must finish before the unit is given its next entry. -/
def stageTwoReady (z : ZielDaten) (s : MemState) (c : Kontext) (core slot : Nat)
    (space : Adressraum) : Prop :=
  (s.kerne core).laeuft = some c ∧ stageTwoTableReady z s c slot space

instance (z : ZielDaten) (s : MemState) (c : Kontext) (core slot : Nat) (space : Adressraum) :
    Decidable (stageTwoReady z s c core slot space) := by
  unfold stageTwoReady
  infer_instance

/-- Entry binds a live stage-two reservation and the continuation of the acting frame. It
    acquires neither virtualization mode nor a vCPU. Those checks belong to the entry form. -/
def bindVirtEntry (z : ZielDaten) (s : MemState) (c : Kontext) (core slot : Nat)
    (config : VirtConfig) : Option VirtEntry := do
  let space ← (s.lokal c).spaces[slot]?
  if stageTwoReady z s c core slot space then
    some ⟨core, config, space.tabellen, space.abbildung, (s.lokal c).pc + 1⟩
  else none

/-- Resolve the table at the point of the hardware action. The caller supplies a local slot,
    never a translation view or a previously constructed entry packet. -/
def BoundVirtStep (h : Katalog.Umgebung) (u : VirtUnit) (s : MemState) (c : Kontext)
    (core slot : Nat) (config : VirtConfig) (request : VirtRequest) (result : VirtOutcome) : Prop :=
  ∃ entry, bindVirtEntry h.ziel s c core slot config = some entry ∧ u.step entry request result

end Gabbro.Core.Ast.LowLevel
