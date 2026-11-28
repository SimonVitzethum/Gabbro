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
    { frame with vms := frame.vms ++ [⟨slot, config⟩], result := some (.vm frame.vms.length) }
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

end Gabbro.Core.Ast.LowLevel
