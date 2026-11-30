module

public import Core.Ast.LowLevel.Accel.Space.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelSpace

open Gabbro.Core.Text Katalog

/-- Observable outcome of one address-space interaction. Every refusal takes
    the else channel; no interaction ends the program. -/
inductive AccelSpaceResult where
  | installed (space : Nat)
  | mapped (mapping : Mapping)
  | unmapped (mapping : Mapping)
  | flushed (space token : Nat)
  | elseSpace (handler : Nat)
  deriving DecidableEq

def AccelSpaceResult.channel : AccelSpaceResult → Option Nat
  | .elseSpace handler => some handler
  | _ => none

def AccelSpaceResult.halts : AccelSpaceResult → Bool
  | _ => false

/-- The machine instructions of the four address-space forms. -/
inductive AccelSpaceInstruction where
  | newSpace (device space handler : Nat)
  | map (space region : Nat) (right : AccelMapRight) (handler : Nat)
  | unmap (space address handler : Nat)
  | flush (space token handler : Nat)
  deriving DecidableEq

/-- Creating a space installs a fresh generation-zero space on the held device. -/
def evaluateNewSpace (s : AccelSpaceState) (device space handler : Nat) :
    Option (AccelSpaceState × AccelSpaceResult) :=
  if newSpaceAdmissible s device space = false then
    some (s, .elseSpace handler)
  else
    some ({ s with
      pc := s.pc + 1
      spaces := space :: s.spaces
      generations := fun k => if k = space then 0 else s.generations k }, .installed space)

/-- Mapping installs an accelerator-only translation with the space's current
    generation. The right is checked against the held region and the row. -/
def evaluateMap (s : AccelSpaceState) (space region : Nat) (right : AccelMapRight)
    (handler : Nat) : Option (AccelSpaceState × AccelSpaceResult) :=
  if mapAdmissible s space region right = false then
    some (s, .elseSpace handler)
  else
    let mapping : Mapping := ⟨space, region, right, s.nextAddress, s.generations space⟩
    some ({ s with
      pc := s.pc + 1
      mappings := mapping :: s.mappings
      nextAddress := s.nextAddress + 1 }, .mapped mapping)

/-- Unmapping removes the translation from the active table, records it for
    revocation and issues the token naming the generation to be flushed. -/
def evaluateUnmap (s : AccelSpaceState) (space address handler : Nat) :
    Option (AccelSpaceState × AccelSpaceResult) :=
  match mappingAt s space address with
  | none => some (s, .elseSpace handler)
  | some mapping =>
      some ({ s with
        pc := s.pc + 1
        mappings := s.mappings.filter (fun m => m.address != address)
        stale := mapping :: s.stale
        tokens := (space, mapping.generation) :: s.tokens }, .unmapped mapping)

/-- Flushing discards the stale translations and advances the space's generation,
    so no earlier generation can be reinstalled. -/
def evaluateFlush (s : AccelSpaceState) (space token handler : Nat) :
    Option (AccelSpaceState × AccelSpaceResult) :=
  if flushAdmissible s space token = false then
    some (s, .elseSpace handler)
  else
    some ({ s with
      pc := s.pc + 1
      stale := []
      generations := fun k => if k = space then s.generations space + 1 else s.generations k },
      .flushed space token)

def AccelSpaceInstruction.evaluate (op : AccelSpaceInstruction) (s : AccelSpaceState) :
    Option (AccelSpaceState × AccelSpaceResult) :=
  match op with
  | .newSpace device space handler => evaluateNewSpace s device space handler
  | .map space region right handler => evaluateMap s space region right handler
  | .unmap space address handler => evaluateUnmap s space address handler
  | .flush space token handler => evaluateFlush s space token handler

/-- The arrival scope binds devices, spaces, regions, addresses, tokens and
    refusal handlers. -/
structure AccelSpaceScope where
  devices : List Identifier := []
  spaces : List Identifier := []
  regions : List Identifier := []
  addresses : List Identifier := []
  tokens : List Identifier := []
  handlers : List Identifier := []

def AccelSpaceScope.device (scope : AccelSpaceScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.devices.map Subtype.val)

def AccelSpaceScope.space (scope : AccelSpaceScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.spaces.map Subtype.val)

def AccelSpaceScope.region (scope : AccelSpaceScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.regions.map Subtype.val)

def AccelSpaceScope.address (scope : AccelSpaceScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.addresses.map Subtype.val)

def AccelSpaceScope.token (scope : AccelSpaceScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.tokens.map Subtype.val)

def AccelSpaceScope.handler (scope : AccelSpaceScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

def elaborateAccelSpace (scope : AccelSpaceScope) :
    AccelSpaceTree form → Option AccelSpaceInstruction
  | .newSpace device tables elseHandler => do
      let d ← scope.device device
      let s ← scope.space tables
      let h ← scope.handler elseHandler
      some (.newSpace d s h)
  | .map space region right elseHandler => do
      let s ← scope.space space
      let r ← scope.region region
      let h ← scope.handler elseHandler
      some (.map s r right h)
  | .unmap space address elseHandler => do
      let s ← scope.space space
      let a ← scope.address address
      let h ← scope.handler elseHandler
      some (.unmap s a h)
  | .flush space token elseHandler => do
      let s ← scope.space space
      let t ← scope.token token
      let h ← scope.handler elseHandler
      some (.flush s t h)

def AccelSpaceElaborationResult (tree : AccelSpaceTree form) (scope : AccelSpaceScope)
    (op : AccelSpaceInstruction) : Prop :=
  match tree with
  | .newSpace device tables elseHandler =>
      ∃ d s h, scope.device device = some d ∧ scope.space tables = some s ∧
        scope.handler elseHandler = some h ∧ op = .newSpace d s h
  | .map space region right elseHandler =>
      ∃ s r h, scope.space space = some s ∧ scope.region region = some r ∧
        scope.handler elseHandler = some h ∧ op = .map s r right h
  | .unmap space address elseHandler =>
      ∃ s a h, scope.space space = some s ∧ scope.address address = some a ∧
        scope.handler elseHandler = some h ∧ op = .unmap s a h
  | .flush space token elseHandler =>
      ∃ s t h, scope.space space = some s ∧ scope.token token = some t ∧
        scope.handler elseHandler = some h ∧ op = .flush s t h

end Gabbro.Core.Ast.LowLevel.AccelSpace
