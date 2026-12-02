module

public import Core.Ast.LowLevel.Exec.Image.Syntax
public import Core.Ast.LowLevel.Exec.ModuleLoad.State
public import Core.Ast.LowLevel.AddressSpace
public import Core.Katalog.Rows.CodePublication

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Gabbro.Core.Katalog Gabbro.Core.Ast.LowLevel.ModuleLoad

/-- A resolved placement decision. `below` and `at` differ in the loader's use of the address, not in
    the check: both require the address to be a positive multiple of the alignment. -/
structure Placement where
  item : Identifier
  kind : PlacementKind
  address : Nat
  alignment : Nat

inductive PlacementDecision where
  | placed (placement : Placement)
  | refusedUnknownItem (item : Identifier)
  | refusedAlignment (placement : Placement)

/-- The compiler's image record: the declaration with its resolved entry sizes and placements. No
    machine address is invented by the program; every one here comes from the declaration.
    The format is neutral row data, decided identically on every row. -/
structure ImageRecord where
  name : Identifier
  format : Bildbeschreibung
  bekannt : format ∈ bekannteFormate
  entries : List ImageEntry
  placements : List Placement

/-- The decision the checker gives an image declaration. A bounded format that cannot hold an entry
    names the entry and the limit as its counterexample; a refusal is never a warning. -/
inductive ImageDecision where
  | accepted (record : ImageRecord)
  | entryTooLarge (entry : ImageEntry) (limit : Nat)
  | misaligned (placement : Placement)
  | duplicateEntryNames
  | duplicateEntryAddresses
  | duplicatePlacementItems

/-- `LayoutOk` of a declaration: every entry fits the format, names and placed addresses are unique,
    and every placement is aligned. This is a Boolean decision over the declaration. -/
def ImageRecord.layoutOk (record : ImageRecord) : Bool :=
  record.entries.all record.format.eintragPasst &&
    (record.entries.map (fun entry => entry.name.val)).eraseDups.length ==
      record.entries.length &&
    (record.entries.filterMap ImageEntry.address).eraseDups.length ==
      (record.entries.filterMap ImageEntry.address).length &&
    (record.placements.map (fun placement => placement.item.val)).eraseDups.length ==
      record.placements.length &&
    record.placements.all (fun placement =>
      (!(placement.alignment == 0)) && placement.address % placement.alignment == 0)

def ImageRecord.decide (record : ImageRecord) : ImageDecision :=
  match record.entries.find? (fun entry => record.format.eintragPasst entry = false) with
  | some entry => .entryTooLarge entry (record.format.groessenSchranke.getD 0)
  | none =>
    if (record.entries.map (fun entry => entry.name.val)).eraseDups.length == record.entries.length then
      if (record.entries.filterMap ImageEntry.address).eraseDups.length ==
          (record.entries.filterMap ImageEntry.address).length then
        if (record.placements.map (fun placement => placement.item.val)).eraseDups.length ==
            record.placements.length then
          match record.placements.find? (fun placement =>
              placement.alignment == 0 || (!(placement.address % placement.alignment == 0))) with
          | some placement => .misaligned placement
          | none => .accepted record
        else .duplicatePlacementItems
      else .duplicateEntryAddresses
    else .duplicateEntryNames

def ImageRecord.placeDecision (record : ImageRecord) (placement : Placement) : PlacementDecision :=
  if !(record.entries.any (fun entry => entry.name.val == placement.item.val)) then
    .refusedUnknownItem placement.item
  else if placement.alignment == 0 || (!(placement.address % placement.alignment == 0)) then
    .refusedAlignment placement
  else
    .placed placement

/-- The region of an entry as the compiler's record gives it: its declared address or zero and its
    resolved size. -/
def ImageEntry.region (entry : ImageEntry) : CodeRegion :=
  ⟨entry.address.getD 0, entry.size⟩

/-- The only producers of code values: the image's own record and a loaded module. Raw bytes are not
    a code value and cannot be published. -/
inductive CodeProducer where
  | imageRecord (image entry : Identifier)
  | loadedModule (handle : Identifier)

inductive CodeValue where
  | produced (producer : CodeProducer) (region : CodeRegion)
  | raw (region : CodeRegion)

def CodeValue.fromImage (image entry : Identifier) (region : CodeRegion) : CodeValue :=
  .produced (.imageRecord image entry) region

def CodeValue.fromModule (handle : Identifier) (region : CodeRegion) : CodeValue :=
  .produced (.loadedModule handle) region

/-- A writable alias of a region comes from a CPU mapping or a DMA space. Both must be revoked
    before the region can become code. -/
inductive AliasOrigin where
  | cpuMapping
  | dmaSpace
  deriving DecidableEq

structure WritableAlias where
  origin : AliasOrigin
  space : AddressSpace
  region : CodeRegion
  deriving DecidableEq

/-- The publication the row performs: its ordered effect steps on the named set of cores. The steps
    are catalogue data; the model never spells an instruction. -/
structure Publication where
  row : CodePublicationRow
  cores : Identifier
  steps : List PublicationStep

/-- The decision for `make executable c on cores K`. Every failure is named and leaves the state as
    it was; none of them halts the program. -/
inductive ExecutableDecision where
  | published (authority : CodeAuthority) (publication : Publication)
  | refusedRawBytes (region : CodeRegion)
  | refusedWritableAlias (alias : WritableAlias)
  | refusedNoPublication (row : CodePublicationRow)

/-- Run-time state of published code and the aliases still open on its regions. -/
structure ExecutableState where
  aliases : List WritableAlias
  authorities : List CodeAuthority
  revoked : List WritableAlias
  deriving DecidableEq

def ExecutableState.writableAlias (s : ExecutableState) (region : CodeRegion) : Option WritableAlias :=
  s.aliases.find? (fun alias => alias.region == region)

/-- Revocation removes every writable alias of a region and records it before publication. -/
def ExecutableState.revokeAliases (s : ExecutableState) (region : CodeRegion) : ExecutableState :=
  let removed := s.aliases.filter (fun alias => alias.region == region)
  { s with
    aliases := s.aliases.filter (fun alias => alias.region != region)
    revoked := removed ++ s.revoked }

def ExecutableState.makeExecutable (s : ExecutableState) (value : CodeValue)
    (row : CodePublicationRow) (cores : Identifier) : ExecutableDecision :=
  match value with
  | .raw region => .refusedRawBytes region
  | .produced producer region =>
    match s.writableAlias region with
    | some alias => .refusedWritableAlias alias
    | none =>
      if row.publishes = true then
        .published ⟨region, true, row.executeOnly⟩ ⟨row, cores, row.steps⟩
      else .refusedNoPublication row

/-- Applying a decision to the state: only a successful publication adds authority. -/
def ExecutableState.commit (s : ExecutableState) (decision : ExecutableDecision) : ExecutableState :=
  match decision with
  | .published authority _ => { s with authorities := s.authorities ++ [authority] }
  | _ => s

end Gabbro.Core.Ast.LowLevel
