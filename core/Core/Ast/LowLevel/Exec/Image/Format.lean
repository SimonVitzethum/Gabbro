module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text

/-- Image formats named by an image declaration. The format selects the header the compiler writes
    and, where the format is bounded, the largest item that fits. -/
inductive ImageFormat where
  | uefi
  | bootSector
  | flash
  | elf
  deriving DecidableEq, Repr

/-- Where a placement decision puts an item. -/
inductive PlacementKind where
  | below
  | at
  deriving DecidableEq, Repr

/-- One entry of an image declaration. The source spells the name and an optional address; the size
    is resolved from the compiler's record of the item and is what the format limit decides. -/
structure ImageEntry where
  name : Identifier
  size : Nat
  address : Option Nat

def ImageFormat.name : ImageFormat → String
  | .uefi => "uefi"
  | .bootSector => "boot_sector"
  | .flash => "flash"
  | .elf => "elf"

def ImageFormat.token : ImageFormat → Token
  | .uefi => keyword "uefi"
  | .bootSector => keyword "boot_sector"
  | .flash => keyword "flash"
  | .elf => keyword "elf"

def ImageFormat.print : ImageFormat → PrintedToken
  | .uefi => lowWord 'u' "efi"
  | .bootSector => lowWord 'b' "oot_sector"
  | .flash => lowWord 'f' "lash"
  | .elf => lowWord 'e' "lf"

/-- The identity of the header the compiler emits for the format. A bounded format carries its
    limit: a boot sector holds at most 510 bytes before its signature. -/
def ImageFormat.sizeLimit : ImageFormat → Option Nat
  | .uefi => none
  | .bootSector => some 510
  | .flash => none
  | .elf => none

def ImageFormat.entryFits (format : ImageFormat) (entry : ImageEntry) : Bool :=
  match format.sizeLimit with
  | none => true
  | some limit => entry.size ≤ limit

def PlacementKind.token : PlacementKind → Token
  | .below => keyword "below"
  | .at => keyword "at"

def PlacementKind.print : PlacementKind → PrintedToken
  | .below => lowWord 'b' "elow"
  | .at => lowWord 'a' "t"

theorem ImageFormat.name_injective : Function.Injective ImageFormat.name := by
  intro a b same
  cases a <;> cases b <;> simp only [ImageFormat.name, String.reduceEq] at same ⊢

theorem PlacementKind.token_injective : Function.Injective PlacementKind.token := by
  intro a b same
  cases a <;> cases b <;> simp only [PlacementKind.token, keyword, String.reduceToList, List.cons.injEq,
      Char.reduceEq, reduceCtorEq] at same ⊢

end Gabbro.Core.Ast.LowLevel
