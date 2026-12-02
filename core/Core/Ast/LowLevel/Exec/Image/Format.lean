module

public import Core.Ast.LowLevel.Syntax
public import Core.Katalog.Ziel

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Gabbro.Core.Katalog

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

/-- The executable format rows an image declaration spells. New architectures add rows
    of `Bildbeschreibung` data; the declaration spells the row name. -/
def bekannteFormate : List Bildbeschreibung := [elfBild, uefiBild, bootSektorBild, flashBild]

end Gabbro.Core.Ast.LowLevel

namespace Gabbro.Core.Katalog

/-- The size bound of one format row: the boot-sector row holds at most 510 bytes
    per entry before its signature; every other row is unbounded. The bound
    belongs to the named row, never to an architecture. -/
def Bildbeschreibung.groessenSchranke (b : Bildbeschreibung) : Option Nat :=
  if b.name == "boot_sector" then some 510 else none

def Bildbeschreibung.eintragPasst (b : Bildbeschreibung)
    (eintrag : Gabbro.Core.Ast.LowLevel.ImageEntry) : Bool :=
  match b.groessenSchranke with
  | none => true
  | some schranke => eintrag.size ≤ schranke

end Gabbro.Core.Katalog

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Gabbro.Core.Katalog

/-- Every known format row carries a known name: the declaration spells only these. -/
theorem formatName_bekannt (b : Bildbeschreibung) (h : b ∈ bekannteFormate) :
    b.name = "elf" ∨ b.name = "uefi" ∨ b.name = "flash" ∨ b.name = "boot_sector" := by
  simp only [bekannteFormate, List.mem_cons] at h
  rcases h with rfl | rfl | rfl | rfl | hfalse
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · cases hfalse

theorem formatName_unbekannt (b : Bildbeschreibung) (h : b ∈ bekannteFormate)
    (h1 : ¬ b.name = "elf") (h2 : ¬ b.name = "uefi") (h3 : ¬ b.name = "flash")
    (h4 : ¬ b.name = "boot_sector") : False := by
  have known := formatName_bekannt b h
  rcases known with h | h | h | h
  · exact (h1 h).elim
  · exact (h2 h).elim
  · exact (h3 h).elim
  · exact (h4 h).elim

def PlacementKind.token : PlacementKind → Token
  | .below => keyword "below"
  | .at => keyword "at"

def PlacementKind.print : PlacementKind → PrintedToken
  | .below => lowWord 'b' "elow"
  | .at => lowWord 'a' "t"

/-- The per-row size bounds, now over neutral format data: the boot-sector row is
    bounded by 510 bytes per entry, every other known row is unbounded. This is the
    former format table, decided identically on every row. -/
def BildformatSchrankenAussage : Prop :=
  bootSektorBild.groessenSchranke = some 510 ∧
  elfBild.groessenSchranke = none ∧
  uefiBild.groessenSchranke = none ∧
  flashBild.groessenSchranke = none

theorem bildformatSchranken : BildformatSchrankenAussage := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Ast.LowLevel
