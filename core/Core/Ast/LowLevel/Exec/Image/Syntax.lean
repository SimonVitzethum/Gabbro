module

public import Core.Ast.LowLevel.Exec.Image.Format

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Gabbro.Core.Katalog

/-- Image declaration, placement and code publication (§4.9). Each form is decided; the run-time
    publication form carries an explicit refusal, so no form can halt the program. -/
inductive ImageForm where
  | imageDecl
  | place
  | makeExecutable
  deriving DecidableEq

/-- Leaves of the image sub-tree. The three forms are declarations or decisions about code; none of
    them names an instruction, a cell or a target row. The declaration spells a known
    format row by name and carries the row; the checker decides over the row data. -/
inductive ImageTree : ImageForm → Type where
  /-- `image name format ROW { entry e [at addr] … }`, where `ROW` names a known format row. -/
  | imageDecl (name : Identifier) (format : Bildbeschreibung) (bekannt : format ∈ bekannteFormate)
      (entries : List ImageEntry) : ImageTree .imageDecl
  /-- `place item below|at address aligned alignment;`. -/
  | place (item : Identifier) (kind : PlacementKind) (address alignment : Nat) : ImageTree .place
  /-- `make executable code on cores K;`. -/
  | makeExecutable (code cores : Identifier) : ImageTree .makeExecutable

theorem lowWord_value {head : Char} {tail : String}
    (first : isNameStart head) (others : ∀ c ∈ tail.toList, isNamePart c) :
    (lowWord head tail first others).value = .word (head :: tail.toList) := rfl

theorem identifier_print_value (name : Identifier) : name.print.value = .word name.val := rfl

theorem printInteger_value (value : Nat) : (printInteger value).value = .natural value := rfl

theorem printSemicolon_value : printSemicolon.value = semicolon := by rfl

theorem printOpenBrace_value : printOpenBrace.value = openBrace := by rfl

theorem printCloseBrace_value : printCloseBrace.value = closeBrace := by rfl

/-- The spelled word of a known format row. The row data is open, but the declaration
    spells only known row names; an unknown name is refused by the membership proof. -/
def formatWort (format : Bildbeschreibung) (bekannt : format ∈ bekannteFormate) : PrintedToken :=
  if _h1 : format.name = "elf" then lowWord 'e' "lf"
  else if _h2 : format.name = "uefi" then lowWord 'u' "efi"
  else if _h3 : format.name = "flash" then lowWord 'f' "lash"
  else if _h4 : format.name = "boot_sector" then lowWord 'b' "oot_sector"
  else False.elim (formatName_unbekannt format bekannt _h1 _h2 _h3 _h4)

theorem imageFormat_print_bekannt (format : Bildbeschreibung) (bekannt : format ∈ bekannteFormate) :
    (formatWort format bekannt).value = keyword format.name := by
  by_cases h1 : format.name = "elf"
  · simp only [formatWort, h1, eq_self_iff_true, dite_true, lowWord_value, keyword,
      String.reduceEq, String.reduceToList]
  · by_cases h2 : format.name = "uefi"
    · simp only [formatWort, h1, h2, eq_self_iff_true, dite_true, dite_false, lowWord_value,
        keyword, String.reduceEq, String.reduceToList]
    · by_cases h3 : format.name = "flash"
      · simp only [formatWort, h1, h2, h3, eq_self_iff_true, dite_true, dite_false, lowWord_value,
          keyword, String.reduceEq, String.reduceToList]
      · by_cases h4 : format.name = "boot_sector"
        · simp only [formatWort, h1, h2, h3, h4, eq_self_iff_true, dite_true, dite_false,
            lowWord_value, keyword, String.reduceEq, String.reduceToList]
        · exact (formatName_unbekannt format bekannt h1 h2 h3 h4).elim

theorem placementKind_print_token (kind : PlacementKind) : kind.print.value = kind.token := by
  cases kind <;> rfl

def ImageEntry.printPieces : ImageEntry → List PrintedToken
  | ⟨name, _, address⟩ =>
    [lowWord 'e' "ntry", name.print] ++
      (address.map (fun addr => [lowWord 'a' "t", printInteger addr])).getD []

def ImageEntry.production : ImageEntry → List Token
  | ⟨name, _, address⟩ =>
    [keyword "entry", .word name.val] ++
      (address.map (fun addr => [keyword "at", .natural addr])).getD []

theorem imageEntry_production_print (entry : ImageEntry) :
    entry.production = entry.printPieces.map PrintedToken.value := by
  cases entry with
  | mk name size address =>
    cases address <;>
      simp only [ImageEntry.production, ImageEntry.printPieces, Option.map_none, Option.map_some,
        Option.getD_none, Option.getD_some, List.map_append, List.map_nil, List.map_cons,
        lowWord_value, identifier_print_value, printInteger_value, keyword, String.reduceToList]

def imageEntriesPrintPieces : List ImageEntry → List PrintedToken
  | [] => []
  | [entry] => entry.printPieces
  | entry :: rest => entry.printPieces ++ [printSemicolon] ++ imageEntriesPrintPieces rest

def imageEntriesProduction : List ImageEntry → List Token
  | [] => []
  | [entry] => entry.production
  | entry :: rest => entry.production ++ [semicolon] ++ imageEntriesProduction rest

theorem imageEntries_production_print : ∀ entries : List ImageEntry,
    imageEntriesProduction entries = (imageEntriesPrintPieces entries).map PrintedToken.value
  | [] => rfl
  | [entry] => imageEntry_production_print entry
  | entry :: next :: rest => by
    simp only [imageEntriesProduction, imageEntriesPrintPieces, List.map_append, List.map_cons,
      List.map_nil, imageEntry_production_print, imageEntries_production_print (next :: rest),
      printSemicolon_value]

def ImageTree.printPieces : ImageTree form → List PrintedToken
  | .imageDecl name format bekannt entries =>
    [lowWord 'i' "mage", name.print, lowWord 'f' "ormat", formatWort format bekannt,
      printOpenBrace] ++
      imageEntriesPrintPieces entries ++ [printCloseBrace, printSemicolon]
  | .place item kind address alignment =>
    [lowWord 'p' "lace", item.print, kind.print, printInteger address,
      lowWord 'a' "ligned", printInteger alignment, printSemicolon]
  | .makeExecutable code cores =>
    [lowWord 'm' "ake", lowWord 'e' "xecutable", code.print, lowWord 'o' "n",
      lowWord 'c' "ores", cores.print, printSemicolon]

/-- Exact productions over canonical tokens. Entry sizes are resolved from the compiler's record, so
    the spelling carries only the name and the optional address. -/
def ImageTree.production : ImageTree form → List Token → Prop
  | .imageDecl name format _ entries => fun tokens =>
    tokens = [keyword "image", .word name.val, keyword "format", keyword format.name, openBrace] ++
      imageEntriesProduction entries ++ [closeBrace, semicolon]
  | .place item kind address alignment => fun tokens =>
    tokens = [keyword "place", .word item.val, kind.token, .natural address,
      keyword "aligned", .natural alignment, semicolon]
  | .makeExecutable code cores => fun tokens =>
    tokens = [keyword "make", keyword "executable", .word code.val, keyword "on",
      keyword "cores", .word cores.val, semicolon]

def ImageParse (text : RawText) (tree : ImageTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : ImageTree form) => tree.production tokens)) text tree

def ImageTree.print (tree : ImageTree form) : RawText := PrintedToken.render tree.printPieces

theorem imageTree_production_print (tree : ImageTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | imageDecl name format bekannt entries =>
    simp only [ImageTree.production, ImageTree.printPieces, imageEntries_production_print,
      List.map_append, List.map_cons, List.map_nil, lowWord_value, identifier_print_value,
      imageFormat_print_bekannt, printOpenBrace_value, printCloseBrace_value, printSemicolon_value,
      keyword, String.reduceToList]
  | place item kind address alignment =>
    simp only [ImageTree.production, ImageTree.printPieces, List.map_cons, List.map_nil,
      lowWord_value, identifier_print_value, placementKind_print_token, printInteger_value,
      printSemicolon_value, keyword, String.reduceToList]
  | makeExecutable code cores =>
    simp only [ImageTree.production, ImageTree.printPieces, List.map_cons, List.map_nil,
      lowWord_value, identifier_print_value, printSemicolon_value, keyword, String.reduceToList]

end Gabbro.Core.Ast.LowLevel
