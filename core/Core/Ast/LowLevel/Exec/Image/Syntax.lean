module

public import Core.Ast.LowLevel.Exec.Image.Format

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text

/-- Image declaration, placement and code publication (§4.9). Each form is decided; the run-time
    publication form carries an explicit refusal, so no form can halt the program. -/
inductive ImageForm where
  | imageDecl
  | place
  | makeExecutable
  deriving DecidableEq

/-- Leaves of the image sub-tree. The three forms are declarations or decisions about code; none of
    them names an instruction, a cell or a target row. -/
inductive ImageTree : ImageForm → Type where
  /-- `image name format f { entry e [at addr] … }`. -/
  | imageDecl (name : Identifier) (format : ImageFormat) (entries : List ImageEntry) :
      ImageTree .imageDecl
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

theorem imageFormat_print_token (format : ImageFormat) : format.print.value = format.token := by
  cases format <;> rfl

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
  | .imageDecl name format entries =>
    [lowWord 'i' "mage", name.print, lowWord 'f' "ormat", format.print, printOpenBrace] ++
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
  | .imageDecl name format entries => fun tokens =>
    tokens = [keyword "image", .word name.val, keyword "format", format.token, openBrace] ++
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
  | imageDecl name format entries =>
    simp only [ImageTree.production, ImageTree.printPieces, imageEntries_production_print,
      List.map_append, List.map_cons, List.map_nil, lowWord_value, identifier_print_value,
      imageFormat_print_token, printOpenBrace_value, printCloseBrace_value, printSemicolon_value,
      keyword, String.reduceToList]
  | place item kind address alignment =>
    simp only [ImageTree.production, ImageTree.printPieces, List.map_cons, List.map_nil,
      lowWord_value, identifier_print_value, placementKind_print_token, printInteger_value,
      printSemicolon_value, keyword, String.reduceToList]
  | makeExecutable code cores =>
    simp only [ImageTree.production, ImageTree.printPieces, List.map_cons, List.map_nil,
      lowWord_value, identifier_print_value, printSemicolon_value, keyword, String.reduceToList]

end Gabbro.Core.Ast.LowLevel
