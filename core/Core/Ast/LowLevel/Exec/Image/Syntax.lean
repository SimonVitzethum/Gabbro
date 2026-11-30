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
    cases address <;> simp [ImageEntry.production, ImageEntry.printPieces]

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
  | entry :: rest => by
    simp [imageEntriesProduction, imageEntriesPrintPieces, imageEntry_production_print,
      imageEntries_production_print rest]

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
    cases format <;> simp [ImageTree.production, ImageTree.printPieces, imageEntries_production_print]
  | place item kind address alignment =>
    cases kind <;> simp [ImageTree.production, ImageTree.printPieces]
  | makeExecutable code cores =>
    simp [ImageTree.production, ImageTree.printPieces]

end Gabbro.Core.Ast.LowLevel
