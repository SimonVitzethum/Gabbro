module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SeparateImages

open Gabbro.Core.Text

/-- Image formats of separate images (§4.9, fixed syntax): a hosted `elf` image, a compiled
    accelerator image, and a loadable module image. The format selects the header the compiler
    writes; only `accel` carries a family list and only `accel` and `modul` carry an interface. -/
inductive SepImageFormat where
  | elf
  | accel
  | modul
  deriving DecidableEq, Repr

def SepImageFormat.token : SepImageFormat → Token
  | .elf => keyword "elf"
  | .accel => keyword "accel"
  | .modul => keyword "module"

def SepImageFormat.print : SepImageFormat → PrintedToken
  | .elf => lowWord 'e' "lf"
  | .accel => lowWord 'a' "ccel"
  | .modul => lowWord 'm' "odule"

theorem sepImageFormat_print_token (format : SepImageFormat) :
    format.print.value = format.token := by
  cases format <;> rfl

/-- Member kinds of interfaces and images: an `entry` of a hosted image, a `kernel` of an
    accelerator interface or image, and a `fn` of a module interface or image. -/
inductive SepMemberKind where
  | entry
  | kernel
  | func
  deriving DecidableEq, Repr

def SepMemberKind.token : SepMemberKind → Token
  | .entry => keyword "entry"
  | .kernel => keyword "kernel"
  | .func => keyword "fn"

def SepMemberKind.print : SepMemberKind → PrintedToken
  | .entry => lowWord 'e' "ntry"
  | .kernel => lowWord 'k' "ernel"
  | .func => lowWord 'f' "n"

theorem sepMemberKind_print_token (kind : SepMemberKind) :
    kind.print.value = kind.token := by
  cases kind <;> rfl

theorem sepPrintedValue_openBrace : printOpenBrace.value = openBrace := by rfl

theorem sepPrintedValue_closeBrace : printCloseBrace.value = closeBrace := by rfl

theorem sepPrintedValue_semicolon : printSemicolon.value = semicolon := by rfl

theorem sepPrintedValue_dot : printDot.value = dot := by rfl

theorem sepPrintedValue_comma : printComma.value = comma := by rfl

theorem sepPrintedValue_assignment : printAssignment.value = assignment := by rfl

theorem sepLetName_value : letName.print.value = keyword "let" := by rfl

theorem sepIdentifier_value (name : Identifier) : name.print.value = .word name.val := by
  rfl

theorem sepLowWord_value {head : Char} {tail : String}
    (first : isNameStart head) (others : ∀ c ∈ tail.toList, isNamePart c) :
    (lowWord head tail first others).value = .word (head :: tail.toList) := rfl

/-- One named member of an interface or image declaration. The source spells only the kind and
    the name; the signature is resolved from the declared kernel or function and is what the
    checker compares (§4.9 rule 2). -/
inductive SepMemberTree where
  | member (kind : SepMemberKind) (name : Identifier) : SepMemberTree

def SepMemberTree.printPieces : SepMemberTree → List PrintedToken
  | .member kind name => [kind.print, name.print]

def SepMemberTree.tokens : SepMemberTree → List Token
  | .member kind name => [kind.token, .word name.val]

theorem sepMemberTree_tokens_print (member : SepMemberTree) :
    (member.printPieces.map PrintedToken.value) = member.tokens := by
  cases member with
  | member kind name =>
    cases kind <;> rfl

def sepMembersPrintPieces : List SepMemberTree → List PrintedToken
  | [] => []
  | member :: rest => member.printPieces ++ [printSemicolon] ++ sepMembersPrintPieces rest

def sepMembersTokens : List SepMemberTree → List Token
  | [] => []
  | member :: rest => member.tokens ++ [semicolon] ++ sepMembersTokens rest

theorem sepMembers_tokens_print (members : List SepMemberTree) :
    ((sepMembersPrintPieces members).map PrintedToken.value) = sepMembersTokens members := by
  induction members with
  | nil => rfl
  | cons member rest ih =>
    simp only [sepMembersPrintPieces, sepMembersTokens, List.map_append, List.map_cons,
      List.map_nil, sepMemberTree_tokens_print, sepPrintedValue_semicolon, ih]

/-- The family list of an accelerator image: `for F1, F2`. An empty list spells nothing; the
    checker refuses a `for` list on a non-accelerator image. -/
def sepFamiliesPrintTail : List Identifier → List PrintedToken
  | [] => []
  | family :: rest => [printComma, family.print] ++ sepFamiliesPrintTail rest

def sepFamiliesPrintPieces : List Identifier → List PrintedToken
  | [] => []
  | family :: rest => [lowWord 'f' "or", family.print] ++ sepFamiliesPrintTail rest

def sepFamiliesTailTokens : List Identifier → List Token
  | [] => []
  | family :: rest => [comma, .word family.val] ++ sepFamiliesTailTokens rest

def sepFamiliesTokens : List Identifier → List Token
  | [] => []
  | family :: rest => [keyword "for", .word family.val] ++ sepFamiliesTailTokens rest

theorem sepFamiliesTail_tokens_print (families : List Identifier) :
    ((sepFamiliesPrintTail families).map PrintedToken.value) =
      sepFamiliesTailTokens families := by
  induction families with
  | nil => rfl
  | cons family rest ih =>
    simp only [sepFamiliesPrintTail, sepFamiliesTailTokens, List.map_append,
      List.map_cons, List.map_nil, sepPrintedValue_comma, sepIdentifier_value, ih]

theorem sepFamilies_tokens_print (families : List Identifier) :
    ((sepFamiliesPrintPieces families).map PrintedToken.value) =
      sepFamiliesTokens families := by
  cases families with
  | nil => rfl
  | cons family rest =>
    simp only [sepFamiliesPrintPieces, sepFamiliesTokens, List.map_append,
      List.map_cons, List.map_nil, sepFamiliesTail_tokens_print, sepLowWord_value,
      keyword, String.reduceToList, sepIdentifier_value]

/-- The optional `implements I` of an image declaration. -/
def sepIfacePrintPieces : Option Identifier → List PrintedToken
  | none => []
  | some iface => [lowWord 'i' "mplements", iface.print]

def sepIfaceTokens : Option Identifier → List Token
  | none => []
  | some iface => [keyword "implements", .word iface.val]

theorem sepIface_tokens_print (iface : Option Identifier) :
    ((sepIfacePrintPieces iface).map PrintedToken.value) = sepIfaceTokens iface := by
  cases iface <;> rfl

/-- Separate images including accelerator images (§4.9, fixed syntax): interfaces, images with
    families and interfaces, family-selected loads into a device space, kernel extraction, and
    live update and unload. Every form carries its explicit refusal name. -/
inductive SeparateForm where
  | interfaceDecl
  | imageDecl
  | loadFor
  | extract
  | retireUpdate
  | retireUnload
  deriving DecidableEq

/-- Leaves of the separate-image sub-tree. Families, interfaces and spaces are named source
    identifiers resolved against the catalogue and the arrival scope; no address, row or cell is
    spelled. -/
inductive SeparateTree : SeparateForm → Type where
  /-- `interface I { kernel shade; fn submit; }`. -/
  | interfaceDecl (name : Identifier) (members : List SepMemberTree) :
      SeparateTree .interfaceDecl
  /-- `image app format elf { entry main }`,
      `image kernels format accel for F1, F2 implements I { kernel shade; }`,
      `image storage format module implements J { fn submit; }`. -/
  | imageDecl (name : Identifier) (format : SepImageFormat) (families : List Identifier)
      (iface : Option Identifier) (members : List SepMemberTree) : SeparateTree .imageDecl
  /-- `let k = load module bytes as I for F into gs else malformed;`. -/
  | loadFor (destination bytes iface family space malformed : Identifier) :
      SeparateTree .loadFor
  /-- `let code = k.shade;`. -/
  | extract (destination handle member : Identifier) : SeparateTree .extract
  /-- `update module k to bytes2 else kept;`. -/
  | retireUpdate (handle bytes kept : Identifier) : SeparateTree .retireUpdate
  /-- `unload k else busy;`. -/
  | retireUnload (handle busy : Identifier) : SeparateTree .retireUnload

def SeparateTree.printPieces : SeparateTree form → List PrintedToken
  | .interfaceDecl name members =>
    [lowWord 'i' "nterface", name.print, printOpenBrace] ++
      sepMembersPrintPieces members ++ [printCloseBrace, printSemicolon]
  | .imageDecl name format families iface members =>
    [lowWord 'i' "mage", name.print, lowWord 'f' "ormat", format.print] ++
      sepFamiliesPrintPieces families ++ sepIfacePrintPieces iface ++ [printOpenBrace] ++
      sepMembersPrintPieces members ++ [printCloseBrace, printSemicolon]
  | .loadFor destination bytes iface family space malformed =>
    [letName.print, destination.print, printAssignment, lowWord 'l' "oad",
      lowWord 'm' "odule", bytes.print, lowWord 'a' "s", iface.print, lowWord 'f' "or",
      family.print, lowWord 'i' "nto", space.print, lowWord 'e' "lse", malformed.print,
      printSemicolon]
  | .extract destination handle member =>
    [letName.print, destination.print, printAssignment, handle.print, printDot,
      member.print, printSemicolon]
  | .retireUpdate handle bytes kept =>
    [lowWord 'u' "pdate", lowWord 'm' "odule", handle.print, lowWord 't' "o",
      bytes.print, lowWord 'e' "lse", kept.print, printSemicolon]
  | .retireUnload handle busy =>
    [lowWord 'u' "nload", handle.print, lowWord 'e' "lse", busy.print,
      printSemicolon]

/-- Exact productions over canonical tokens. -/
def SeparateTree.production : SeparateTree form → List Token → Prop
  | .interfaceDecl name members => fun tokens =>
    tokens = [keyword "interface", .word name.val, openBrace] ++ sepMembersTokens members ++
      [closeBrace, semicolon]
  | .imageDecl name format families iface members => fun tokens =>
    tokens = [keyword "image", .word name.val, keyword "format", format.token] ++
      sepFamiliesTokens families ++ sepIfaceTokens iface ++ [openBrace] ++
      sepMembersTokens members ++ [closeBrace, semicolon]
  | .loadFor destination bytes iface family space malformed => fun tokens =>
    tokens = [keyword "let", .word destination.val, assignment, keyword "load",
      keyword "module", .word bytes.val, keyword "as", .word iface.val, keyword "for",
      .word family.val, keyword "into", .word space.val, keyword "else",
      .word malformed.val, semicolon]
  | .extract destination handle member => fun tokens =>
    tokens = [keyword "let", .word destination.val, assignment, .word handle.val, dot,
      .word member.val, semicolon]
  | .retireUpdate handle bytes kept => fun tokens =>
    tokens = [keyword "update", keyword "module", .word handle.val, keyword "to",
      .word bytes.val, keyword "else", .word kept.val, semicolon]
  | .retireUnload handle busy => fun tokens =>
    tokens = [keyword "unload", .word handle.val, keyword "else", .word busy.val,
      semicolon]

def SeparateParse (text : RawText) (tree : SeparateTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : SeparateTree form) => tree.production tokens))
    text tree

def SeparateTree.print (tree : SeparateTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem separateTree_production_print (tree : SeparateTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | interfaceDecl name members =>
    simp only [SeparateTree.production, SeparateTree.printPieces, List.map_append,
      List.map_cons, List.map_nil, sepMembers_tokens_print, sepLowWord_value, keyword,
      String.reduceToList, sepIdentifier_value, sepPrintedValue_openBrace,
      sepPrintedValue_closeBrace, sepPrintedValue_semicolon]
  | imageDecl name format families iface members =>
    simp only [SeparateTree.production, SeparateTree.printPieces, List.map_append,
      List.map_cons, List.map_nil, sepImageFormat_print_token, sepFamilies_tokens_print,
      sepIface_tokens_print, sepMembers_tokens_print, sepLowWord_value, keyword,
      String.reduceToList, sepIdentifier_value, sepPrintedValue_openBrace,
      sepPrintedValue_closeBrace, sepPrintedValue_semicolon]
  | loadFor destination bytes iface family space malformed => rfl
  | extract destination handle member => rfl
  | retireUpdate handle bytes kept => rfl
  | retireUnload handle busy => rfl

end Gabbro.Core.Ast.LowLevel.SeparateImages
