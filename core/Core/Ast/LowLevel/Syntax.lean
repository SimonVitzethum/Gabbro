module

public import Core.Ast.ProgramHeader
public import Core.Text.Syntax
public import Core.Katalog.FirmwareNamen

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

inductive Form where
  | addressType
  | regionAddress
  | view
  | environment
  deriving DecidableEq

/-- Low-level leaves of the reference AST. The category index keeps the type,
    expression and declaration entry points distinct during their development. -/
inductive Tree : Form → Type where
  /-- `address<S>`, with bounds from the named space on the selected target. -/
  | addressType (space : AddressSpace) : Tree .addressType
  /-- `r.address()`, the inert physical start of the held region `r`. -/
  | regionAddress (region : Identifier) : Tree .regionAddress
  /-- `r.view as T`, which borrows a normal region under the checked layout of `T`. -/
  | view (region : Identifier) (type : WrittenType) : Tree .view
  /-- `environment name abi ABI = catalogue ROW;`, with no contract in the source tree. -/
  | environment (name : Identifier) (abi : DienstAbi) (row : FirmwareZeile) : Tree .environment

def printFirmwareRow : FirmwareZeile → PrintedToken
  | .biosServices => lowWord 'b' "ios_services"
  | .uefi210 => lowWord 'u' "efi_2_10"
  | .psci => lowWord 'p' "sci"
  | .sbi => lowWord 's' "bi"

/-- Every `x` tail is a valid name part, so the unknown ABI word spells. -/
theorem replicate_x_namePart (n : Nat) : ∀ c ∈ List.replicate n 'x', isNamePart c := by
  induction n with
  | zero => intro c mem; simp only [List.replicate_zero, List.not_mem_nil] at mem
  | succ n ih =>
    intro c mem
    simp only [List.replicate_succ, List.mem_cons] at mem
    cases mem with
    | inl eq =>
      subst eq
      apply Or.inl
      apply Or.inl
      apply Or.inl
      simp only [Char.le_def, UInt32.le_iff_toNat_le, UInt32.reduceToNat]
      decide
    | inr mem => exact ih c mem

/-- The unknown ABI word spells `abi_` followed by `x` characters. -/
def unbekanntAbiWort (n : Nat) : PrintedToken :=
  word 'a' ("bi_".toList ++ List.replicate (100 + n) 'x') (by
    apply Or.inl
    apply Or.inl
    simp only [Char.le_def, UInt32.le_iff_toNat_le, UInt32.reduceToNat]
    decide) (by
    intro c mem
    cases List.mem_append.mp mem with
    | inl h =>
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · apply Or.inl
        apply Or.inl
        apply Or.inl
        simp only [Char.le_def, UInt32.le_iff_toNat_le, UInt32.reduceToNat]
        decide
      · apply Or.inl
        apply Or.inl
        apply Or.inl
        simp only [Char.le_def, UInt32.le_iff_toNat_le, UInt32.reduceToNat]
        decide
      · exact Or.inl (Or.inr rfl)
    | inr h => exact replicate_x_namePart (100 + n) c h)

/-- The ABI description spells as its name: a known row name for the five pinned
    rows, `abi_…` for any other trap form. The name is the name of the ABI
    description of the selected row. -/
def printFirmwareAbi : DienstAbi → PrintedToken
  | ⟨0⟩ => lowWord 'b' "ios_int"
  | ⟨1⟩ => lowWord 'u' "efi_x64"
  | ⟨2⟩ => lowWord 'u' "efi_aapcs"
  | ⟨3⟩ => lowWord 'p' "sci_smc"
  | ⟨4⟩ => lowWord 's' "bi_ecall"
  | ⟨n + 5⟩ => unbekanntAbiWort n

theorem printFirmwareAbi_value (abi : DienstAbi) :
    (printFirmwareAbi abi).value = keyword abi.name := by
  obtain ⟨n⟩ := abi
  unfold printFirmwareAbi DienstAbi.name
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n + 5 =>
      have hId (id : Identifier) : id.print.value = .word id.val := rfl
      simp only [unbekanntAbiWort, word, hId, keyword, String.toList_ofList,
        String.reduceToList, List.cons_append]
      rfl

def environmentTokens (name : Identifier) (abi : DienstAbi) (row : FirmwareZeile)
    (secret : Bool := false) : List Token :=
  [keyword "environment", .word name.val, keyword "abi", keyword abi.name,
    assignment, keyword "catalogue", keyword row.name] ++
    (if secret then [.punctuation ['@'], keyword "secret", semicolon] else [semicolon])

def printEnvironment (name : Identifier) (abi : DienstAbi) (row : FirmwareZeile)
    (secret : Bool) : List PrintedToken :=
  [lowWord 'e' "nvironment", name.print, lowWord 'a' "bi", printFirmwareAbi abi,
    printAssignment, lowWord 'c' "atalogue", printFirmwareRow row] ++
    (if secret then [printTypeAttribute, printTypeLevel true, printSemicolon] else [printSemicolon])

theorem printEnvironment_tokens (name : Identifier) (abi : DienstAbi) (row : FirmwareZeile)
    (secret : Bool) :
    (printEnvironment name abi row secret).map PrintedToken.value =
      environmentTokens name abi row secret := by
  have he : (lowWord 'e' "nvironment").value = keyword "environment" := rfl
  have habi : (lowWord 'a' "bi").value = keyword "abi" := rfl
  have hcat : (lowWord 'c' "atalogue").value = keyword "catalogue" := rfl
  have hname (name : Identifier) : name.print.value = .word name.val := rfl
  have hassign : printAssignment.value = assignment := rfl
  have hsemi : printSemicolon.value = semicolon := rfl
  have hattr : printTypeAttribute.value = .punctuation ['@'] := rfl
  have hsec : (printTypeLevel true).value = keyword "secret" := rfl
  have hrow : ∀ (row : FirmwareZeile), (printFirmwareRow row).value = keyword row.name := by
    intro row
    cases row <;> rfl
  cases row <;> cases secret <;>
    simp only [printEnvironment, environmentTokens, List.map_append, List.map_cons,
      List.map_nil, printFirmwareAbi_value, he, habi, hcat, hname, hassign, hsemi,
      hattr, hsec, hrow, Bool.false_eq_true, if_false, if_true, eq_self_iff_true]

def Tree.printPieces : Tree form → List PrintedToken
  | .addressType space => space.printPieces
  | .regionAddress region => [region.print, printDot, lowWord 'a' "ddress", printOpen, printClose]
  | .view region type => [region.print, printDot, lowWord 'v' "iew", lowWord 'a' "s"] ++ type.printPieces
  | .environment name abi row => printEnvironment name abi row false

/-- Exact productions over canonical tokens. The type in a view uses the
    existing type grammar rather than a second interpretation of type syntax. -/
def Tree.production : Tree form → List Token → Prop
  | .addressType space => fun tokens =>
      tokens = space.tokens
  | .regionAddress region => fun tokens =>
      tokens = [.word region.val, dot, keyword "address", openParen, closeParen]
  | .view region type => fun tokens =>
      ∃ input, tokens = [.word region.val, dot, keyword "view", keyword "as"] ++ input ∧
        TypeReads [] input type []
  | .environment name abi row => fun tokens =>
      tokens = environmentTokens name abi row

theorem environment_printTokens (name : Identifier) (abi : DienstAbi) (row : FirmwareZeile) :
    ((Tree.environment name abi row).printPieces.map PrintedToken.value) =
      environmentTokens name abi row := by
  exact printEnvironment_tokens name abi row false

/-- Both initializers share the receiver and dispatch at the word after the dot. -/
inductive RegionReads (region : Identifier) : List Token → RegionInitializer → List Token → Prop where
  | address : RegionReads region
      (.word region.val :: dot :: keyword "address" :: openParen :: closeParen :: rest) .address rest
  | view (valid : written.valid []) : TypeReads [] input written rest →
      RegionReads region (.word region.val :: dot :: keyword "view" :: keyword "as" :: input)
        (.view written valid) rest

theorem RegionReads.receiver (read : RegionReads name input initializer rest) :
    ∃ tail, input = .word name.val :: dot :: tail := by
  cases read <;> exact ⟨_, rfl⟩

theorem RegionReads.consumes (read : RegionReads name input initializer rest) : rest <:+ input := by
  cases read with
  | address =>
    exact (((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans
      (List.suffix_cons _ _)).trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
  | view _ typeRead =>
    exact typeRead.consumes.trans (((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans
      ((List.suffix_cons _ _).trans (List.suffix_cons _ _)))

theorem RegionReads.deterministic (left : RegionReads name input a rest)
    (right : RegionReads name input b more) : a = b ∧ rest = more := by
  cases left with
  | address =>
    cases right
    exact ⟨rfl, rfl⟩
  | view _ typeRead =>
    cases right with
    | view _ other =>
      obtain ⟨rfl, rfl⟩ := typeRead.deterministic other
      exact ⟨rfl, rfl⟩

def printRegion (region : Identifier) : RegionInitializer → List PrintedToken
  | .address => (Tree.regionAddress region).printPieces
  | .view written _ => (Tree.view region written).printPieces

theorem printRegion_reads (region : Identifier) (initializer : RegionInitializer)
    (closed : ∀ more, rest ≠ keyword "in" :: more) :
    RegionReads region ((printRegion region initializer).map PrintedToken.value ++ rest) initializer rest := by
  cases initializer with
  | address => exact .address
  | view written valid =>
    simp only [printRegion, Tree.printPieces, List.map_append, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append]
    exact .view valid (written.printReads valid closed)

def Parse (text : RawText) (tree : Tree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : Tree form) => tree.production tokens)) text tree

def Tree.print (tree : Tree form) : RawText := PrintedToken.render tree.printPieces

end Gabbro.Core.Ast.LowLevel
