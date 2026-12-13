module
public meta import Lean
public meta import Lean.Elab.ParseImportsFast

open Lean System

namespace Gabbro.Core.Waechter

public meta structure Source where
  moduleName : Name
  path : FilePath
  input : String
  header : ModuleHeader

public meta def isCoreModule (name : Name) : Bool :=
  name.getRoot == `Core

private meta def libraryRoots : List Name :=
  [`Mathlib, `Init, `Lean]

/-- Tier 1 imports only itself, Mathlib and Init (PERFECT-MODEL §7.1): `Lean` may serve the guard
    modules of the package boundary, never the trusted text. -/
private meta def trustedLibraryRoots : List Name :=
  [`Mathlib, `Init]

private meta def allowedImport (mod : Name) : Bool :=
  isCoreModule mod || libraryRoots.contains mod.getRoot

private meta def readSource (moduleName : Name) (path : FilePath) : IO Source := do
  let input ← IO.FS.readFile path
  return ⟨moduleName, path, input, ← parseImports' input path.toString⟩

/-- Reads the package checkout alongside the root being elaborated. The inventory includes unimported files.
    It rejects symlinks below the source directory so the inventory cannot escape the checkout. -/
public meta def readCoreSources (root : FilePath) : IO (Array Source × Array String) := do
  let mut sources := #[← readSource `Core root]
  let mut errors := #[]
  let mut pending := [(`Core, root.withExtension "")]
  while let (mod, dir) :: rest := pending do
    pending := rest
    if (← dir.symlinkMetadata).type != .dir then
      throw <| IO.userError s!"expected a real source directory at {dir}"
    let entries ← dir.readDir
    if entries.size > 20 then
      errors := errors.push s!"{dir} has {entries.size} entries (limit 20)"
    for entry in entries.qsort (fun a b => a.fileName < b.fileName) do
      match (← entry.path.symlinkMetadata).type with
      | .dir => pending := (Name.str mod entry.fileName, entry.path) :: pending
      | .symlink => errors := errors.push s!"symbolic link in the source tree: {entry.path}"
      | .file =>
        if entry.path.extension == some "lean" then
          let name := Name.str mod (entry.fileName.dropEnd 5).toString
          sources := sources.push (← readSource name entry.path)
      | .other => pure ()
  return (sources, errors)

/-- Tier 1 of the trusted base (PERFECT-MODEL §7): the reference machine `Ref`, its properties, the textbook
    formulations, the simulation statements that say what it means to implement `Ref`, and the declaration reader `Decl.Text`.
    Every guarantee is trusted only through these files; they must stay below `trustedBaseLimit` weighted
    lines in total and import nothing but each other and the libraries (the base is standalone). Tier-1-ness is
    this list, not a directory: a module is tier 1 iff it is listed here. A module that belongs to tier 1
    is listed here, so that growing the trusted text is a visible change of this file. Proof-only files
    stay outside the list (they live in `Core/Trusted/Proofs/`). -/
public meta def trustedBaseModules : List Name := [
   `Core.Trusted.Event, `Core.Trusted.Axiomatic.Vocabulary, `Core.Trusted.Axiomatic.Execution,
   `Core.Trusted.Axiomatic.Memory, `Core.Trusted.Axiomatic.Control, `Core.Trusted.Axiomatic.Flow,
   `Core.Trusted.Axiomatic.Consistent, `Core.Trusted.Axiomatic.OfEvents, `Core.Trusted.Axiomatic,
   `Core.Trusted.Ref.MachineBase, `Core.Trusted.Machine, `Core.Trusted.Decl.StepEffect, `Core.Trusted.Decl,
   `Core.Trusted.Properties, `Core.Trusted.Properties2, `Core.Trusted.Textbook, `Core.Trusted.Ref.Reach,
   `Core.Trusted.RunGuarantees, `Core.Trusted.Decl.Text, `Core.Trusted.Decl.TextWords, `Core.Trusted.Decl.Elaborate,
   `Core.Trusted.Decl.Form, `Core.Trusted.Decl.Ast, `Core.Trusted.Decl.Print, `Core.Trusted.Decl.PrintText,
   `Core.Trusted.Decl.DeviceNames, `Core.Trusted.Decl.PrintDecl, `Core.Trusted.Decl.Tokens,
   `Core.Trusted.Decl.Inventory, `Core.Trusted.Decl.Lexeme, `Core.Trusted.Decl.Lexed, `Core.Trusted.Decl.WellFormed,
   `Core.Trusted.Reading, `Core.Trusted.Token, `Core.Trusted.Ideal, `Core.Trusted.Instr,
   `Core.Trusted.Platform.Hardware, `Core.Trusted.Platform.Start, `Core.Trusted.Platform.BaseImpl.Base,
   `Core.Trusted.Platform.BaseImpl.ImplA, `Core.Trusted.Platform.DevicesIo, `Core.Trusted.Platform.DevicesSoc,
   `Core.Trusted.Platform.DevicesAccel, `Core.Trusted.Platform.DevicesStd, `Core.Trusted.Platform.Devices,
   `Core.Trusted.Platform.S.Core, `Core.Trusted.Platform.S.Steps, `Core.Trusted.Platform.S.Machine,
   `Core.Trusted.Platform.S.Ops, `Core.Trusted.Platform.S.Trace, `Core.Trusted.Platform.S.Taint,
   `Core.Trusted.Platform.S.TraceOut, `Core.Trusted.Platform.S.Legs, `Core.Trusted.Platform.S.Legs2,
   `Core.Trusted.Platform.S.Relational, `Core.Trusted.Platform.S.Live, `Core.Trusted.Platform.S.IdealS,
   `Core.Trusted.Platform.S.Prob, `Core.Trusted.Platform.S.System, `Core.Trusted.Platform.S.Contract,
   `Core.Trusted.Platform.S.Rules, `Core.Trusted.Code, `Core.Trusted.Runs.CodeTransient,
   `Core.Trusted.Axiomatic.ThreadBase, `Core.Trusted.Axiomatic.Thread, `Core.Trusted.Axiomatic.Bounds,
   `Core.Trusted.Axiomatic.Secrecy, `Core.Trusted.Axiomatic.Liveness, `Core.Trusted.Axiomatic.Behaviour,
   `Core.Trusted.Runs.Fair, `Core.Trusted.Runs.Draws, `Core.Trusted.Runs.Prob, `Core.Trusted.Runs.Compose,
   `Core.Trusted.Runs.Shared, `Core.Trusted.Runs.Forms, `Core.Trusted.Runs.ProbSecure, `Core.Trusted.Runs.OnS,
   `Core.Trusted.Runs.Flow, `Core.Trusted.Axiomatic.FlowB, `Core.Trusted.Axiomatic.Reach,
   `Core.Trusted.Axiomatic.ProbB, `Core.Trusted.Axiomatic.Timing, `Core.Trusted.Axiomatic.Sites,
   `Core.Trusted.Axiomatic.ComposeB, `Core.Trusted.Axiomatic.IdealB, `Core.Trusted.Goal.Legs,
   `Core.Trusted.Goal.Legs2, `Core.Trusted.Goal.LegsS, `Core.Trusted.Goal.StatementBase, `Core.Trusted.Goal.StatementNonVacuous,
   `Core.Trusted.Goal.Statement]

/-- All of tier 1 is self-contained: its definitions and statements depend only on tier 1 itself (theorems
    are leaves, a proof may live anywhere). The guard rejects a trusted definition hidden in a module
    outside the counted text. -/
public meta def trustedPureModules : List Name := trustedBaseModules

/-- The size limit of tier 1, in weighted lines: every physical line counts
    `max(1, ⌈codepoints/120⌉)`, so a long line cannot hide trusted text, and a tier-1 line over
    120 codepoints is itself an error (the width rule in `packageErrors`). The value is the size
    measured after every tier-1 line was broken to at most 120 codepoints (18 841 weighted
    lines), rounded up to the next multiple of 50 plus a reserve of 50. It only falls: the modules
    of `trustedOutsideGoal` leave tier 1 next, and machine S with the hardware and device rows is
    counted as tier 3 (PERFECT-MODEL §7). -/
public meta def trustedBaseLimit : Nat := 18900

/-- The module of the goal statement: every guarantee is read from its import closure. -/
public meta def goalModule : Name := `Core.Trusted.Goal.Statement

/-- Tier-1 modules that the goal statement does not import yet, each with the reason it is still counted as
    trusted text. Tier-1 text outside the goal's closure constrains no leg, so this list only shrinks: an
    entry leaves when a leg reads the module or the module leaves tier 1, and the guard refuses an entry the
    goal already imports. -/
public meta def trustedOutsideGoal : List (Name × String) :=
  [(`Core.Trusted.Axiomatic, "This module is an aggregate import of machine B for readers and defines nothing of its own."),
   (`Core.Trusted.Textbook, "This module formulates the guarantees of A in textbook form, and a goal leg over it is still open."),
   (`Core.Trusted.Token, "This module is the token vocabulary of the declaration reader and enters the goal with the full text step."),
   (`Core.Trusted.Decl.Tokens, "This module holds the token streams of the declaration reader and enters with the full text step."),
   (`Core.Trusted.Decl.Lexeme, "This module holds the lexemes of the declaration reader and enters with the full text step."),
   (`Core.Trusted.Decl.Lexed, "This module holds the lexed text of the declaration reader and enters with the full text step."),
   (`Core.Trusted.Decl.Inventory, "This module is the form inventory and enters the goal with the compositional elaboration."),
   (`Core.Trusted.Decl.DeviceNames, "This module holds the device names of the printer and enters with the round trip leg."),
   (`Core.Trusted.Decl.Print, "This module is the declaration printer and enters with the round trip leg."),
   (`Core.Trusted.Decl.PrintDecl, "This module is the declaration printer and enters with the round trip leg."),
   (`Core.Trusted.Decl.PrintText, "This module is the text printer and enters with the round trip leg."),
   (`Core.Trusted.Platform.BaseImpl.Base, "This module is the base calculus syntax and is replaced by the compositional elaboration."),
   (`Core.Trusted.Platform.BaseImpl.ImplA, "This module holds the base calculus rules on A and is replaced by the compositional elaboration.")]

/-- Normalises every line ending (`\r\n`, `\r`, `\n`) to `\n`, so a carriage-return-only file
    cannot hide its line count from the size rules. -/
private meta def normalizedLines (input : String) : String :=
  (input.replace "\r\n" "\n").replace "\r" "\n"

/-- The number of lines of a source text, counting every line-ending form. -/
private meta def lineCount (input : String) : Nat :=
  let text := normalizedLines input
  (text.splitOn "\n").length - (if text.endsWith "\n" then 1 else 0)

/-- The width limit of a tier-1 line, in codepoints. Public so the configuration pin
    (`waechterConfigPinRoot`) bundles it: raising it must move the pin. -/
public meta def tier1LineWidth : Nat := 120

/-- The weighted size of one source line: `max(1, ⌈codepoints/120⌉)`, so an overlong line
    counts as the lines it would take broken at the width limit, and an empty line counts 1. -/
private meta def weightedLine (line : String) : Nat :=
  max 1 ((line.toList.length + (tier1LineWidth - 1)) / tier1LineWidth)

/-- The lines of a source text under the size rules, counting every line-ending form and
    dropping the empty segment after a final newline, as `lineCount` does. -/
private meta def weightedLines (input : String) : List String :=
  let text := normalizedLines input
  let ls := text.splitOn "\n"
  if text.endsWith "\n" then ls.dropLast else ls

/-- Strips `/- … -/` block comments (nested) and, at depth 0, a `--` line comment from a
    character list; `depth` is the block-comment nesting. The token audit in `Source.lean`
    is the primary lexical rule (it uses Lean's own whitespace parser); this is the
    line-based second check of `declaresProof` and the whole-file root check below. -/
private meta def stripComments : Nat → List Char → List Char
  | _, [] => []
  | 0, '-' :: '-' :: rest => stripLineComment rest
  | 0, '/' :: '-' :: rest => stripComments 1 rest
  | depth + 1, '/' :: '-' :: rest => stripComments (depth + 2) rest
  | depth + 1, '-' :: '/' :: rest => stripComments depth rest
  | depth + 1, _ :: rest => stripComments (depth + 1) rest
  | 0, c :: rest => c :: stripComments 0 rest
where stripLineComment : List Char → List Char
  | [] => []
  | '\n' :: rest => '\n' :: stripComments 0 rest
  | _ :: rest => stripLineComment rest

/-- The text with leading and trailing whitespace (space, tab, carriage return, newline)
    removed. -/
private meta def trimWhitespace (s : String) : String :=
  let isWs : Char → Bool := fun c => c == ' ' || c == '\t' || c == '\r' || c == '\n'
  String.ofList ((s.toList.dropWhile isWs).reverse.dropWhile isWs).reverse

/-- Splits a line into words at spaces, tabs and block-comment separators (Lean treats all of them
    as token separators, so the lexical rules must too); comment text never becomes a word. -/
private meta def lineWords (line : String) : List String :=
  let cleaned := String.ofList (stripComments 0 line.toList)
  (((cleaned.replace "\t" " ").replace "/*" " ").replace "*/" " ").splitOn " " |>.filter (· ≠ "")

/-- Skips the remainder of an `@[…]` attribute whose opening token was already consumed. -/
private meta def skipAttribute : Nat → List String → List String
  | _, [] => []
  | depth, x :: xs =>
    let depth := depth + (if x.startsWith "[" then 1 else 0) - (if x.endsWith "]" then 1 else 0)
    if depth == 0 then xs else skipAttribute depth xs

/-- Fuel-bounded worker for `dropModifiers` (the attribute skip returns a sublist that is not a
    structural tail, so the recursion is on fuel). -/
private meta def dropModifiersFuel : Nat → List String → List String
  | 0, ws => ws
  | _, [] => []
  | fuel + 1, w :: rest =>
    if w == "private" || w == "protected" || w == "noncomputable" || w == "nonrec" ||
        w == "public" || w == "meta" || w == "scoped" || w == "local" || w == "unsafe" then
      dropModifiersFuel fuel rest
    else if w.startsWith "@[" && w.endsWith "]" && w.length > 2 then dropModifiersFuel fuel rest
    else if w.startsWith "@[" then dropModifiersFuel fuel (skipAttribute 1 rest)
    else w :: rest

/-- Drops leading modifiers and whole `@[…]` attributes (balanced brackets, so an attribute value
    such as `(priority := 100)` cannot stop the scan early). -/
private meta def dropModifiers (ws : List String) : List String :=
  dropModifiersFuel (ws.length + 1) ws

/-- The line declares a theorem, a lemma or an example at the top level: its first word after attributes
    and modifiers is `theorem`, `lemma` or `example`. Leading whitespace does not exempt a line:
    the elaborated tier-1 audit in `Dependencies.lean` is the backstop, this lexical rule is a
    second, source-level check. -/
private meta def declaresProof (line : String) : Bool :=
  match dropModifiers (lineWords line) with
  | w :: _ => w == "theorem" || w == "lemma" || w == "example"
  | [] => false

/-- The words that name a state or a step of a machine. -/
private meta def stateWords : List String :=
  ["Step", "Steps", "Schritt", "Schritte", "State", "Zustand", "Run", "Runs", "Lauf", "Laeufe", "Reaches",
   "ReachesBy", "Erreichbar"]

/-- The last component of the name a source line declares, if it declares one. -/
private meta def declaredName? (line : String) : Option String :=
  let ws := dropModifiers (lineWords line)
  match ws with
  | kw :: name :: _ =>
    if ["inductive", "structure", "class", "def", "abbrev"].contains kw then
      some ((name.splitOn ".").getLast?.getD name)
    else none
  | _ => none

/-- Only the base machines and libAB define states and steps: every change of state of the language
    happens on A, on B or in a libAB program running on them. -/
private meta def machineModuleAllowed (m : Name) : Bool :=
  (`Core.Trusted).isPrefixOf m || (`Core.Katalog.Rows.LibAB).isPrefixOf m

/-- Checks module headers, line counts, package import boundaries and reachability from Core, including
    private source imports. It runs whenever Lean elaborates Core.lean. Lake may reuse the root's artifact
    when an orphan is the only filesystem change, so that case requires a fresh root elaboration. -/
public meta def packageErrors (sources : Array Source) : Array String × NameSet := Id.run do
  let mut errors := #[]
  let mut graph : Std.HashMap Name (Array Import) := {}
  for source in sources do
    graph := graph.insert source.moduleName source.header.imports
    unless source.header.isModule do
      errors := errors.push s!"{source.path} does not use the module system"
    let lines := lineCount source.input
    if lines >= 500 then
      errors := errors.push s!"{source.path} has {lines} lines (must be below 500)"
    unless machineModuleAllowed source.moduleName do
      for line in (normalizedLines source.input).splitOn "\n" do
        if let some n := declaredName? line then
          if stateWords.any (n.endsWith ·) then
            errors := errors.push s!"{source.path} declares {n}: states and steps live only on A, B and libAB"
    if source.moduleName == `Core then
      -- The package root is outside the audit environment (it is the module being audited),
      -- so it may hold only the module line, imports and `#check_core`, comments aside:
      -- a declaration written here before `#check_core` would escape the elaborated audit.
      let cleanedRoot := String.ofList (stripComments 0 (normalizedLines source.input).toList)
      for line in cleanedRoot.splitOn "\n" do
        let t := trimWhitespace line
        unless t == "" || t == "module" || t.startsWith "import " || t.startsWith "public import" ||
            t.startsWith "meta import" || t.startsWith "public meta import" || t.startsWith "#check_core" do
          errors := errors.push s!"{source.path}: {t} in the package root: Core.lean holds only the module line, imports and #check_core, so that every declaration stands in an audited module"
    for imp in source.header.imports do
      unless allowedImport imp.module do
        errors := errors.push s!"{source.moduleName} imports {imp.module}, outside the package boundary"
      if trustedBaseModules.contains source.moduleName &&
          !(trustedBaseModules.contains imp.module || trustedLibraryRoots.contains imp.module.getRoot) then
        errors := errors.push s!"trusted module {source.moduleName} imports {imp.module}; the trusted base imports only itself and the libraries"
  let mut reached : NameSet := {}
  let mut pending : List Name := [`Core]
  while let name :: rest := pending do
    pending := rest
    unless reached.contains name do
      reached := reached.insert name
      if let some imports := graph[name]? then
        for imp in imports do
          if isCoreModule imp.module then
            pending := imp.module :: pending
      else
        errors := errors.push s!"imported module {name} has no source in this package"
  for source in sources do
    unless reached.contains source.moduleName do
      errors := errors.push s!"unreachable module {source.moduleName} in {source.path}"
  let mut trusted := 0
  for name in trustedBaseModules do
    match sources.find? (·.moduleName == name) with
    | some source =>
      let mut lineNo := 0
      for line in weightedLines source.input do
        lineNo := lineNo + 1
        trusted := trusted + weightedLine line
        if tier1LineWidth < line.toList.length then
          errors := errors.push s!"trusted module {name} line {lineNo} has {line.toList.length} codepoints (limit {tier1LineWidth}): tier-1 lines stay within the width limit, so no trusted text hides in an overlong line"
    | none => errors := errors.push s!"trusted base module {name} has no source in this package"
  if trusted > trustedBaseLimit then
    errors := errors.push s!"the trusted base (tier 1) has {trusted} weighted lines (limit {trustedBaseLimit})"
  let mut goalClosure : NameSet := {}
  let mut todo : List Name := [goalModule]
  while let name :: rest := todo do
    todo := rest
    unless goalClosure.contains name do
      goalClosure := goalClosure.insert name
      if let some imports := graph[name]? then
        for imp in imports do
          if isCoreModule imp.module then
            todo := imp.module :: todo
  for name in trustedBaseModules do
    let listed := trustedOutsideGoal.any (·.1 == name)
    if goalClosure.contains name && listed then
      errors := errors.push s!"trusted module {name} is listed as outside the goal but the goal imports it; drop it from trustedOutsideGoal"
    if !goalClosure.contains name && !listed then
      errors := errors.push s!"trusted module {name} is not imported by {goalModule}: tier-1 text that no leg reads constrains nothing; connect it to a leg or move it out of tier 1"
  let mut seenOutside : NameSet := {}
  for (name, reason) in trustedOutsideGoal do
    unless trustedBaseModules.contains name do
      errors := errors.push s!"trustedOutsideGoal names {name}, which is not a tier-1 module"
    -- Form only (length, word count, full stop): the truth of a reason is review
    -- convention, not a decidable property, and no guard claims otherwise.
    let reasonTrimmed := trimWhitespace reason
    let reasonWords := (reasonTrimmed.splitOn " ").filter (· ≠ "")
    if reasonTrimmed.length < 20 || !reasonTrimmed.endsWith "." || reasonWords.length < 3 then
      errors := errors.push s!"trustedOutsideGoal entry {name} has no complete-sentence reason (at least 20 characters, at least three words, ending in a full stop): each entry carries why it is still counted as trusted text"
    if seenOutside.contains name then
      errors := errors.push s!"duplicate trustedOutsideGoal entry {name}"
    seenOutside := seenOutside.insert name
  let mut seenBase : NameSet := {}
  for name in trustedBaseModules do
    if seenBase.contains name then
      errors := errors.push s!"duplicate trustedBaseModules entry {name}"
    seenBase := seenBase.insert name
  for source in sources do
    if trustedBaseModules.contains source.moduleName then
      if ((normalizedLines source.input).splitOn "\n").any declaresProof then
        errors := errors.push s!"trusted module {source.moduleName} proves a theorem: tier 1 holds definitions and statements only, its proofs live in Core/Trusted/Proofs/"
  return (errors, reached)

/-- At the exported level Lean can read just the interface of a known foreign module. Supplying
    the artifact list avoids its opportunistic loading of all three `.olean` parts.
    Keep the IR files so the compiled name index and compiled import checks use the same data. -/
private meta def foreignInterfaces (env : Environment) (sources : Array Source) : IO (NameMap ImportArtifacts) := do
  let privateImports := NameSet.ofList <| (sources.flatMap (·.header.imports)).toList.filterMap fun imp =>
    if imp.importAll then some imp.module else none
  let mut artifacts := {}
  for (mod, data) in env.header.modules.zip env.header.moduleData do
    if isCoreModule mod.module || mod.importAll || privateImports.contains mod.module ||
        !mod.hasData || !data.isModule then continue
    let olean ← findOLean mod.module
    let irSig := olean.withExtension "ir.sig"
    let ir := if ← irSig.pathExists then #[irSig, olean.withExtension "ir"] else #[]
    artifacts := artifacts.insert mod.module (.ofArrays #[#[olean], ir])
  return artifacts

/-- An audit view of Core's compiled modules. Importing each one with its private data exposes hidden bodies
    and auxiliaries. External libraries stay at their ordinary interfaces. -/
public meta def auditEnvironment (imported : Environment) (sources : Array Source) : IO Environment := do
  let imports := sources.filterMap fun source =>
    if source.moduleName == `Core then none
    else some ({ module := source.moduleName, importAll := true } : Import)
  let load (artifacts : NameMap ImportArtifacts) := withImporting do
    let (_, state) ← (importModulesCore imports (globalLevel := .exported) (arts := artifacts)).run
    -- The command only queries the private audit view. The original environment retains its public view.
    -- Load at server level so the server extension entries (which carry the declaration
    -- ranges `findDeclarationRanges?` falls back to; the exported entries of the range
    -- extension are empty by design) are present in the audit environment even where a
    -- module's private part is not the main imported part.
    finalizeImport state imports {} (leakEnv := false) (loadExts := false)
      (level := .server) (isModule := false)
  try
    load (← foreignInterfaces imported sources)
  catch _ =>
    -- A private Core path may upgrade a foreign import to `import all`. In that
    -- case Lean rejects the incomplete artifacts and the full import is required.
    load {}

/-- Checks the direct imports serialized by each Core module. Allowed libraries manage their internal
    import graph. In particular, Mathlib's ImportGraph dependency uses Lake's own modules. -/
public meta def compiledImportErrors (env : Environment) : Array String := Id.run do
  let mut errors := #[]
  for (moduleInfo, data) in env.header.modules.zip env.header.moduleData do
    if isCoreModule moduleInfo.module then
      for imp in data.imports do
        unless allowedImport imp.module do
          errors := errors.push s!"compiled module {moduleInfo.module} imports {imp.module} outside the package boundary"
        if trustedBaseModules.contains moduleInfo.module &&
            !(trustedBaseModules.contains imp.module || trustedLibraryRoots.contains imp.module.getRoot) then
          errors := errors.push s!"compiled tier-1 module {moduleInfo.module} imports {imp.module}; the trusted base imports only itself and the libraries (checked on the serialized imports, not only on the source header)"
  return errors

public meta def isCoreConstant (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some index => isCoreModule env.header.modules[index.toNat]!.module
  | none => false

end Gabbro.Core.Waechter
