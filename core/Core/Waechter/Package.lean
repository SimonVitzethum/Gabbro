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

/-- Tier 1 of the trusted base (PERFECT-MODEL §7): the bases A and B, their properties and shared texts,
    the goal, and the declaration reader `Decl.Text`. Every guarantee is trusted only through these files;
    they must stay below `trustedBaseLimit` weighted lines in total and import nothing but the counted
    trusted modules (`trustedPureModules`) and the libraries (the base is standalone). Tier 1 is exactly
    the modules under `core/Core/Trusted/` outside `Proofs/`, minus tier 3: every such module stands in
    exactly one of the two lists, and the union is exactly the import closure of the goal, so growing the
    trusted text is a visible change of this file. Modules a later step brings into the goal wait in
    `core/Core/Staged/` and are trusted only once moved here; no counted module imports a staged module.
    Proof-only files stay outside the lists (they live in `Core/Trusted/Proofs/`). The hardware rows are
    tier 3 (`trustedHardwareModules`), counted separately. -/
public meta def trustedBaseModules : List Name := [
   `Core.Trusted.Event, `Core.Trusted.Axiomatic.Vocabulary, `Core.Trusted.Axiomatic.Execution,
   `Core.Trusted.Axiomatic.Memory, `Core.Trusted.Axiomatic.Control, `Core.Trusted.Axiomatic.Flow,
   `Core.Trusted.Axiomatic.Consistent, `Core.Trusted.Axiomatic.OfEvents, `Core.Trusted.Ref.MachineBaseA,
   `Core.Trusted.Ref.MachineBaseB,
   `Core.Trusted.Machine, `Core.Trusted.Decl.StepEffect, `Core.Trusted.Decl,
   `Core.Trusted.Properties, `Core.Trusted.Properties2, `Core.Trusted.Ref.Reach,
   `Core.Trusted.RunGuarantees, `Core.Trusted.Decl.Text, `Core.Trusted.Decl.TextWords,
   `Core.Trusted.Decl.Elaborate, `Core.Trusted.Decl.Form, `Core.Trusted.Decl.Ast,
   `Core.Trusted.Decl.WellFormed, `Core.Trusted.Reading, `Core.Trusted.Ideal, `Core.Trusted.Instr,
   `Core.Trusted.Platform.Start, `Core.Trusted.Ref.Control, `Core.Trusted.Ref.Order,
   `Core.Trusted.Axiomatic.Thread.Device, `Core.Trusted.Code, `Core.Trusted.Runs.CodeOutside,
   `Core.Trusted.Runs.CodeTransient,
   `Core.Trusted.Axiomatic.Thread.Registers, `Core.Trusted.Axiomatic.Thread.Base, `Core.Trusted.Axiomatic.Thread.Base2,
   `Core.Trusted.Axiomatic.Thread.Exec, `Core.Trusted.Axiomatic.Thread.Ctrl,
   `Core.Trusted.Axiomatic.Thread, `Core.Trusted.Axiomatic.Bounds,
   `Core.Trusted.Axiomatic.Secrecy, `Core.Trusted.Axiomatic.Liveness, `Core.Trusted.Axiomatic.Behaviour,
   `Core.Trusted.Runs.Fair, `Core.Trusted.Runs.Draws, `Core.Trusted.Runs.Prob, `Core.Trusted.Runs.Compose,
   `Core.Trusted.Runs.Shared, `Core.Trusted.Runs.Forms, `Core.Trusted.Runs.ProbSecure,
   `Core.Trusted.Runs.OnS, `Core.Trusted.Runs.Registers, `Core.Trusted.Runs.Flow, `Core.Trusted.Axiomatic.FlowB,
   `Core.Trusted.Axiomatic.Reach, `Core.Trusted.Axiomatic.ProbB, `Core.Trusted.Axiomatic.Timing,
   `Core.Trusted.Axiomatic.Sites, `Core.Trusted.Axiomatic.ComposeB, `Core.Trusted.Axiomatic.IdealB,
   `Core.Trusted.Goal.Legs, `Core.Trusted.Goal.LegsSteps, `Core.Trusted.Goal.Legs2, `Core.Trusted.Goal.LegsS,
   `Core.Trusted.Goal.StatementBase, `Core.Trusted.Goal.StatementNonVacuousHead,
   `Core.Trusted.Goal.StatementNonVacuous, `Core.Trusted.Goal.StatementNonVacuous2,
   `Core.Trusted.Goal.StatementNonVacuous3,
   `Core.Trusted.Goal.Statement]

/-- Tier 3 of the trusted base (PERFECT-MODEL §7): the HARDWARE rows, `Platform/Hardware`, the device rows
    (`Platform/Devices`, `DevicesIo`, `DevicesSoc`, `DevicesAccel`, `DevicesStd`, and submodules of these
    exact names) and machine S of x86-64 (`Platform/S/*`). Counted separately against
    `trustedHardwareLimit`, but trusted exactly like tier 1: self-contained (imports only the counted
    trusted modules and the libraries), definitions and statements only, the same width rule and the
    same size guard. A hardware-pattern module of `Core.Trusted.Platform` that is in no list is an error
    in `packageErrors`, so no counted module falls through between the two lists. -/
public meta def trustedHardwareModules : List Name := [
   `Core.Trusted.Platform.Hardware, `Core.Trusted.Platform.DevicesIo, `Core.Trusted.Platform.DevicesSoc,
   `Core.Trusted.Platform.DevicesAccel, `Core.Trusted.Platform.DevicesStd, `Core.Trusted.Platform.Devices,
   `Core.Trusted.Platform.S.Core, `Core.Trusted.Platform.S.Steps, `Core.Trusted.Platform.S.Machine,
   `Core.Trusted.Platform.S.Ops, `Core.Trusted.Platform.S.Trace, `Core.Trusted.Platform.S.TaintBase,
   `Core.Trusted.Platform.S.Taint,
   `Core.Trusted.Platform.S.TraceOut, `Core.Trusted.Platform.S.Regions, `Core.Trusted.Platform.S.Behaviour,
   `Core.Trusted.Platform.S.Legs, `Core.Trusted.Platform.S.Legs2,
   `Core.Trusted.Platform.S.Relational, `Core.Trusted.Platform.S.Live, `Core.Trusted.Platform.S.IdealS,
   `Core.Trusted.Platform.S.Prob, `Core.Trusted.Platform.S.System, `Core.Trusted.Platform.S.Contract,
   `Core.Trusted.Platform.S.Rules]

/-- Whether a module name matches the tier-3 hardware pattern of PERFECT-MODEL §7, with a module
    boundary after every name: exactly `Platform/Hardware` or a submodule of it, exactly one of the
    five device-row modules (`Platform/Devices`, `DevicesIo`, `DevicesSoc`, `DevicesAccel`,
    `DevicesStd`) or a submodule of one of them, or `Platform/S` or a submodule of it. No prefix
    without the separating `.` matches, so a name like `Platform/HardwareNotes` is not tier 3. -/
private meta def isHardwareModule (name : Name) : Bool :=
  name == `Core.Trusted.Platform.Hardware ||
    name.toString.startsWith "Core.Trusted.Platform.Hardware." ||
    name == `Core.Trusted.Platform.Devices ||
    name == `Core.Trusted.Platform.DevicesIo ||
    name == `Core.Trusted.Platform.DevicesSoc ||
    name == `Core.Trusted.Platform.DevicesAccel ||
    name == `Core.Trusted.Platform.DevicesStd ||
    name.toString.startsWith "Core.Trusted.Platform.Devices." ||
    name.toString.startsWith "Core.Trusted.Platform.DevicesIo." ||
    name.toString.startsWith "Core.Trusted.Platform.DevicesSoc." ||
    name.toString.startsWith "Core.Trusted.Platform.DevicesAccel." ||
    name.toString.startsWith "Core.Trusted.Platform.DevicesStd." ||
    name == `Core.Trusted.Platform.S ||
    name.toString.startsWith "Core.Trusted.Platform.S."

/-- Whether a module waits in `core/Core/Staged/`, outside the trusted base until a later step moves
    it under `core/Core/Trusted/`. -/
private meta def isStagedModule (name : Name) : Bool :=
  name == `Core.Staged || name.toString.startsWith "Core.Staged."

/-- Whether a module stands under `core/Core/Trusted/` outside `Proofs/`: exactly the counted modules
    (tier 1 and tier 3 together). -/
private meta def isTrustedBaseModule (name : Name) : Bool :=
  (name == `Core.Trusted || name.toString.startsWith "Core.Trusted.") &&
    !(name == `Core.Trusted.Proofs || name.toString.startsWith "Core.Trusted.Proofs.")

/-- All counted trusted text (tiers 1 and 3) is self-contained: its definitions and statements depend
    only on counted trusted text itself (theorems are leaves, a proof may live anywhere). The guard
    rejects a trusted definition hidden in a module outside the counted text. -/
public meta def trustedPureModules : List Name := trustedBaseModules ++ trustedHardwareModules

/-- The size limit of tier 1, in weighted lines: every physical line counts
    `max(1, ⌈codepoints/120⌉)`, so a long line cannot hide trusted text, and a tier-1 line over
    120 codepoints is itself an error (the width rule in `packageErrors`). The limit only falls;
    it rises only to the measured value when a verified finding requires tier-1 text that
    comment-only cuts cannot fit (PERFECT-MODEL §7 states the same rule). The value is the measured
    size (16006 weighted lines). -/
public meta def trustedBaseLimit : Nat := 16006

/-- The size limit of tier 3 (the hardware rows), in the same weighted lines as `trustedBaseLimit` and
    under the same width rule. The limit only falls; it rises only to the measured value under the
    rule at `trustedBaseLimit`. The value is the measured size (7163 weighted lines). -/
public meta def trustedHardwareLimit : Nat := 7163

/-- The module of the goal statement: every guarantee is read from its import closure. -/
public meta def goalModule : Name := `Core.Trusted.Goal.Statement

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
    happens on A, on B or in a libAB program running on them. The relations of `Core.Lang` say what a form of
    the language does (PERFECT-MODEL §8.7 item 2); they are no machine, since no module outside `Core.Lang`
    but the package root imports them (`packageErrors`), so neither the goal nor anything trusted names one. -/
public meta def machineModuleAllowed (m : Name) : Bool :=
  (`Core.Trusted).isPrefixOf m || (`Core.Katalog.Rows.LibAB).isPrefixOf m || (`Core.Lang).isPrefixOf m

/-- The modules that may import `Core.Lang`: itself, the package root and the root's import tables. -/
private meta def langImportAllowed (m : Name) : Bool :=
  (`Core.Lang).isPrefixOf m || [`Core, `Core.Waechter.RootImports, `Core.Waechter.Table.RootImports3].contains m

/-- The cores of the two base machines and the modules each must not reach by imports: a leg stated over
    A and again over B is redundant only while neither core reads a definition of the other
    (PERFECT-MODEL §7.1). B's comparison modules are not part of its core. -/
public meta def separatedCores : List (Name × List Name) := [
  (`Core.Trusted.Runs.CodeTransient, [`Core.Trusted.Axiomatic]),
  (`Core.Trusted.Axiomatic.Thread.Exec, [`Core.Trusted.Machine, `Core.Trusted.Properties,
    `Core.Trusted.Properties2, `Core.Trusted.RunGuarantees, `Core.Trusted.Code, `Core.Trusted.Ref,
    `Core.Trusted.Runs])]

/-- The modules `root` reaches in the import graph, itself included. -/
private meta def importClosure (graph : Std.HashMap Name (Array Import)) (root : Name) : NameSet := Id.run do
  let mut reached : NameSet := {}
  let mut pending : List Name := [root]
  while let name :: rest := pending do
    pending := rest
    unless reached.contains name do
      reached := reached.insert name
      for imp in graph[name]?.getD #[] do
        if isCoreModule imp.module then
          pending := imp.module :: pending
  return reached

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
    unless langImportAllowed source.moduleName do
      for imp in source.header.imports do
        if (`Core.Lang).isPrefixOf imp.module then
          errors := errors.push s!"{source.path} imports {imp.module}: only the language itself and the package root import Core.Lang, so that no trusted text and no goal names its relations"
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
      if trustedPureModules.contains source.moduleName && isStagedModule imp.module then
        errors := errors.push s!"trusted module {source.moduleName} imports staged module {imp.module}: no tier-1 module imports a staged module; a staged module is trusted only once moved under Core/Trusted/"
      if trustedPureModules.contains source.moduleName &&
          !(trustedPureModules.contains imp.module || trustedLibraryRoots.contains imp.module.getRoot) then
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
  for (core, foreign) in separatedCores do
    for name in importClosure graph core do
      if foreign.any (·.isPrefixOf name) then
        errors := errors.push s!"{core} reaches {name}: the cores of A and B import nothing of each other"
  let counted : List (List Name × Nat × String) :=
    [(trustedBaseModules, trustedBaseLimit, "tier 1"),
     (trustedHardwareModules, trustedHardwareLimit, "tier 3 (hardware)")]
  for (names, limit, label) in counted do
    let mut total := 0
    for name in names do
      match sources.find? (·.moduleName == name) with
      | some source =>
        let mut lineNo := 0
        for line in weightedLines source.input do
          lineNo := lineNo + 1
          total := total + weightedLine line
          if tier1LineWidth < line.toList.length then
            errors := errors.push s!"trusted module {name} line {lineNo} has {line.toList.length} codepoints (limit {tier1LineWidth}): trusted lines stay within the width limit, so no trusted text hides in an overlong line"
      | none => errors := errors.push s!"trusted module {name} ({label}) has no source in this package"
    if total > limit then
      errors := errors.push s!"the trusted base ({label}) has {total} weighted lines (limit {limit})"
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
  for name in trustedPureModules do
    if !goalClosure.contains name then
      errors := errors.push s!"trusted module {name} is not imported by {goalModule}: counted trusted text is exactly the goal's import closure; connect it to a leg or move it to Core/Staged/ until a leg reads it"
  let mut seenBase : NameSet := {}
  for name in trustedBaseModules do
    if seenBase.contains name then
      errors := errors.push s!"duplicate trustedBaseModules entry {name}"
    if isHardwareModule name then
      errors := errors.push s!"trustedBaseModules entry {name} matches the tier-3 hardware pattern: list it in trustedHardwareModules, not in tier 1"
    seenBase := seenBase.insert name
  let mut seenHardware : NameSet := {}
  for name in trustedHardwareModules do
    if seenHardware.contains name then
      errors := errors.push s!"duplicate trustedHardwareModules entry {name}"
    unless isHardwareModule name do
      errors := errors.push s!"trustedHardwareModules entry {name} is not a hardware module (Platform/Hardware, one of the five Platform/Devices* rows, or Platform/S/*): tier 3 holds the hardware rows only"
    if seenBase.contains name then
      errors := errors.push s!"trusted module {name} is listed both in tier 1 and in tier 3: every counted module stands in exactly one list"
    seenHardware := seenHardware.insert name
  for source in sources do
    if isTrustedBaseModule source.moduleName &&
        (seenBase.contains source.moduleName == seenHardware.contains source.moduleName) then
      errors := errors.push s!"trusted module {source.moduleName} stands in neither or both trusted lists: every module under Core/Trusted/ outside Proofs/ stands in exactly one of trustedBaseModules and trustedHardwareModules, and a module a later step brings into the goal waits in Core/Staged/"
    if isTrustedBaseModule source.moduleName && goalClosure.contains source.moduleName &&
        !trustedPureModules.contains source.moduleName then
      errors := errors.push s!"{goalModule} imports trusted module {source.moduleName}, which stands in neither trusted list: the counted trusted modules are exactly the goal's import closure under Core/Trusted/ outside Proofs/"
    if isHardwareModule source.moduleName && !seenHardware.contains source.moduleName then
      errors := errors.push s!"hardware module {source.moduleName} is in neither trusted list: every Platform/Hardware, one of the five Platform/Devices* rows, and Platform/S/* module stands in trustedHardwareModules, so no counted module falls through"
    if trustedPureModules.contains source.moduleName then
      if ((normalizedLines source.input).splitOn "\n").any declaresProof then
        errors := errors.push s!"trusted module {source.moduleName} proves a theorem: counted trusted text holds definitions and statements only, its proofs live in Core/Trusted/Proofs/"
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
        if trustedPureModules.contains moduleInfo.module && isStagedModule imp.module then
          errors := errors.push s!"compiled trusted module {moduleInfo.module} imports staged module {imp.module}: no tier-1 module imports a staged module (checked on the serialized imports, not only on the source header)"
        if trustedPureModules.contains moduleInfo.module &&
            !(trustedPureModules.contains imp.module || trustedLibraryRoots.contains imp.module.getRoot) then
          errors := errors.push s!"compiled trusted module {moduleInfo.module} imports {imp.module}; the trusted base imports only itself and the libraries (checked on the serialized imports, not only on the source header)"
  return errors

public meta def isCoreConstant (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some index => isCoreModule env.header.modules[index.toNat]!.module
  | none => false

end Gabbro.Core.Waechter
