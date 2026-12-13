module
public meta import Lean
public meta import Core.Waechter.Package

open Lean Parser

namespace Gabbro.Core.Waechter

private meta structure TokenAt where
  text : String
  pos : String.Pos.Raw
  deriving Inhabited

private meta def tokens (env : Environment) (input : InputContext) : Array TokenAt := Id.run do
  let context : ParserModuleContext := { env, options := {} }
  let table := getTokenTable env
  let start := mkParserState input.inputString
  let mut pos := start.pos
  let mut out := #[]
  while !input.atEnd pos do
    let space := whitespace.run input context table { start with pos }
    pos := space.pos
    if input.atEnd pos then break
    let next := input.next pos
    if input.get pos == '/' && input.get next == '-' then
      -- The whitespace parser leaves documentation comments for the command parser.
      let comment := finishCommentBlock false 1
      pos := (comment.run input context table { start with pos := input.next next }).pos
    else
      let state := (tokenFn []).run input context table { start with pos }
      let stop := if state.hasError then next
        else state.stxStack.back.getTailPos?.getD next
      out := out.push ⟨input.extract pos stop, pos⟩
      pos := stop
  return out

private meta def positiveAesopBound (ts : Array TokenAt) (first stop : Nat) (field : String) : Bool :=
  (List.range' first (stop - first)).any fun i =>
    ts[i]?.any (·.text == field) &&
    ts[i + 1]?.any (·.text == ":=") &&
    (ts[i + 2]?.bind (·.text.toNat?)).any (fun v => 0 < v && v ≤ 10000) &&
    ts[i + 3]?.any (fun t => t.text == "," || t.text == "}")

private meta def boundedAesop (ts : Array TokenAt) (i : Nat) : Bool := Id.run do
  let textAt (j : Nat) := (ts[j]?.map (·.text)).getD ""
  unless textAt (i+1) == "(" && textAt (i+2) == "config" && textAt (i+3) == ":=" && textAt (i+4) == "{" do
    return false
  let mut stop := i+5
  while stop < ts.size && textAt stop != "}" && textAt stop != "{" do
    stop := stop + 1
  return textAt stop == "}" && textAt (stop+1) == ")" &&
    positiveAesopBound ts (i+5) stop "maxRuleApplications" &&
    positiveAesopBound ts (i+5) stop "maxNormIterations"

public meta def declarationCommands : Array String :=
  #["syntax", "notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "macro", "macro_rules", "elab", "elab_rules", "run_cmd", "run_elab",
    "run_meta", "initialize", "builtin_initialize", "declare_syntax_cat",
    "simproc", "declare_linter"]

/-- The guard modules that may use declaration commands (`elab` for the guard commands
    themselves), named one by one: every other module, guard modules included, is scanned
    for them. Public so the configuration pin (`waechterConfigPinRoot`) bundles the list and
    the forbidden words: exempting a module or dropping a word must move the pin. -/
public meta def declarationCommandModules : Array Name :=
  #[`Core.Waechter.Check, `Core.Waechter.Lokal]

private meta def declarationCommand (text : String) : Option String :=
  declarationCommands.find? (fun w => text == w || text.startsWith (w ++ ":"))

private meta def lineLead (input : InputContext) (ts : Array TokenAt) (i : Nat) : Array String := Id.run do
  let line := (input.fileMap.toPosition ts[i]!.pos).line
  let mut out := #[]
  let mut j := i
  while j > 0 do
    let prev := ts[j-1]!
    if (input.fileMap.toPosition prev.pos).line != line then break
    out := out.push prev.text
    j := j - 1
  return out.reverse

private meta def localTacticMacro (input : InputContext) (ts : Array TokenAt) (i : Nat)
    (lead : Array String) : Bool := Id.run do
  if ts[i]!.text != "macro" then return false
  unless lead.contains "local" do return false
  unless (ts[i+1]?.map (fun t => t.text.startsWith "\"")).getD false do return false
  let line := (input.fileMap.toPosition ts[i]!.pos).line
  let mut j := i + 2
  let mut colon := false
  let mut tactic := false
  while j < ts.size do
    if (input.fileMap.toPosition ts[j]!.pos).line != line then break
    let txt := ts[j]!.text
    if txt == ":" then colon := true
    else if colon && txt == "tactic" then tactic := true
    else if tactic && txt == "=>" then return true
    j := j + 1
  return false


public meta structure SourceAudit where
  errors : Array String
  wildcardArms : Array Position

/-- Token text with quoted-identifier brackets removed and a leading `_root_.` stripped, so
    `«sorryAx»` and `_root_.of_decide_eq_true` compare like their plain spellings. -/
private meta def normalizedToken (text : String) : String :=
  let stripped := (text.replace "«" "").replace "»" ""
  if stripped.startsWith "_root_." then (stripped.drop 7).toString else stripped

/-- Whether a token only mentions a name (a backtick-quoted name or a string literal), as
    the guard modules legitimately do for the names they forbid. Mentions elaborate to a
    `Name` value, never to the constant, so they are not code tokens. -/
private meta def mentionToken (text : String) : Bool :=
  text.startsWith "`" || text.startsWith "\""

/-- Scans Lean tokens, skipping comments and treating strings and quoted identifiers as single tokens.
    It rejects forbidden words, the witness filename convention, and options on the decision tactic.
    Decision.lean checks the goals of retained decision proofs. An anonymous `example` followed by
    an inline or indented decision tactic is refused because its proof is discarded, as is the term-mode
    `of_decide_eq_true` (its goal is likewise invisible to the decision audit in an anonymous example).
    The speed rule requires `only` after `simp`, `simp_all`, `simpa` and `simp?`, even in nonterminal
    positions. As code tokens (plain or `_root_.`-prefixed or `«…»`-quoted spellings, but not
    backtick mentions), `sorryAx`, `ofReduceBool`, `of_decide_eq_true`, `opaque`, `extern` and
    `implemented_by` are forbidden in every module, guard modules included (the elaborated
    audit in `Dependencies.lean` is the backstop). In tier-1 modules, runnable commands
    (`#eval`, `#reduce`, `#print`), every `export` command or attribute, and every
    `theorem`/`lemma`/`example` token are refused as well, and `set_option` is refused in
    every module (the package sets the budget options in its lakefile, pinned by
    guardian 1; there is no allowed source option). An Aesop
    call requires an initial literal config with positive rule-application and normalization
    bounds (at most 10000 each), each bound a plain literal. Outside the guard modules
    named in `declarationCommandModules`, declaration commands
    (`syntax`, `notation`, `macro`, `elab`, `initialize`, and the rest) are refused at any
    position (fail-closed: a second command on the same line hides nothing), except a
    `local macro "…" : tactic` proof tactic. This is a lexical policy, so it does not
    reconstruct macro expansions or inspect code inside string antiquotations. -/
public meta def auditSource (env : Environment) (source : Source) : SourceAudit := Id.run do
  let input := mkInputContext source.input source.path.toString
  let ts := tokens env input
  let mut errors := #[]
  let mut wildcardArms := #[]
  let mut examplePosition : Option Position := none
  let excluded := ["sorry", "admit", "native_decide", "axiom", "unsafe", "partial", "of_decide_eq_true"]
  let witnessName := source.moduleName.toString.toLower
  if witnessName.contains "witness" || witnessName.contains "zeuge" then
    errors := errors.push s!"{source.path}: forbidden witness module name"
  let mayDeclare := declarationCommandModules.contains source.moduleName
  let isTier1 := trustedBaseModules.contains source.moduleName
  for i in [0:ts.size] do
    let t := ts[i]!
    let after := (ts[i+1]?.map (·.text)).getD ""
    let afterNext := (ts[i+2]?.map (·.text)).getD ""
    let nt := normalizedToken t.text
    let mention := mentionToken t.text
    let afterN := normalizedToken after
    let afterNextN := normalizedToken afterNext
    let simpName := ["simp", "simp_all", "simpa", "simp?"].contains nt ||
      nt.endsWith ".simp" || nt.endsWith ".simp_all" || nt.endsWith ".simpa" ||
      nt.endsWith ".simp?"
    let aesopName := nt == "aesop" || nt == "aesop?" ||
      nt.endsWith ".aesop" || nt.endsWith ".aesop?"
    if nt == "example" then
      examplePosition := some (input.fileMap.toPosition t.pos)
    let message :=
      if !mention && excluded.contains nt then some s!"forbidden Lean token {t.text}"
      else if !mention && (nt == "sorryAx" || nt.endsWith ".sorryAx" ||
          nt == "ofReduceBool" || nt.endsWith ".ofReduceBool" ||
          nt.endsWith ".of_decide_eq_true") then
        some s!"forbidden Lean token {t.text}"
      else if !mention && ["opaque", "extern", "implemented_by"].contains nt then
        some s!"forbidden Lean token {t.text}"
      else if isTier1 && !mention &&
          (nt == "#eval" || nt == "#reduce" || nt == "#print") then
        some s!"runnable command {nt} in a tier-1 module: tier 1 contains no runnable code     (PERFECT-MODEL §7.1)"
      else if isTier1 && !mention && nt == "export" then
        some "export command or attribute in a tier-1 module: tier 1 contains no runnable code (PERFECT-MODEL §7.1)"
      else if isTier1 && !mention && ["theorem", "lemma", "example"].contains nt then
        some s!"{nt} command in a tier-1 module: tier 1 holds definitions and statements only (its proofs live in Core/Trusted/Proofs/)"
      else if !mention && nt == "set_option" then
        some (s!"set_option {after} in a Core source file: options are set by the package " ++
          s!"(PERFECT-MODEL §6.8); no module needs one")
      else if nt == "decide" && after == "+" && afterNextN == "kernel" then
        some "forbidden kernel decision tactic"
      else if nt == "decide" &&
          (after == "+" || after == "-" || (after == "(" && afterNextN == "config")) then
        some "decision tactic options are forbidden by the fast-build policy"
      else if nt == "decide" && examplePosition.isSome then
        some "decision proof in an anonymous example is unavailable to the fast-build guard"
      else if simpName && afterN != "only" then
        some s!"{t.text} requires only (the unbounded simp set is forbidden)"
      else if aesopName && !boundedAesop ts i then
        some "aesop requires explicit positive maxRuleApplications and maxNormIterations"
      else none
    if let some message := message then
      let pos := input.fileMap.toPosition t.pos
      errors := errors.push s!"{source.path}:{pos.line}:{pos.column}: {message}"
    if !mayDeclare then
      if let some word := declarationCommand nt then
        unless localTacticMacro input ts i (lineLead input ts i) do
          let pos := input.fileMap.toPosition t.pos
          errors := errors.push s!"{source.path}:{pos.line}: forbidden declaration command {word} in a Core source file"
    -- An `example` context ends only at the next command keyword, never at a dedent: a
    -- `decide` tactic at column 0 still belongs to the example it follows.
    if nt != "example" &&
        ["theorem", "lemma", "def", "inductive", "structure", "class", "instance", "abbrev",
         "namespace", "section", "end", "open", "attribute", "variable", "set_option",
         "import", "module", "public", "private", "protected", "noncomputable", "unsafe",
         "partial", "#check_core", "#check_decisions"].contains nt then
      examplePosition := none
    if t.text == "_" && (after == "=>" || after == "↦") then
      wildcardArms := wildcardArms.push (input.fileMap.toPosition t.pos)
  return ⟨errors, wildcardArms⟩

end Gabbro.Core.Waechter
