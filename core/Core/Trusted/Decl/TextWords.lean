module

public import Core.Trusted.Decl.Text

/-
  The words and lines of a declaration text after comments are stripped, split out of
  `Text` so that file stays within the size guard; the names are unchanged.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The text without its comments, read in mode `m` (`0` code, `1` a line comment `//` up to its newline, `k + 2` a
    block comment `/* … */` nested `k + 1` deep): each becomes a space, so no word in a comment is read. -/
def stripText : Nat → List Char → List Char
  | _, [] => []
  | 0, '/' :: '/' :: r => ' ' :: stripText 1 r
  | 0, '/' :: '*' :: r => ' ' :: stripText 2 r
  | 0, c :: r => c :: stripText 0 r
  | 1, '\n' :: r => '\n' :: stripText 0 r
  | 1, _ :: r => stripText 1 r
  | n + 2, '*' :: '/' :: r => ' ' :: stripText (if n = 0 then 0 else n + 1) r
  | n + 2, '/' :: '*' :: r => stripText (n + 3) r
  | n + 2, '\n' :: r => '\n' :: stripText (n + 2) r
  | n + 2, _ :: r => stripText (n + 2) r

/-- `stripText` with refusal: `none` where a block comment does not end or a quote stands outside a comment (the text
    has no string or character literals), and otherwise `some` of exactly the text `stripText` strips it to. -/
def stripText? : Nat → List Char → Option (List Char)
  | 0, [] => some []
  | 1, [] => some []
  | _ + 2, [] => none
  | 0, '\'' :: _ => none
  | 0, '"' :: _ => none
  | 0, '/' :: '/' :: r => (stripText? 1 r).map (' ' :: ·)
  | 0, '/' :: '*' :: r => (stripText? 2 r).map (' ' :: ·)
  | 0, c :: r => (stripText? 0 r).map (c :: ·)
  | 1, '\n' :: r => (stripText? 0 r).map ('\n' :: ·)
  | 1, _ :: r => stripText? 1 r
  | n + 2, '*' :: '/' :: r => (stripText? (if n = 0 then 0 else n + 1) r).map (' ' :: ·)
  | n + 2, '/' :: '*' :: r => stripText? (n + 3) r
  | n + 2, '\n' :: r => (stripText? (n + 2) r).map ('\n' :: ·)
  | n + 2, _ :: r => stripText? (n + 2) r

/-- A character of a word. -/
def isWordChar (ch : Char) : Bool :=
  ch.isAlphanum || ch == '_' || (127 < ch.toNat && ch.toNat ≠ 160)

/-- A separator character is whitespace, vertical tab, form feed or a non-breaking space, and never a
    character of a word. -/
def isSepChar (ch : Char) : Bool :=
  !isWordChar ch && (ch.isWhitespace || ch.toNat = 11 || ch.toNat = 12 || ch.toNat = 160)

/-- The words of a line, separated by separator characters. -/
def wordsOf (line : List Char) : List (List Char) :=
  splitChars isSepChar line

/-- The line has the head of an assignment: one word before its first `=`, word/separator chars only. -/
def isAssignHead (line : List Char) : Bool :=
  line.contains '=' &&
    (splitChars (fun ch => !isWordChar ch) (line.takeWhile (· != '='))).length == 1 &&
    (line.takeWhile (· != '=')).all (fun ch => isWordChar ch || isSepChar ch)

/-- The line is empty or a `declare` line that is not the head of an assignment (an assignment is code,
    not a declaration, whatever its register is named): it belongs to the header. -/
def headerLine (line : List Char) : Bool :=
  if isAssignHead line then false
  else match wordsOf line with
  | w :: r :: _ => w == "declare".toList && !(r == "=".toList)
  | w :: _ => w == "declare".toList
  | [] => true

/-- The letters of the first word of the line begin with `declare` in any case, whatever else it holds (a
    mistyped declaration), or its first seven characters each are a character outside ASCII or the letter of
    `declare` there in any case (a look-alike letter, as a Cyrillic `е`). -/
def declareLine (line : List Char) : Bool := match wordsOf line with
  | w :: _ => "declare".toList.isPrefixOf ((w.filter Char.isAlpha).map Char.toLower) ||
      (decide (7 ≤ w.length) && ((w.take 7).zip "declare".toList).all fun (a, b) => decide (127 < a.toNat) || a.toLower
        == b)
  | [] => false

/-- The header of a text: its first lines up to the first line that is neither empty nor a `declare` line, read without
    comments (a comment before or between the declarations ends nothing, and a declaration inside a comment is none). -/
def headerOf (text : String) : List (List Char) :=
  (splitChars (· == '\n') (stripText 0 text.toList)).takeWhile headerLine

/-- The `declare` lines of the header of a text, each read as a declaration (`none`: a line of no listed
    form). Declarations are read from the header only. -/
def declsOf (text : String) : List (Option DeclLine) :=
  (headerOf text).filterMap fun line =>
    match wordsOf line with
    | w :: rest => if w == "declare".toList then some (declOfWords rest) else none
    | [] => none

/-- The declarations of a text. -/
def declLines (text : String) : List DeclLine := (declsOf text).filterMap id

/-- The durable region a program text declares (`declare durable B N`): the `N` words from word address `B`. -/
def durableOfText (text : String) : Option (Nat × Nat) :=
  (declLines text).foldl (fun o d => match d with | .durable b n => some (b, n) | _ => o) none

/-- The durable contents `w` as a recovery condition reads them: the words of the durable region, every other
    word zero, so a condition speaks only of memory whose address the text fixes. -/
def durableView (r : Option (Nat × Nat)) (w : Nat → Nat) (l : Nat) : Nat :=
  match r with
  | some (b, n) => if b ≤ l ∧ l < b + n then w l else 0
  | none => 0

/-- The families of contexts a program text declares, each with its first context, its line and its number. -/
def familiesOfText (text : String) : List (Nat × Nat × Nat) :=
  (declLines text).filterMap fun d => match d with | .entry c l n => some (c, l, n) | _ => none

/-- The context whose lines speak of context `c`: the first one of its family, or itself. -/
def headOfText (text : String) (c : Ctx) : Ctx :=
  (((familiesOfText text).find? fun f => decide (f.1 ≤ c ∧ c < f.1 + f.2.2)).map Prod.fst).getD c

/-- The entries a program text declares (`declare entry C L`): each context with the line its code begins at. -/
def entriesOfText (text : String) : List (Nat × Nat) :=
  (familiesOfText text).map fun f => (f.1, f.2.1)

/-- The party and the level a program text declares for channel `n` (`declare channel N P L`), if any. -/
def channelOfText (text : String) (n : Nat) : Option (Ctx × Nat) :=
  (declLines text).foldl
    (fun o d => match d with | .channel n' p l => if n' = n then some (p, l) else o | _ => o) none

/-- The label of the answers to question `q`: the one the text declares (`declare label Q N`, or zero), joined with the
    declared level of the channel `q`, for a message on a channel is as secret as what travels on it. -/
def labelOfText (text : String) (q : Nat) : Nat :=
  (declLines text).foldl (fun n d => match d with | .label q' m => if q' = q then m else n | _ => n) 0 |||
    (channelOfText text q).elim 0 Prod.snd

/-- The domain every context of a program text starts in. -/
def domainsOfText (text : String) (c : Ctx) : Domain :=
  (declLines text).foldl (fun n d => match d with | .domain c' m => if c' = headOfText text c then m else n | _ => n) 0

/-- The level of a domain of a program text. -/
def levelOfText (text : String) (dom : Domain) : Nat :=
  (declLines text).foldl (fun n d => match d with | .level d' m => if d' = dom then m else n | _ => n) 0

/-- The declarations a program text makes, as the guarantees read them. The bus side of a declared device is an outside
    party cleared for the level of the domain the device starts in: what a compromised device does. -/
def Decl.ofText (text : String) : Decl where
  constDuration := (declLines text).foldl (fun n d => match d with | .constTime m => some m | _ => n) none
  budget := fun dom => (declLines text).foldl
    (fun o d => match d with | .budget d' m => if d' = dom then some m else o | _ => o) none
  memLimit := fun dom => (declLines text).foldl
    (fun o d => match d with | .memLimit d' m => if d' = dom then some m else o | _ => o) none
  holdLimit := fun l => (declLines text).foldl
    (fun o d => match d with | .holdLimit l' m => if l' = l then some m else o | _ => o) none
  recover := fun w => (declLines text).all fun d => match d with
    | .recover as => as.any (·.eval (durableView (durableOfText text) w))
    | _ => true
  outside := fun c => (declLines text).any fun d => match d with
    | .outside c' _ => c' == c | .device _ c' _ => busSide c' == c | _ => false
  clearance := fun c => (declLines text).foldl
    (fun n d => match d with
      | .outside c' m => if c' = c then m else n
      | .device _ c' _ => if busSide c' = c then levelOfText text (domainsOfText text c') else n
      | _ => n) 0
  release := fun c ch => (declLines text).any fun d => match d with
    | .release c' ch' => c' == headOfText text c && ch' == ch
    | _ => false
  reveal := fun c => (declLines text).foldl (fun n d => match d with
    | .reveal c' m => if c' = headOfText text c then m else n
    | _ => n) 0
  level := levelOfText text
  deterministic := (declLines text).any fun d => match d with
    | .deterministic => true
    | _ => false
  random := fun q => (declLines text).foldl
    (fun o d => match d with | .random q' ws => if q' = q then ws else o | _ => o) []
  items := fun q => (declLines text).any fun d => match d with | .items q' => q' == q | _ => false
  ends := (declLines text).filterMap fun d => match d with
    | .ends c n p r => some (c, n, p, r)
    | _ => none
  terminates := fun c => (declLines text).any fun d => match d with
    | .terminates c' => c' == headOfText text c
    | _ => false
  endless := fun c => (declLines text).any fun d => match d with
    | .endless c' => c' == headOfText text c
    | _ => false
  expected := fun c => (declLines text).foldl
    (fun o d => match d with | .expected c' b => if c' = headOfText text c then some b else o | _ => o) none
  privacy := fun q => (declLines text).foldl
    (fun o d => match d with | .privacy q' p r => if q' = q then some (p, r) else o | _ => o) none
  guess := fun q => (declLines text).foldl
    (fun o d => match d with | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none
  protocol := fun ch => (declLines text).foldl
    (fun o d => match d with | .protocol ch' ts => if ch' = ch then some ts else o | _ => o) none
  share := fun dom => (declLines text).foldl
    (fun o d => match d with | .share d' n => if d' = dom then some n else o | _ => o) none
  reach := fun c =>
    let ls := declLines text; let c := headOfText text c
    if ls.any (fun d => match d with | .sends c' _ => c' == c | .asks c' _ => c' == c | _ => false) then
      some (ls.foldl (fun o d => match d with | .sends c' chs => if c' = c then chs else o | _ => o) [],
        ls.foldl (fun o d => match d with | .asks c' qs => if c' = c then qs else o | _ => o) [])
    else none
  faults := (declLines text).foldl (fun o d => match d with | .faults n p => some (n, p) | _ => o) none
  qlabel := labelOfText text
  switches := fun d e => decide (d = e) || (declLines text).any fun l => match l with
    | .switch d' e' => d' == d && e' == e
    | _ => false
  session := fun ch => (declLines text).foldl
    (fun o d => match d with | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o | _ => o) none
  device := fun c => (declLines text).any fun l => match l with | .device _ c' _ => c' == c | _ => false
  delivers := fun c => (declLines text).any fun l => match l with
    | .device dv c' _ => c' == c && dv.delivers
    | _ => false
  channel := channelOfText text
/-- The constants of a declared device, in the order of the declaration. -/
def paramsOf (ns : List Nat) : Gabbro.Core.LibAB.DeviceParams :=
  { qbase := ns.getD 0 0, stride := ns.getD 1 1, bit := ns.getD 2 0, dom := ns.getD 3 0, purpose := ns.getD 4 0,
    point := ns.getD 5 0, size := ns.getD 6 0, width := ns.getD 7 0, normalDom := ns.getD 8 0,
    secureDom := ns.getD 9 1, period := ns.getD 10 1, digest := ns.getD 11 0 }

/-- The text selects the row `messageOrdered` (45): an interrupt of a device is a write behind its earlier writes. -/
def messageOrderedText (text : String) : Bool :=
  (declLines text).any fun l => match l with | .row i => i == 45 | _ => false

/-- The devices a program text declares, each with the context that runs it and its constants, with every
    misconfiguration corrected: the constants of each device are normalised (`DeviceParams.normalize`), and
    of two devices declared for one context (which `DeclsWellFormed` refuses) only the first is placed. -/
def devicesOfText (text : String) : List (Gabbro.Core.LibAB.Device × Ctx × Gabbro.Core.LibAB.DeviceParams) :=
  ((declLines text).filterMap fun d => match d with
    | .device dv c ps => some (dv, c, { (paramsOf ps).normalize with ordered := messageOrderedText text })
    | _ => none).foldl (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) []

/-- The address the code of the declared devices starts at (by default far above any program). -/
def deviceBaseOfText (text : String) : Nat :=
  (declLines text).foldl (fun b d => match d with | .deviceBase n => n | _ => b) (2 ^ 40)

/-- The host contract of the catalogue a program text selects (`declare os N`; by default the first). -/
def osOfText (text : String) : Nat :=
  (declLines text).foldl (fun b d => match d with | .os n => n | _ => b) 0

/-- Whether a program text names the channel through the time of its operands open (`declare opentiming`). -/
def opensTiming (text : String) : Bool :=
  (declLines text).any fun d => match d with | .opens t => t | _ => false

/-- Whether it names the channel through the clock frequency open: `declare openfrequency`, and `opentiming` too, for
    what follows an operand in cycles does so in seconds. -/
def opensFrequency (text : String) : Bool :=
  (declLines text).any fun d => match d with | .opens _ => true | _ => false

/-- The rows of the catalogue a program text selects: its `declare row` lines and its `consttime` durations, row 29
    (`stableHw`) and row 30 (`noPartialReset`) with every text, as a `constTime` carries its comparison row: every row
    field holding over the whole run, and no partial reset of any started context mid-run while the rest runs on, are
    duties of the language's platform, selected by every text alike (`GabbroGoal` names both). An `isolated n`
    declaration selects row `32 * n + 1` and the partition row `32 * n + 2` (domain `n` has a timing cell no other
    domain uses) and row `14` (`timingFlush`) always with it: a spawn or a domain switch can place a context in another
    domain at run time, sharing the machine's pieces with the isolated domain, so the flush is owed whether or not the
    text declares another domain. -/
def rowsOfText (text : String) : List Nat :=
  ((declLines text).flatMap fun d => match d with
    | .row i => [i]
    | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2, 14]
    | _ => []) ++ [29, 30]

/-- The text says how the time its operands take stands to its labelled values: it selects row `5` (`dataIndependent`)
    or names the channel open, one of the two and not both. -/
def TimingStated (text : String) : Prop :=
  5 ∈ rowsOfText text ↔ opensTiming text = false

/-- The text says how the clock frequency stands to its labelled values: it selects row `37` (`fixedFrequency`) or
    names the channel open, one of the two and not both. -/
def FrequencyStated (text : String) : Prop :=
  37 ∈ rowsOfText text ↔ opensFrequency text = false

end Gabbro.Core.Ref
