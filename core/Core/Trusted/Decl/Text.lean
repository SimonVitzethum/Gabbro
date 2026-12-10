module

public import Core.Trusted.Decl
public import Core.Trusted.Platform.Devices

/-
  The declarations of a program, read from its text by the trusted base itself, so that no elaboration
  stands between what the programmer wrote and what the guarantees are measured against. A declaration is
  a line whose first word is `declare`; every other line belongs to the language and is not read here.
  Words are separated by spaces and tabs, numbers are decimal. The forms are

    declare consttime N            every constant-time comparison takes N (selects the row for it)
    declare budget D N             domain D has the time budget N
    declare memlimit D N           the live cells of domain D take at most N words
    declare holdlimit L N          lock L is held at most N of its holder domain's time (a holder that
                                   waits, for a lock or a join, or is not scheduled, takes none)
    declare outside C N            context C is an outside party with clearance N (the memory it provides
                                   counts against its domain: give it a domain of its own)
    declare domain C D             context C starts in domain D
    declare row I                  the program selects row I of the catalogue
    declare confined C             the program selects the row confining outside party C (needed for every
                                   outside party: an unconfined one breaks memory safety)
    declare isolated D             the program selects the row isolating the clock of domain D
    declare partitioned D          the program selects the row giving domain D its own timing cell
    declare reliable               the program selects the row for reliable memory
    declare bounded N              the program selects the row bounding every instruction by N
    declare dataindependent        the program selects the row for timing independent of values
    declare reliablecompute        the program selects the row for reliable registers and execution units
                                   (needed by every program that accesses memory: a glitched register breaks
                                   memory safety)
    declare nocrash                the program selects the row for a machine that never stops by itself
    declare multicopy              the program selects the row for multi-copy-atomic hardware
    declare specbarrier            the program selects the row for a speculation barrier with every fence
    declare release C CH           context C may release on channel CH the result of a release function
                                   (a keyed hash `mac`, a comparison in constant time); only that value,
                                   hiding as much as the keyed hash is hard, may depend on secrets
    declare level D N              domain D has level N (its contexts observe at level N)
    declare deterministic          the same answers give the same messages
    declare random Q W0 W1 ...     answers to question Q are drawn: payload d with weight Wd
    declare ends C N P R           context C takes N steps without ending with probability at most 1 - P/R
    declare terminates C           context C ends almost surely within its own steps (a stall breaks progress)
    declare expected C B           context C takes at most B steps in expectation
    declare privacy Q P R          answers to Q are private; one changed answer changes the probability of any
                                   set of messages by at most the factor P/R
    declare guess Q P R K          an adversary with at most K answers guesses the first answer to the random
                                   question Q with probability at most P/R
    declare protocol CH S Q T ...  messages sent on channel CH follow the transitions (S, Q, T) from state 0
    declare share D N              a context of domain D advances within N rounds of a bounded-fair scheduler
    declare device KIND C P ...    context C runs the device KIND (a name of `LibAB.Device`) with the
                                   constants P (queue base, stride, bit, domain, purpose, point, size, width,
                                   normal domain, secure domain, period, digest, in this order; missing ones take
                                   defaults, more than twelve are ill formed)
    declare devicebase B           the code of the declared devices starts at address B
    declare sends C CH ...         context C sends only on these channels (its reach)
    declare asks C Q ...           context C asks only these questions (its reach)
    declare faults K [P]           up to K faults of the memory are corrected, or detected at point P
    declare session CH Q SIDE S D Q' T ...   a session with another program: sent on CH, answered on question Q,
                                   as side SIDE (0 or 1), transitions (S, D, Q', T) with direction D (0 or 1)
    declare recover A or A ...     the durable contents satisfy one of the atoms
                                   (`eq L N`, `ne L N`, `le L L'`); all recover lines must hold; an atom
                                   reads a word of the durable region, every other word reads as zero
    declare durable B N            the durable region: the N words from word address B (on S, the bytes
                                   from 8 * B); the program creates its one cell there again in every start,
                                   which keeps its contents
    declare label Q N              answers to question Q carry the label N (undeclared: zero)
    declare switch D E             a context may switch from domain D to domain E (undeclared: only within
                                   one domain); a spawned context starts in the domain declared for it
    declare entry C L              the code of context C begins with the text from line L (counted from 0);
                                   on S its threads are the ones started at the code the rules produce
                                   for that line (undeclared, context 0 begins at the start of the code)
    declare os N                   the program runs under host contract N of the catalogue (`S.osCatalogue`);
                                   a number the catalogue does not hold is refused

  Labels, clearances, levels and channels are sets of compartments, one per bit (`Flows`): a party or
  domain of label `N` sees exactly the channels and data whose compartments are among those of `N`. A
  channel is named by its label, so two endpoints are told apart by a compartment each (a network channel
  `2`, a log channel `4`), and parties with disjoint compartments see nothing of each other.
  An item is declared at most once: a second declaration of the same item (the same bound, party, domain,
  question, channel, context or global setting) makes the declarations ill formed, so no accepted
  declaration is silently replaced. (The readers alone are last-wins for the scalar fields and first-wins
  between two devices of one context; only under `DeclsWellFormed`, which refuses the duplicates, do they
  read the text as written — up to device normalisation: `DeviceParams.normalize` reads a zero stride,
  size, width or period as one and a secure domain equal to the normal domain as the next one, and
  well-formedness refuses the equal domains only for a monitor-class device.) Rows, releases, switches,
  recovery conditions, ending bounds and the flags
  `deterministic` and `terminates` may repeat; they add up. Undeclared:
  no budget, no limit, no outside party, domain zero, no row, recovery always admitted, no release, level
  zero, not deterministic, no durable region (recovery atoms read zeros), answers of label zero, contract 0.
  Declarations stand in the header: the first lines of the text, read without comments, up to the first
  line that is neither empty nor a `declare` line. A later line whose first word is `declare` in any case and with any other
  characters in it (a mistyped or misencoded declaration), and a `declare` line of no listed form, make the declarations ill formed
  (`DeclsWellFormed`); the goal requires well-formed declarations, so no declaration is silently ignored.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A condition on the durable contents. -/
inductive RecoverAtom where
  | eq (l : Loc) (n : Nat)
  | ne (l : Loc) (n : Nat)
  | le (l l' : Loc)

/-- Whether the durable contents `w` satisfy the atom. -/
def RecoverAtom.eval (w : Loc → Nat) : RecoverAtom → Bool
  | .eq l n => w l == n
  | .ne l n => w l != n
  | .le l l' => decide (w l ≤ w l')

/-- One declaration. -/
inductive DeclLine where
  | constTime (n : Nat)
  | budget (d : Domain) (n : Nat)
  | memLimit (d : Domain) (n : Nat)
  | holdLimit (l : Lock) (n : Nat)
  | outside (c : Ctx) (clearance : Nat)
  | domain (c : Ctx) (d : Domain)
  | row (i : Nat)
  | recover (atoms : List RecoverAtom)
  | release (c : Ctx) (channel : Nat)
  | level (d : Domain) (n : Nat)
  | deterministic
  | random (q : Nat) (weights : List Nat)
  | ends (c : Ctx) (n p r : Nat)
  | terminates (c : Ctx)
  | expected (c : Ctx) (b : Nat)
  | privacy (q p r : Nat)
  | guess (q p r k : Nat)
  | protocol (channel : Nat) (transitions : List (Nat × Nat × Nat))
  | share (d : Domain) (n : Nat)
  | device (d : Gabbro.Core.LibAB.Device) (c : Ctx) (params : List Nat)
  | deviceBase (b : Nat)
  | session (channel q : Nat) (side : Bool) (transitions : List (Nat × Bool × Nat × Nat))
  | sends (c : Ctx) (channels : List Nat)
  | asks (c : Ctx) (questions : List Nat)
  | faults (k : Nat) (point : Option Nat)
  | os (n : Nat)
  | label (q n : Nat)
  | durable (base size : Nat)
  | switch (d e : Nat)
  | entry (c line : Nat)

/-- The pieces of `cs` between separators, without empty pieces. -/
def splitChars (sep : Char → Bool) (cs : List Char) : List (List Char) :=
  (cs.foldr (fun ch acc => if sep ch then [] :: acc else
    match acc with
    | [] => [[ch]]
    | w :: ws => (ch :: w) :: ws) [[]]).filter fun w => !w.isEmpty

/-- The pieces of `cs` between separators, empty pieces included: the raw lines of a text, whose count
    entry lines (`declare entry C L`, counted from 0) are measured against. -/
def splitCharsAll (sep : Char → Bool) (cs : List Char) : List (List Char) :=
  cs.foldr (fun ch acc => if sep ch then [] :: acc else
    match acc with
    | [] => [[ch]]
    | w :: ws => (ch :: w) :: ws) [[]]

/-- A decimal number: a nonempty run of digits. -/
def natOfChars (cs : List Char) : Option Nat :=
  if !cs.isEmpty && cs.all (fun ch => decide ('0'.toNat ≤ ch.toNat ∧ ch.toNat ≤ '9'.toNat)) then
    some (cs.foldl (fun n ch => 10 * n + (ch.toNat - '0'.toNat)) 0)
  else none

/-- One atom of a recovery condition. -/
def atomOf (k a b : List Char) : Option RecoverAtom :=
  match natOfChars a, natOfChars b with
  | some x, some y =>
      if k == "eq".toList then some (.eq x y)
      else if k == "ne".toList then some (.ne x y)
      else if k == "le".toList then some (.le x y)
      else none
  | _, _ => none

/-- The atoms of a recovery condition, separated by `or`. -/
def atomsOf : List (List Char) → Option (List RecoverAtom)
  | [k, a, b] => (atomOf k a b).map fun x => [x]
  | k :: a :: b :: o :: rest =>
      if o == "or".toList then
        match atomOf k a b, atomsOf rest with
        | some x, some xs => some (x :: xs)
        | _, _ => none
      else none
  | _ => none

/-- The device a name in a declaration denotes. -/
def deviceOfName (w : List Char) : Option Gabbro.Core.LibAB.Device :=
  (([("dma", .dma),
    ("uart", .uart),
    ("rtc", .rtc),
    ("watchdog", .watchdog),
    ("gpio", .gpio),
    ("i2c", .i2c),
    ("spi", .spi),
    ("usbHost", .usbHost),
    ("sata", .sata),
    ("sdmmc", .sdmmc),
    ("virtioBlock", .virtioBlock),
    ("virtioNet", .virtioNet),
    ("can", .can),
    ("audio", .audio),
    ("display", .display),
    ("sensor", .sensor),
    ("smmu", .smmu),
    ("gic", .gic),
    ("gicIts", .gicIts),
    ("armTimer", .armTimer),
    ("psci", .psci),
    ("scmi", .scmi),
    ("rme", .rme),
    ("mpam", .mpam),
    ("armPmu", .armPmu),
    ("coresight", .coresight),
    ("riscvIommu", .riscvIommu),
    ("plic", .plic),
    ("aplic", .aplic),
    ("imsic", .imsic),
    ("aclint", .aclint),
    ("sbi", .sbi),
    ("pmp", .pmp),
    ("worldGuard", .worldGuard),
    ("zkr", .zkr),
    ("riscvHpm", .riscvHpm),
    ("vtd", .vtd),
    ("amdIommu", .amdIommu),
    ("ioapic", .ioapic),
    ("lapic", .lapic),
    ("hpet", .hpet),
    ("acpiPm", .acpiPm),
    ("rdrand", .rdrand),
    ("tdx", .tdx),
    ("nic", .nic),
    ("block", .block),
    ("iommu", .iommu),
    ("mmu", .mmu),
    ("interruptController", .interruptController),
    ("timer", .timer),
    ("power", .power),
    ("rng", .rng),
    ("tpm", .tpm),
    ("persistence", .persistence),
    ("perfCounter", .perfCounter),
    ("watch", .watch),
    ("eccScrubber", .eccScrubber),
    ("timingFlush", .timingFlush),
    ("microcode", .microcode),
    ("vcpu", .vcpu),
    ("monitor", .monitor),
    ("commandProcessor", .commandProcessor),
    ("barrier", .barrier),
    ("rayTracing", .rayTracing),
    ("texture", .texture),
    ("matrix", .matrix)] : List (String × Gabbro.Core.LibAB.Device)).find? fun p => p.1.toList == w).map Prod.snd

/-- Consecutive triples of a list of numbers. -/
def triplesOf : List Nat → List (Nat × Nat × Nat)
  | a :: b :: c :: rest => (a, b, c) :: triplesOf rest
  | _ => []

/-- Every direction among the words read four at a time is `0` or `1`. -/
def dirsOk : List Nat → Bool
  | _ :: d :: _ :: _ :: rest => decide (d ≤ 1) && dirsOk rest
  | _ => true

/-- The words read four at a time as transitions with a direction (`1` is `true`). -/
def quadsOf : List Nat → List (Nat × Bool × Nat × Nat)
  | a :: d :: b :: c :: rest => (a, d == 1, b, c) :: quadsOf rest
  | _ => []

/-- A declaration of a list-shaped key (any number of items) from its key and items. -/
def declList (k : List Char) (rest : List (List Char)) : Option DeclLine :=
  if k == "recover".toList then (atomsOf rest).map .recover
  else if k == "random".toList then
    match rest.map natOfChars with
    | some q :: ws => if ws.all Option.isSome && !ws.isEmpty then some (.random q (ws.filterMap id)) else none
    | _ => none
  else if k == "device".toList then
    match rest with
    | name :: c :: ps =>
      match deviceOfName name, natOfChars c with
      | some d, some cn => if ps.length ≤ 12 && ps.all fun w => (natOfChars w).isSome then
          some (.device d cn (ps.filterMap natOfChars)) else none
      | _, _ => none
    | _ => none
  else if k == "privacy".toList then
    match rest.map natOfChars with
    | [some x, some y, some z] => some (.privacy x y z)
    | _ => none
  else if k == "protocol".toList then
    match rest.map natOfChars with
    | some ch :: ts =>
      if ts.all Option.isSome && ts.length % 3 = 0 then some (.protocol ch (triplesOf (ts.filterMap id)))
      else none
    | _ => none
  else if k == "sends".toList || k == "asks".toList then
    match rest.map natOfChars with
    | some c :: ns =>
      if ns.all Option.isSome then
        some (if k == "sends".toList then .sends c (ns.filterMap id) else .asks c (ns.filterMap id))
      else none
    | _ => none
  else if k == "faults".toList then
    match rest.map natOfChars with
    | [some n] => some (.faults n none)
    | [some n, some p] => some (.faults n (some p))
    | _ => none
  else if k == "session".toList then
    match rest.map natOfChars with
    | some ch :: some q :: some side :: ts =>
      if side ≤ 1 && ts.all Option.isSome && ts.length % 4 = 0 && dirsOk (ts.filterMap id) then
        some (.session ch q (side == 1) (quadsOf (ts.filterMap id)))
      else none
    | _ => none
  else if k == "guess".toList then
    match rest.map natOfChars with
    | [some x, some y, some z, some w] => some (.guess x y z w)
    | _ => none
  else if k == "ends".toList then
    match rest.map natOfChars with
    | [some x, some y, some z, some w] => some (.ends x y z w)
    | _ => none
  else none

/-- A declaration from the words after `declare`. -/
def declOfWords : List (List Char) → Option DeclLine
  | [k, a] =>
      match natOfChars a with
      | some n =>
          if k == "consttime".toList then some (.constTime n)
          else if k == "row".toList then some (.row n)
          else if k == "terminates".toList then some (.terminates n)
          else if k == "devicebase".toList then some (.deviceBase n)
          else if k == "os".toList then some (.os n)
          else if k == "confined".toList then some (.row (16 * n))
          else if k == "isolated".toList then some (.row (16 * n + 1))
          else if k == "partitioned".toList then some (.row (16 * n + 2))
          else if k == "bounded".toList then some (.row (16 * n + 4))
          else declList k [a]
      | none => declList k [a]
  | [k, a, b] =>
      match natOfChars a, natOfChars b with
      | some x, some y =>
          if k == "budget".toList then some (.budget x y)
          else if k == "memlimit".toList then some (.memLimit x y)
          else if k == "holdlimit".toList then some (.holdLimit x y)
          else if k == "outside".toList then some (.outside x y)
          else if k == "domain".toList then some (.domain x y)
          else if k == "release".toList then some (.release x y)
          else if k == "level".toList then some (.level x y)
          else if k == "expected".toList then some (.expected x y)
          else if k == "share".toList then some (.share x y)
          else if k == "label".toList then some (.label x y)
          else if k == "durable".toList then some (.durable x y)
          else if k == "switch".toList then some (.switch x y)
          else if k == "entry".toList then some (.entry x y)
          else declList k [a, b]
      | _, _ => declList k [a, b]
  | [k] => if k == "deterministic".toList then some .deterministic
      else if k == "reliable".toList then some (.row 3)
      else if k == "dataindependent".toList then some (.row 5)
      else if k == "reliablecompute".toList then some (.row 7)
      else if k == "nocrash".toList then some (.row 8)
      else if k == "multicopy".toList then some (.row 9)
      else if k == "specbarrier".toList then some (.row 10)
      else declList k []
  | k :: rest => declList k rest
  | [] => none

/-- The text without its comments, its character literals and the contents of its string literals, read in
    mode `m` (`0` code, `1` a line comment `//` up to its newline, `2` a string literal with its `\"` escapes, `k + 3` a block comment
    `/* … */` nested `k + 1` deep): each becomes a space, so no word in a comment or a string is read. -/
def stripText : Nat → List Char → List Char
  | _, [] => []
  | 0, '/' :: '/' :: r => ' ' :: stripText 1 r
  | 0, '/' :: '*' :: r => ' ' :: stripText 3 r
  | 0, '\'' :: '\\' :: _ :: '\'' :: r => ' ' :: stripText 0 r
  | 0, '\'' :: _ :: '\'' :: r => ' ' :: stripText 0 r
  | 0, '"' :: r => ' ' :: stripText 2 r
  | 0, c :: r => c :: stripText 0 r
  | 1, '\n' :: r => '\n' :: stripText 0 r
  | 1, _ :: r => stripText 1 r
  | 2, '\\' :: _ :: r => stripText 2 r
  | 2, '"' :: r => ' ' :: stripText 0 r
  | 2, _ :: r => stripText 2 r
  | n + 3, '*' :: '/' :: r => ' ' :: stripText (if n = 0 then 0 else n + 2) r
  | n + 3, '/' :: '*' :: r => stripText (n + 4) r
  | n + 3, '\n' :: r => '\n' :: stripText (n + 3) r
  | n + 3, _ :: r => stripText (n + 3) r

/-- `stripText` with refusal: `none` where the text is lexically ill-formed (an unterminated string or
    block comment, a raw newline in a string, an invalid escape or character literal), and otherwise
    `some` of exactly the text `stripText` strips it to. A character literal is one printable ASCII
    character other than `'` and `\`, or an escape (`\'`, `\\`, `\n`, `\t`, `\r`, `\0`); a string escape
    is `\"`, `\\`, `\n`, `\t`, `\r` or `\0`. -/
def stripText? : Nat → List Char → Option (List Char)
  | 0, [] => some []
  | 1, [] => some []
  | 2, [] => none
  | _ + 3, [] => none
  | 0, '/' :: '/' :: r => do let r' ← stripText? 1 r; return ' ' :: r'
  | 0, '/' :: '*' :: r => do let r' ← stripText? 3 r; return ' ' :: r'
  | 0, '\'' :: '\\' :: c :: '\'' :: r =>
      if c == '\'' || c == '\\' || c == 'n' || c == 't' || c == 'r' || c == '0' then
        do let r' ← stripText? 0 r; return ' ' :: r'
      else none
  | 0, '\'' :: '\\' :: _ :: _ :: _ => none
  | 0, '\'' :: '\\' :: _ => none
  | 0, '\'' :: c :: '\'' :: r =>
      if 32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '\'' ∧ c ≠ '\\' then
        do let r' ← stripText? 0 r; return ' ' :: r'
      else none
  | 0, '\'' :: _ :: _ => none
  | 0, '\'' :: _ => none
  | 0, '"' :: r => do let r' ← stripText? 2 r; return ' ' :: r'
  | 0, c :: r => do let r' ← stripText? 0 r; return c :: r'
  | 1, '\n' :: r => do let r' ← stripText? 0 r; return '\n' :: r'
  | 1, _ :: r => stripText? 1 r
  | 2, '\\' :: c :: r =>
      if c == '"' || c == '\\' || c == 'n' || c == 't' || c == 'r' || c == '0' then stripText? 2 r
      else none
  | 2, '\\' :: _ => none
  | 2, '"' :: r => do let r' ← stripText? 0 r; return ' ' :: r'
  | 2, '\n' :: _ => none
  | 2, _ :: r => stripText? 2 r
  | n + 3, '*' :: '/' :: r =>
      do let r' ← stripText? (if n = 0 then 0 else n + 2) r; return ' ' :: r'
  | n + 3, '/' :: '*' :: r => stripText? (n + 4) r
  | n + 3, '\n' :: r => do let r' ← stripText? (n + 3) r; return '\n' :: r'
  | n + 3, _ :: r => stripText? (n + 3) r

/-- The words of a line. -/
def wordsOf (line : List Char) : List (List Char) :=
  splitChars (fun ch => ch == ' ' || ch == '\t' || ch == '\r') line

/-- The line is empty or a `declare` line: it belongs to the header. -/
def headerLine (line : List Char) : Bool :=
  match wordsOf line with
  | w :: _ => w == "declare".toList
  | [] => true

/-- The letters of the first word of the line begin with `declare` in any case, whatever else it holds (a
    mistyped declaration, or one whose words a character other than a space or a tab joins, as a non-breaking
    space), or its first seven characters each are a character outside ASCII or the letter of `declare` there
    in any case (a look-alike letter, as a Cyrillic `е`). -/
def declareLine (line : List Char) : Bool := match wordsOf line with
  | w :: _ => "declare".toList.isPrefixOf ((w.filter Char.isAlpha).map Char.toLower) ||
      (decide (7 ≤ w.length) && ((w.take 7).zip "declare".toList).all fun (a, b) => decide (127 < a.toNat) || a.toLower == b)
  | [] => false

/-- The header of a text: its first lines up to the first line that is neither empty nor a `declare` line,
    read without comments or literals (a comment before or between the declarations ends nothing, and a
    declaration inside a comment is none). -/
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

/-- The entries a program text declares (`declare entry C L`): each context with the line its code begins at. -/
def entriesOfText (text : String) : List (Nat × Nat) :=
  (declLines text).filterMap fun d => match d with | .entry c l => some (c, l) | _ => none

/-- The label a program text declares for the answers to question `q` (`declare label Q N`), or zero. -/
def labelOfText (text : String) (q : Nat) : Nat :=
  (declLines text).foldl (fun n d => match d with | .label q' m => if q' = q then m else n | _ => n) 0

/-- The declarations a program text makes, as the guarantees read them. -/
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
  outside := fun c => (declLines text).any fun d => match d with | .outside c' _ => c' == c | _ => false
  clearance := fun c => (declLines text).foldl
    (fun n d => match d with | .outside c' m => if c' = c then m else n | _ => n) 0
  release := fun c ch => (declLines text).any fun d => match d with
    | .release c' ch' => c' == c && ch' == ch
    | _ => false
  level := fun dom => (declLines text).foldl
    (fun n d => match d with | .level d' m => if d' = dom then m else n | _ => n) 0
  deterministic := (declLines text).any fun d => match d with
    | .deterministic => true
    | _ => false
  random := fun q => (declLines text).foldl
    (fun o d => match d with | .random q' ws => if q' = q then ws else o | _ => o) []
  ends := (declLines text).filterMap fun d => match d with
    | .ends c n p r => some (c, n, p, r)
    | _ => none
  terminates := fun c => (declLines text).any fun d => match d with
    | .terminates c' => c' == c
    | _ => false
  expected := fun c => (declLines text).foldl
    (fun o d => match d with | .expected c' b => if c' = c then some b else o | _ => o) none
  privacy := fun q => (declLines text).foldl
    (fun o d => match d with | .privacy q' p r => if q' = q then some (p, r) else o | _ => o) none
  guess := fun q => (declLines text).foldl
    (fun o d => match d with | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none
  protocol := fun ch => (declLines text).foldl
    (fun o d => match d with | .protocol ch' ts => if ch' = ch then some ts else o | _ => o) none
  share := fun dom => (declLines text).foldl
    (fun o d => match d with | .share d' n => if d' = dom then some n else o | _ => o) none
  reach := fun c =>
    let ls := declLines text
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

/-- The domain every context of a program text starts in. -/
def domainsOfText (text : String) (c : Ctx) : Domain :=
  (declLines text).foldl (fun n d => match d with | .domain c' m => if c' = c then m else n | _ => n) 0

/-- The constants of a declared device, in the order of the declaration. -/
def paramsOf (ns : List Nat) : Gabbro.Core.LibAB.DeviceParams :=
  { qbase := ns.getD 0 0, stride := ns.getD 1 1, bit := ns.getD 2 0, dom := ns.getD 3 0, purpose := ns.getD 4 0,
    point := ns.getD 5 0, size := ns.getD 6 0, width := ns.getD 7 0, normalDom := ns.getD 8 0,
    secureDom := ns.getD 9 1, period := ns.getD 10 1, digest := ns.getD 11 0 }

/-- The devices a program text declares, each with the context that runs it and its constants, with every
    misconfiguration corrected: the constants of each device are normalised (`DeviceParams.normalize`), and
    of two devices declared for one context (which `DeclsWellFormed` refuses) only the first is placed. -/
def devicesOfText (text : String) : List (Gabbro.Core.LibAB.Device × Ctx × Gabbro.Core.LibAB.DeviceParams) :=
  ((declLines text).filterMap fun d => match d with
    | .device dv c ps => some (dv, c, (paramsOf ps).normalize)
    | _ => none).foldl (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) []

/-- The address the code of the declared devices starts at (by default far above any program). -/
def deviceBaseOfText (text : String) : Nat :=
  (declLines text).foldl (fun b d => match d with | .deviceBase n => n | _ => b) (2 ^ 40)

/-- The host contract of the catalogue a program text selects (`declare os N`; by default the first). -/
def osOfText (text : String) : Nat :=
  (declLines text).foldl (fun b d => match d with | .os n => n | _ => b) 0

/-- The rows of the catalogue a program text selects. -/
def rowsOfText (text : String) : List Nat :=
  (declLines text).filterMap fun d => match d with
    | .row i => some i
    | .constTime n => some (16 * n + 6)
    | _ => none

end Gabbro.Core.Ref
