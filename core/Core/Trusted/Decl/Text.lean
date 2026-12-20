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
    declare pagebound N            the program selects the row bounding the page size by 2 ^ N words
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
  line that is neither empty nor a `declare` line; a later declare-like line (`declareLine` in
  `Decl.TextWords`) or a `declare` line of no listed form makes the declarations ill formed
  (`DeclsWellFormed` in `Decl.WellFormed`), which the goal requires, so no declaration is silently
  ignored. A digit replacing a letter inside the first word (which then reads without it, as `dec1are`
  reads `decare`) is not caught that way, but a digit merely inserted (`decl1are` still reads `declare`)
  is; a comment cutting the word in two is not caught either: such a line ends the header and is read as
  code, and whatever it was meant to declare is absent.
  without it, as `dec1are` reads `decare`) is not caught that way, but a digit merely inserted
  (`decl1are` still reads `declare`) is; a comment cutting the word in two is not caught either: such a
  line ends the header and is read as code, and whatever it was meant to declare is absent. A protocol, sends,
  asks or session line with no entries declares the empty list (no transitions, channels, questions or
  steps); it counts as declared, not as missing.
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
          else if k == "confined".toList then some (.row (32 * n))
          else if k == "isolated".toList then some (.row (32 * n + 1))
          else if k == "partitioned".toList then some (.row (32 * n + 2))
          else if k == "bounded".toList then some (.row (32 * n + 4))
          else if k == "pagebound".toList then some (.row (32 * n + 16))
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

end Gabbro.Core.Ref
