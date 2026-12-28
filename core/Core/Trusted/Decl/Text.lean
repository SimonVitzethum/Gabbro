module

public import Core.Trusted.Decl
public import Core.Trusted.Platform.Devices

/-
  The declarations of a program, read from its text by the trusted base itself. A declaration is a line
  whose first word is `declare`; words are separated by spaces/tabs, numbers decimal. Each `declare …`
  form selects its catalogue row where the gloss in `Decl.TextWords` (`rowsOfText`) says so
  (`consttime n` → row `32 * n + 6`); `declOfWords` below only parses each line into a `DeclLine`.
  Words with numbers: consttime, row, terminates, devicebase, os, confined, isolated, partitioned, bounded, pagebound;
  budget, memlimit, holdlimit, outside, domain, release, reveal, level, expected, share, label, durable, switch, entry;
  uniform (`uniform q n`: question `q` draws below `n`, each value alike); recover, random, device, privacy, protocol,
  sends, asks, items, faults, session, guess, ends, channel. Words alone: deterministic, openfrequency, opentiming, and
  the rows reliable, dataindependent, reliablecompute, nocrash, multicopy, specbarrier. Every other row is selected by
  its number, `row n`. -/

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
  /-- `declare entry C L N`: the contexts from `C` to `C + N`, `N` one where it is left out, begin at line `L`. -/
  | entry (c line : Nat) (n : Nat := 1)
  /-- `declare isolated n`: domain `n` is isolated in time; `rowsOfText` selects rows `32 * n + 1`,
      `32 * n + 2` and `14`. -/
  | isolated (n : Nat)
  | reveal (c : Ctx) (n : Nat)
  /-- `declare channel n p l`: what is sent with number `n` is meant for party `p`, at level `l`. -/
  | channel (n : Nat) (p : Ctx) (l : Nat)
  /-- `declare opentiming`: what the processor itself does with operands may tell something about labelled values by the
      time it takes; `declare openfrequency`: by the clock frequency only. -/
  | opens (timing : Bool)
  /-- `declare items q`: no answer to question `q` replaces an earlier one. -/
  | items (q : Nat)
  /-- `declare endless c`: context `c` may run for ever; every other one ends in each fair run. -/
  | endless (c : Ctx)
/-- The contexts a declaration names, each with whether what it says of the first context of a family holds for every
    one: a family has no outside party, device or channel, and no declared bound on ending, which counts one run. -/
def DeclLine.names : DeclLine → List (Ctx × Bool)
  | .domain c _ | .expected c _ | .sends c _ | .asks c _ | .entry c .. | .reveal c _ | .release c _ | .terminates c
    | .endless c => [(c, true)]
  | .outside c _ | .device _ c _ | .channel _ c _ | .ends c .. => [(c, false)]
  | _ => []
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
/-- The device class a name in a declaration denotes (a vendor-named kind denotes its customary class). -/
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
  else if k == "channel".toList then
    match rest.map natOfChars with
    | [some n, some p, some l] => some (.channel n p l)
    | _ => none
  else if k == "entry".toList then
    match rest.map natOfChars with
    | [some c, some l, some n] => some (.entry c l n)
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
          else if k == "items".toList then some (.items n)
          else if k == "terminates".toList then some (.terminates n)
          else if k == "endless".toList then some (.endless n)
          else if k == "devicebase".toList then some (.deviceBase n)
          else if k == "os".toList then some (.os n)
          else if k == "confined".toList then some (.row (32 * n))
          else if k == "isolated".toList then some (.isolated n)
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
          else if k == "reveal".toList then some (.reveal x y)
          else if k == "expected".toList then some (.expected x y)
          else if k == "share".toList then some (.share x y)
          else if k == "label".toList then some (.label x y)
          else if k == "durable".toList then some (.durable x y)
          else if k == "switch".toList then some (.switch x y)
          else if k == "entry".toList then some (.entry x y)
          else if k == "uniform".toList then some (.random x (List.replicate y 1))
          else declList k [a, b]
      | _, _ => declList k [a, b]
  | [k] => if k == "deterministic".toList then some .deterministic
      else if k == "openfrequency".toList then some (.opens false)
      else if k == "opentiming".toList then some (.opens true)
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
