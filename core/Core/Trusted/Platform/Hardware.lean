module

public import Core.Trusted.Instr
public import Mathlib.Data.Nat.Pairing

/-
  What the hardware and the host contribute. The rows here are the hardware assumptions a program selects; the
  further named assumptions of the platform and the host (no undeclared bus master, an intact
  image, faults that miss the runtime's bookkeeping, the persistence domain, the host contract) are listed in
  the header of `Goal.Legs`, the one list of named assumptions. A hardware choice `Hw`
  fixes the durations of the instructions, which outside parties the hardware confines to the cells they hold
  (an IOMMU or the host's memory protection) and the hash function. Fairness of hardware and host is a field
  (`Hw.fair` with its bound `Hw.fairBound`, row 19): it is a property of a run (`FairRun`, and
  `BoundedFairRun` with the bound), and the field is the named assumption, no semantics of a step: every
  accepted text selects the row, so the platform owes that real runs are fair (with that bound). The
  random source's freshness (row 17, `Hw.freshRandom`) and the
  platform keeping the image and the runtime's bookkeeping intact (row 18, `Hw.imageIntact`) are fields too,
  selected like every row; the probabilistic legs name the field in their premises
  (`ValidF`/`BlindF` under `hw.freshRandom`, `os.freshRandom` on S), so freshness is never a silent
  premise of a leg or of the goal. A row of the
  catalogue is a named property of hardware choices; a program selects rows, and the goal assumes the
  selected rows of the one fixed catalogue `catalogue` defined here, with the named assumptions of `Goal.Legs`. The
  model of the language selects
  rows; it never writes one, and no goal theorem chooses its own catalogue.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- What an instruction shows the hardware before it executes: its address, the values of the registers, the
    memory address it accesses (zero when none) and the bases of the cells it names by handle. -/
structure View where
  pc : Nat
  reg : Reg → Nat
  addr : Nat
  bases : List Nat

/-- What an executed instruction shows the timing state: its address, the address it continues at (the
    outcome of a branch), the memory address it accesses (zero when none) and the registers before and after. -/
structure Touch where
  pc : Nat
  next : Nat
  addr : Nat
  before : Reg → Nat
  after : Reg → Nat
  /-- The bases of the cells the instruction names by handle. -/
  bases : List Nat
  /-- The payload of the answer the instruction takes (zero for every other instruction): the host's work on
      an input may follow its value. -/
  taken : Nat

/-- A choice of the hardware and the host for a whole run: the microarchitectural state is a number per
    timing cell, and domains with the same cell share it while domains with different cells are partitioned. -/
structure Hw where
  /-- The duration of an instruction, given the state of the timing cell of the acting domain and what the
      instruction shows before it executes. -/
  dur : Instr → Nat → View → Nat
  /-- The timing cell of each domain. -/
  timingCell : Nat → Nat
  /-- How an instruction changes the state of the timing cell of its domain, given what it shows: caches,
      predictors and buffers may remember addresses, branch outcomes and values. -/
  touch : Nat → Instr → Touch → Nat
  /-- The time a clock of a domain that is not time-partitioned shows after the program's steps so far,
      each given by its context and duration: other software and the program's own contexts all delay it. -/
  wall : List (Nat × Nat) → Nat
  /-- The domains that are time-partitioned: their clock shows their own elapsed time, and no other domain
      delays them, so a context of such a domain reads and sees times that depend on its own durations only;
      an outside party instead times an arrival by the wall clock, so its waiting on that domain shows. -/
  isolated : Nat → Bool
  /-- The hash function the hardware computes (`hash` instruction). -/
  hash : Nat → Nat → Nat
  /-- The outside parties the hardware confines to the cells they hold. -/
  confined : Ctx → Bool
  /-- The memory may change a word by itself (radiation, row hammering, wear). -/
  faults : Bool
  /-- Registers and execution units may change a value by themselves (a flipped bit in a register or in the result of an
  instruction). -/
  cpuFaults : Bool
  /-- The hardware or the host may stop the machine (a power loss, a reset, the host ending the program);
      the scheduler and the outside never can. -/
  crashes : Bool
  /-- A write becomes visible to every other context at once (multi-copy atomicity; x86 and Arm v8 for
      normal memory are; RISC-V's base model is not multi-copy atomic, its TSO is an optional extension). -/
  mca : Bool
  /-- The timing cells the outside shares (other software on the same core or cache): it may change their
      state at any time. -/
  outsideTouches : Nat → Bool
  /-- Where it holds, a fence stops transient execution along the path it lies on and ends the context's own
      bypass of its older stores: the target table emits a speculation barrier with every fence. -/
  specBarrier : Bool
  /-- A load may run transiently past the context's own newer stores to the same word and see the value one of
      them overwrote (speculative store bypass), across a crash, until a fence of the context where fences are
      speculation barriers; hardware with the bypass switched off does not. -/
  storeBypass : Bool := true
  /-- A transient load may take a value the buffers of the core still hold from any context's update (every
      class, including MSBDS, MFBDS, MLPDS, TAA, GDS, CacheOut/L1DES, SRBDS/CrossTalk, L1TF/Foreshadow and
      Zenbleed), across a crash, and the word memory holds at any address; no fence ends it. -/
  bufferSampling : Bool := true
  /-- Speculation follows the code: a transient run starts where its context stands and is sent elsewhere only
      by mispredicting the direction of a conditional branch, or straight on past a jump. -/
  specFollowsCode : Bool := false
  /-- The keyed hash the hardware computes (`mac` instruction) of a key word and a data word. -/
  mac : Nat → Nat → Nat := fun _ _ => 0
  /-- The key store of the hardware: the key of the key cell at each base and generation, generated by the
      hardware at the cell's creation and held outside memory, so no program writes it and no access reads it;
      a crash loses every key. -/
  keyOf : Nat → Nat → Nat := fun _ _ => 0
  /-- The host takes a send in time and footprint independent of its payload (the host contract states a
      blind path, `S.SysIO.blind`); a program's rows tie it to its contract (`Goal.CodeModel.rowsHold`). -/
  blindHost : Bool := false
  /-- The words of a page: an IOMMU and a host's memory protection map whole pages, so a party confined to a
      cell reaches every word of the pages its extent touches. -/
  pageWords : Nat := 512
  /-- A device's write is visible to the processors at once, as a store is, and its completion makes it
      visible to every processor (coherent DMA, row 13); on a platform without it, a device's writes are
      queued (a posted-write queue, no per-processor cache is modelled) and reach memory when the
      interconnect drains them. The default is the unselected case, like every row's: an unlabelled
      hardware choice selects no row. -/
  dmaCoherent : Bool := false
  /-- Revoking a confined party's window (unmapping it) completes the invalidation of every device translation
      cache (as PCIe ATS keeps one) and drains the writes translated before, before any later access
      (row 21). The step itself records the stale translations per holding context in `State.devCache`;
      this row then forbids writing through them (and B's executions require the flush at the revocation).
      The default is the unselected case. -/
  iommuFlushOnRevoke : Bool := false
  /-- Eight aligned bytes persist atomically on power failure (ADR/eADR): a crash never tears a word
      between its old and new durable contents (row 11). The default is the unselected case. -/
  persistAtomic8 : Bool := false
  /-- The most instructions one transient run may execute (its window). Its summed hardware duration
      charges the timeline and observation time, never a declared budget or hold limit. -/
  specWindow : Nat := 0
  /-- The source that answers a declared random question answers each ask at most once, with a fresh draw
      independent of every earlier draw and of everything the outside chooses (row 17, `freshRandom`).
      The declared weights are the semantics of the `random` question, not of the device: sampling at
      them is the language form's draw (`expOfF` on A, `probBF` on B, `probSF` on S), which replaces
      the answer's payload only under this row. Without it the payload is the adversary's, as for
      every other answer, and the probabilistic legs quantify over every adversary valid under the
      field's policy (raw picks are machine steps; payloads arbitrary words), replaying and
      correlated sources included. The catalogue predicate of kind 17 is this field itself: at most
      once is the legs' gated `OncePerAskF` premise where the field is set (on S the structural
      `OnceS` (always, and implied by `ValidSF`)), not a further checkable restriction of the field. -/
  freshRandom : Bool := false
  /-- The platform keeps the program's image and the runtime's bookkeeping (which cells exist, which
      handles and locks are held, the return addresses) intact: no fault of memory and no party outside
      overwrites them (row 18, `imageIntact`); without it they may be overwritten like any data word. -/
  imageIntact : Bool := false
  /-- The platform owes fair runs (row 19, `fair`): this field is the named assumption and no semantics
      of a step reads it; every accepted text selects the row (`GabbroGoal`), so real runs are fair: a
      context enabled again and again also acts again and again (`FairRun`), and bounded fair (a context
      enabled at every step of a stretch acts within the stretch's bound), and on S the host's scheduler
      is fair likewise (`Os.fairSched` with `Os.fairBound`). The progress legs quantify over fair runs
      and the shares legs over runs fair with every positive bound (`BoundedFairRun k` for all `k > 0`);
      no leg takes this field's bound below as its bound -- the legs are stronger than the named
      assumption's bound. The field names the platform's duty that the runs it produces are such runs,
      never a scheduler's semantics. -/
  fair : Bool := false
  /-- The bound of the fair scheduler row 19 names as the platform's assumption: `0` names no bound,
      so row 19 holds only with a positive bound. No leg uses this field's value as its bound (the
      shares legs quantify over every `k > 0`); it is the named content of the assumption, not a
      premise value of any leg. -/
  fairBound : Nat := 0
  /-- The links into this program are authentic (row 20, `authenticLink`): no message is forged on a
      question a link feeds to this program at the context the wire names, linked messages arrive in
      the order sent, exactly once and uncorrupted; without it the environment may delay, reorder,
      duplicate, discard and corrupt linked messages in flight (`Runs.Compose`). -/
  authenticLink : Bool := false
  /-- No signal, handler or outside stop runs in a context of the program (row 22, `noSignals`): the
      host stops no single context of the program and lets no handler run in one, so an outside
      `preempt` step (the outside stopping a single context between two of its instructions) occurs
      only when this field is `false`; the language has no handler-entry form, so the absence of
      handler entry and of the outside stop is this row, named in the text. That a host stops a
      single thread without this row, without giving the outside party its handles, is open work
      of the model (PERFECT-MODEL), not an assumption here. -/
  noSignals : Bool := false
  /-- No party outside the declarations reads or writes the program's memory or registers (row 24,
      `noUndeclaredAccess`): no privileged software below the program (a hypervisor without
      confidential computing, system-management or secure-monitor firmware, a management engine),
      no tracer, debugger or profiler (ptrace, /proc, perf, a core dump) reaches a word or a
      register of the program; only when this field is `false` may an `undeclared` step read or
      write any word or set any register, the instruction pointer included. Every accepted text
      selects all four rows 24 to 27, so on S an undeclared party cannot occur, and
      `S.OutsideKeeps` filters no run the goal speaks of: the protection is the row through
      `hwOkS` together with the step guard, never the filtering of `OutsideKeeps`. -/
  noUndeclaredAccess : Bool := true
  /-- The program's mapping stays resident and private (row 25, `residentPrivate`): no copy of its
      pages leaves memory (no swap or compression, no hibernation or snapshot image, no host
      remap, merging or aliasing); only when this field is `false` may a `copyOut` step place a
      copy of a word where an observer can read it. -/
  residentPrivate : Bool := true
  /-- No party observes the program physically beyond what the machines show (row 26,
      `noPhysicalObservation`): no power, electromagnetic or bus measurement and no remanence
      after a power loss observes a word; only when this field is `false` may a `physObs` step
      observe any word at observer level zero. -/
  noPhysicalObservation : Bool := true
  /-- No snapshot restore, rollback, fork or duplicate of the running state (row 27, `noRestore`):
      only when this field is `false` may a `restore` step set the whole state, key and nonce
      bookkeeping included, back to an earlier state of the run. -/
  noRestore : Bool := true

/-- The cryptographic hardness the goal assumes of the hardware's hash functions and key store, as a
    predicate on the hardware choice: the keyed hash reveals nothing of its data to one who lacks the key
    (perfect secrecy form: every output is reachable for every datum under some key), and a known datum
    with its value determines neither the key nor the value at any other datum under that key (some other
    issued key agrees on the datum and differs on the other); and distinct key cells hold distinct keys.
    No clause claims injectivity of the unkeyed or the keyed hash: a register holds a word modulo `2 ^ 64`,
    so two distinct data whose hashes differ only above the truncation collide in every register, and a
    realising hash or mac need only be collision resistant at its uses, never injective over unbounded
    words. A digest through a register therefore fixes nothing by itself; a unit that installs only what
    hashes to a fused digest carries the collision as a possible event that only a declared probabilistic
    bound excludes, which no clause of `CryptoOk` states. The quantifiers range over all (base,
    generation) pairs, not only over pairs a key cell is created at: an idealisation over the key store's
    issued keys. The key-uniqueness clause is used by the hygiene counting per (base, generation); the mac
    secrecy clauses state the assumption for the mac's nonce-free use, whose single use per key hygiene
    enforces. -/
def Hw.CryptoOk (h : Hw) : Prop :=
  (∀ d₁ d₂ b g, ∃ b' g', h.mac (h.keyOf b' g') d₁ = h.mac (h.keyOf b g) d₂) ∧
    (∀ b g d, ∃ b' g', h.keyOf b' g' ≠ h.keyOf b g ∧
      h.mac (h.keyOf b' g') d = h.mac (h.keyOf b g) d) ∧
    (∀ b g b' g', h.keyOf b g = h.keyOf b' g' → b = b' ∧ g = g') ∧
    (∀ b g d d', d ≠ d' → ∃ b'' g'',
      h.mac (h.keyOf b'' g'') d = h.mac (h.keyOf b g) d ∧
      h.mac (h.keyOf b'' g'') d' ≠ h.mac (h.keyOf b g) d')

/-- The platform assumptions beyond `CryptoOk`: a page is a power of two words of exponent at most `63`
    (one page lies in the address space), every instruction takes
    positive time, and the unshared clock starts at zero and advances by every appended duration.
    Coherent DMA (row 13, `Hw.dmaCoherent`), a flush of every device translation cache at a revocation
    (row 21, `Hw.iommuFlushOnRevoke`) and eight aligned bytes persisting atomically (row 11,
    `Hw.persistAtomic8`) are catalogue rows a text selects, never premises of `PlatformOk`: without
    row 13 a device write is visible only at its drain, without row 21 a device may still write
    through the translation it cached before a revocation until a flush step empties that cache, and
    without row 11 a crash may tear a word between its old and new durable contents. Beyond any
    predicate on `Hw` the platform also owes what the legs' header lists (the host's behaviour, no
    undeclared bus master, no physical observation): timing-partition rows hold only
    where the memory controller, DRAM banks and interconnect are time-partitioned too (a timing flush only
    where shared timing state is partitioned or held still), a wrap reveals neither key (no field or clause
    of `CryptoOk` carries it), and cache lines are 64 bytes. The random source's draw replacement in the
    probabilistic legs (`expOfF`/`probBF`/`probSF`, with premises `ValidF`/`BlindF` over the same
    histories) is fresh and independent only under row 17 (`freshRandom`), the image and bookkeeping intact only under
    row 18 (`imageIntact`), and fairness with its bound only under row 19 (`fair`, `fairBound`).
    `CryptoOk` idealises over unbounded
    words and claims no injectivity over register-truncated outputs; a realising hash and mac must be
    collision-resistant and unforgeable at their uses. -/
def Hw.PlatformOk (h : Hw) : Prop :=
  h.CryptoOk ∧ (∃ k, k ≤ 63 ∧ h.pageWords = 2 ^ k) ∧ (∀ ins w v, 0 < h.dur ins w v) ∧
    h.wall [] = 0 ∧ (∀ tl x, h.wall tl + x.2 ≤ h.wall (tl ++ [x]))

/-- The trivial hardware choice: no duration, no timing state, nothing isolated or confined, no faults
    or crashes, the outside touching every timing cell. -/
def hwZero : Hw where
  dur := fun _ _ _ => 0
  timingCell := fun _ => 0
  touch := fun _ _ _ => 0
  wall := fun _ => 0
  isolated := fun _ => false
  hash := fun _ b => b
  confined := fun _ => false
  faults := false
  cpuFaults := false
  crashes := false
  mca := false
  outsideTouches := fun _ => true
  specBarrier := false

/-- A row of the catalogue: a named property of hardware choices. -/
structure Row where
  name : String
  holds : Hw → Prop

/-- The word `l` lies on a page that the extent of `size` words at `base` touches, on hardware `h` with
    its page size in words. -/
def OnPages (h : Hw) (base size l : Nat) : Prop :=
  base / h.pageWords * h.pageWords ≤ l ∧ l < (base + size + h.pageWords - 1) / h.pageWords * h.pageWords

/-- The words an allocation clears, read from the view, on hardware with `pw` words per page (zero for every other
    instruction). -/
def allocWords (pw : Nat) (ins : Instr) (v : View) : Nat := match ins with
  | .alloc _ sz .. => v.reg sz
  | .allocS _ _ sz .. => v.reg sz
  | .allocP _ _ pages .. => v.reg pages * pw
  | _ => 0

/-- Exactly the row kinds that have a catalogue row: 0 to 22 and 24 to 27. Kind 23 and kinds
28 to 31 have no row yet and are refused by `DeclsWellFormed` (which requires the kind of every
selected row to lie in this list). -/
def rowKinds : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27]

/-- The one catalogue of rows. Row `i` is read as `i = 32 * arg + kind`: kind 0 confines the outside
    party `arg` to the pages of the cells it holds (an IOMMU or the host's memory protection, which map whole
    pages, `OnPages`), until the program revokes the cell (the unmapping and the invalidation of the
translation
    cache of a device (as PCIe ATS keeps one) is model state: after a revocation the device may still
    write through the translation it cached until a flush step empties the cache, unless row 21
    (`iommuFlush`) holds, which guarantees the flush at the revocation, as stock VFIO does not);
    kind 1 makes the clock of domain `arg` show its own elapsed time; kind 2 gives domain `arg` a timing cell
    that no other domain and not the outside uses (rows 1 and 2 hold only of hardware whose shared memory
    controller, DRAM banks and interconnect are partitioned in time too, as row 14 names); kind 3 is reliable memory
    under a named defence (error correction, refresh
    against row hammering): memory holds what was written; kind 4 bounds the duration of every instruction by
    `arg`, that of an allocation by `arg` per word it clears (a worst-case execution time; an erasure, a
    persist or a revocation of a large cell acts on all of it, so the row holds only of hardware that does
    that within `arg` too, and a send or a take only with a host of bounded latency; a bound of zero would describe only
    hardware whose instructions take no
    time, which no processor is, so it holds of no hardware); kind 5 is timing independent of values (data-independent
    timing
    with store bypass, predictive store forwarding and value-following prefetch switched off, at a frequency
    that does not follow the data: a fixed clock, so no power-dependent frequency scaling shows a Hamming
    weight): durations and the timing
    state depend on instruction and memory addresses, the cells an instruction names and branch outcomes
    only, never on the values of registers, except for division and remainder, which no processor's mode makes
    data-independent, an unkeyed hash, whose operands every processor may let its time follow, a send to and a
    take from a host whose path is not blind (`Hw.blindHost`; to a blind host only the payload of a send is
    exempt, every other register may still show in its time), and allocation, whose clearing takes time by its
    size (the row leaves the time of each of these free to follow every register: a program under the row holds
    no secret in a register at such an instruction that it must keep from the timing); where the
    core samples its buffers the timing state may still show values; kind 6 makes
    every constant-time comparison take exactly `arg`, never zero; kind 7 is reliable registers and execution units
    under
    a named defence (lockstep cores, hardened logic); kind 8 is a machine that never stops by itself
    (uninterrupted power, a host that never ends the program); kind 9 is multi-copy-atomic hardware; kind 10
    is a speculation barrier with every fence (on AMD only where `lfence` is made dispatch-serialising, MSR
    `C001_1029` bit 1, as Linux sets it; no out-of-order RISC-V core has one, so a program that needs the row,
    every program with a key among them, cannot be deployed there); kind 11 is eight aligned
    bytes persisting atomically on power failure (ADR/eADR), selected like every row and required of no
    hardware choice by `PlatformOk` (without it a crash may tear a word); kind 13 is coherent device
    writes (without it a device write is visible only at its drain);
    kind 12 is speculation that follows the code (transient runs start where their context stands and leave
    it only by a mispredicted conditional branch or straight on past a jump, on processors without phantom
    speculation, branch-type confusion or SRSO, and with a host that mitigates its own branch-target and return
    speculation on every entry, IBPB or a safe return, BHI_DIS_S, eIBRS: otherwise another process reads the
    program's pages through the host's speculation); kind 14 is a timing flush (`flushTiming` leaves the timing
    cell in one state, whatever it held and whatever the instruction shows, and takes one duration; what the
    flush does to caches, predictors, TLBs and buffers beyond the timing cell is not part of this row — a
    program that relies on buffered copies being gone needs the speculation rows as well). It holds only of hardware
    whose
    timing cells are state of one core: every state shared between cores (the last-level cache, DRAM row
    buffers, frequency scaling) is partitioned between the domains or held still (row `partitioned`, cache
    colouring, fixed frequency), since no flush of a core resets it; RISC-V, without a standard flush, has no
    such row; kind 15 is hardware on which no context reads another's data transiently from the core: immune to
    every class of such reading, including every buffer-sampling class (MSBDS, MFBDS, MLPDS, TAA, GDS, stale
    MMIO data, CacheOut/L1DES, SRBDS/CrossTalk where a key store or a random source uses the shared staging
    buffer), cache-tag based forwarding (L1TF/Foreshadow), the transient scheduler attacks of AMD (TSA-SQ,
    TSA-L1), register-file leaks (RFDS, Zenbleed), load value injection (LVI), load-address and load-value
    prediction (SLAP, FLOP) and forwarding stale data of another context; kind 16 bounds the page size of the
    hardware by `2 ^ arg` words, which a program that allocates whole pages for an outside party selects so
    that a page allocation of it has room in the address word; kind 17 is a random source that answers each
    ask at most once with a fresh draw independent of every earlier draw and of everything the outside
    chooses (the declared weights are the semantics of the `random` question, not of the device; the
    catalogue predicate is the field `Hw.freshRandom` itself: `expOfF`/`probBF`/`probSF` draw afresh
    only under it, and at most once is the legs' gated premise there); kind 18 is a platform that keeps the image and the
    runtime's bookkeeping intact against faults of memory and every outside party (`Hw.imageIntact`); kind
    19 is fairness of hardware and host (`Hw.fair` with `0 < Hw.fairBound`: the platform owes that real
     runs are fair -- `FairRun`: enabled again and again (at infinitely many steps) implies acts again
     and again; and bounded fair for every positive bound -- `BoundedFairRun k`: enabled at every step
     of a stretch of `k` steps implies acts within it; the legs quantify over every such `k > 0`, the
     field's bound is only the named assumption's positive bound, not a leg's bound; the fields are the
     named assumption, no step reads them); kind 20 is an authentic link (the wire into the program
     forges
     nothing on a fed question at the context the wire names (`SLink.dstOf` on S, `Wire.dst` on
     A and B); delivers in the order sent, exactly once
     and uncorrupted); kind 21 is a flush of every device
    translation cache at a revocation (`iommuFlushOnRevoke`); kind 22 is no signals (`noSignals`:
    the host stops no single context of the program and lets no handler run in one, so no outside
    `preempt` step occurs); kind 24 is no undeclared access (`noUndeclaredAccess`: no party outside
    the declarations — no hypervisor without confidential computing, no system-management or
    secure-monitor firmware, no management engine, no tracer, debugger, profiler or core dump —
    reads or writes the program's memory or registers); kind 25 is resident private memory
    (`residentPrivate`: the mapping stays resident, no copy of its pages leaves memory, no host
    remap, merging or aliasing); kind 26 is no physical observation (`noPhysicalObservation`: no
    power, electromagnetic or bus measurement and no remanence after a power loss observes a word);
    kind 27 is no restore (`noRestore`: no snapshot restore, rollback, fork or duplicate of the
    running state, key and nonce bookkeeping included). Kinds 23 and 28 to 31 are no rows:
    `rowKinds` is exactly 0 to 22 and 24 to 27, and `DeclsWellFormed` refuses a text that
    selects any other kind. -/
def catalogue (i : Nat) : Row :=
  match i % 32 with
  | 0 => ⟨"confined", fun h => h.confined (i / 32) = true ∧ h.pageWords ≠ 0⟩
  | 1 => ⟨"isolated", fun h => h.isolated (i / 32) = true⟩
  | 2 => ⟨"partitioned", fun h => (∀ d, d ≠ i / 32 → h.timingCell d ≠ h.timingCell (i / 32)) ∧
      h.outsideTouches (h.timingCell (i / 32)) = false⟩
  | 3 => ⟨"reliable", fun h => h.faults = false⟩
  | 4 => ⟨"bounded", fun h => 0 < i / 32 ∧ ∀ ins w v, h.dur ins w v ≤ i / 32 * (1 + allocWords h.pageWords ins v)⟩
  | 5 => ⟨"dataIndependent", fun h =>
      ((∀ ins w v v', (∀ o r a b, ins = .arith o r a b → o ≠ .div ∧ o ≠ .mod) →
        (∀ k sz lb kd pu ly ex, ins ≠ .alloc k sz lb kd pu ly ex) → (∀ k st sz lb kd pu ly ex, ins ≠ .allocS k st sz lb
          kd pu ly ex) → (∀ k st pg lb pu, ins ≠ .allocP k st pg lb pu) → (∀ r a b, ins ≠ .hash r a b) →
        (∀ q pl lb ch rel au, ins = .send q pl lb ch rel au → h.blindHost = true ∧ ∀ r, r ≠ pl → v.reg r = v'.reg r) →
        (∀ m q, ins = .take m q → h.blindHost = true ∧ v.reg q = v'.reg q) → v.pc = v'.pc → v.addr = v'.addr →
        v.bases = v'.bases → h.dur ins w v = h.dur ins w v')) ∧
      (h.bufferSampling = false → ∀ ins w t t', (∀ o r a b, ins = .arith o r a b → o ≠ .div ∧ o ≠ .mod) →
        (∀ k sz lb kd pu ly ex, ins ≠ .alloc k sz lb kd pu ly ex) → (∀ k st sz lb kd pu ly ex, ins ≠ .allocS k st sz lb
          kd pu ly ex) → (∀ k st pg lb pu, ins ≠ .allocP k st pg lb pu) → (∀ r a b, ins ≠ .hash r a b) →
        (∀ q pl lb ch rel au, ins = .send q pl lb ch rel au →
          h.blindHost = true ∧ ∀ r, r ≠ pl → t.before r = t'.before r) →
        (∀ m q, ins = .take m q → h.blindHost = true ∧ t.before q = t'.before q) →
        t.pc = t'.pc → t.next = t'.next → t.addr = t'.addr → t.bases = t'.bases → h.touch w ins t = h.touch w ins t') ∧
      h.storeBypass = false⟩
  | 6 => ⟨"compare", fun h => 0 < i / 32 ∧ ∀ r a b w v, h.dur (.ctEq r a b) w v = i / 32⟩
  | 7 => ⟨"reliableCompute", fun h => h.cpuFaults = false⟩
  | 8 => ⟨"noCrash", fun h => h.crashes = false⟩
  | 9 => ⟨"multiCopyAtomic", fun h => h.mca = true⟩
  | 10 => ⟨"speculationBarrier", fun h => h.specBarrier = true⟩
  | 11 => ⟨"persistAtomic", fun h => h.persistAtomic8 = true⟩
  | 12 => ⟨"speculationFollowsCode", fun h => h.specFollowsCode = true⟩
  | 13 => ⟨"dmaCoherent", fun h => h.dmaCoherent = true⟩
  | 14 => ⟨"timingFlush", fun h => (∀ w w' t t', h.touch w .flushTiming t = h.touch w' .flushTiming t') ∧
      ∀ w w' v v', h.dur .flushTiming w v = h.dur .flushTiming w' v'⟩
  | 15 => ⟨"bufferSamplingOff", fun h => h.bufferSampling = false⟩
  | 16 => ⟨"pageBound", fun h => h.pageWords ≤ 2 ^ (i / 32)⟩
  | 17 => ⟨"freshRandom", fun h => h.freshRandom = true⟩
  | 18 => ⟨"imageIntact", fun h => h.imageIntact = true⟩
  | 19 => ⟨"fair", fun h => h.fair = true ∧ 0 < h.fairBound⟩
  | 20 => ⟨"authenticLink", fun h => h.authenticLink = true⟩
  | 21 => ⟨"iommuFlush", fun h => h.iommuFlushOnRevoke = true⟩
  | 22 => ⟨"noSignals", fun h => h.noSignals = true⟩
  | 24 => ⟨"noUndeclaredAccess", fun h => h.noUndeclaredAccess = true⟩
  | 25 => ⟨"residentPrivate", fun h => h.residentPrivate = true⟩
  | 26 => ⟨"noPhysicalObservation", fun h => h.noPhysicalObservation = true⟩
  | 27 => ⟨"noRestore", fun h => h.noRestore = true⟩
  | _ => ⟨"none", fun _ => False⟩

end Gabbro.Core.Ref
