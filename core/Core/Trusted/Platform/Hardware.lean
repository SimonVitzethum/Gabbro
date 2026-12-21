module

public import Core.Trusted.Instr
public import Mathlib.Data.Nat.Pairing

/-
  What the hardware and the host contribute. The rows here are the hardware assumptions a program selects; the
  further named assumptions of the platform and the host (no undeclared bus master, the persistence domain,
  the host contract) are listed in the header of `Goal.Legs`, the one list of named assumptions. The image
  and the runtime's bookkeeping lie outside the modelled data memory on every machine, in every run: row 18
  (`imageIntact`, selected by every accepted text) is the deployment duty to keep them so in reality
  (write-xor-execute pages, IOMMU protection of the image region, ECC over code and metadata, a loader that
  delivers exactly the elaborated image), not a step of any machine. A hardware choice `Hw`
  fixes the durations of the instructions, which outside parties the hardware confines to the cells they hold
  (`Hw.fair`/`Hw.fairBound`, row 19; `Hw.freshRandom`, row 17; `Hw.imageIntact`, row 18 — each a field,
  selected like every row; the probabilistic legs name the fresh field in their premises
  (`ValidF`/`BlindF` under `hw.freshRandom`, `os.freshRandom` on S), never a silent premise). A row of
  the catalogue (`Row`, below) is a named property of hardware choices; a program selects rows, and the
  goal assumes the selected rows of the one fixed catalogue `catalogue` here, with the named assumptions
  above. The model of the language selects rows; it never writes one, and no goal theorem chooses its
  own catalogue.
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
      by mispredicting the direction of a conditional branch, or straight on past a jump. The successor
      restriction this names holds only together with `rsbSafe` and `bhiSafe` (below): a return-stack or
      branch-history redirect reaches an arbitrary address past it otherwise. -/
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
  /-- Revoking a confined party's window flushes every device translation cache and drains the writes
      translated before any later access (row 21); stale translations are recorded per holding context
      in `State.devCache`, and B's executions require the flush at the revocation. Default: unselected. -/
  iommuFlushOnRevoke : Bool := false
  /-- Eight aligned bytes persist atomically (row 11): a crash never tears a word. Default: unselected. -/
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
  /-- The platform duty of row 18 (`imageIntact`): the program's image and the runtime's bookkeeping
      (which cells exist, which handles and locks are held, the return addresses) are kept intact in
      reality — RX/W^X pages, IOMMU protection of the image region, ECC over code and metadata, the loader
      delivering exactly the elaborated image. The machines hold image and bookkeeping apart from the data
      memory in every run and no step reads this field: without the row the model is unchanged, which is
      why the goal forces every accepted text to select it — no leg claims the duty for hardware that does
      not carry it. -/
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
  /-- No undeclared party (privileged software below the program, a tracer/debugger/profiler) reads or
      writes memory or registers (row 24): only when `false` may an undeclared step do so, IP included.
      Every accepted text selects rows 24–27, so on S no undeclared party occurs and `S.OutsideKeeps`
      filters no run the goal speaks of: the row guards the step, never the filter. -/
  noUndeclaredAccess : Bool := true
  /-- Mapping stays resident and private (row 25): no copy of its pages leaves memory and no
      physical range is mapped again at a second virtual address; only when `false` may a
      `copyOut` step place a readable copy of a word or an `aliasPage` step record a foreign mapping
      (`State.aliases`), through which the legs refuse any access. -/
  residentPrivate : Bool := true
  /-- No physical observation beyond the machines (row 26): only when `false` may a `physObs` step
      observe any word, or a `physObsCF` step observe a context's control flow (address and next
      address, no word), at level zero. -/
  noPhysicalObservation : Bool := true
  /-- No snapshot restore/rollback/fork of the running state (row 27): only when `false` may a `restore`
      step rewind the whole state, key and nonce bookkeeping included. -/
  noRestore : Bool := true
  /-- The shared memory system is partitioned for domain `d` (rows 1 and 2, `memPartitioned`): without
      it a `noise` step may set `d`'s timing cell through the shared memory system. -/
  memPartitioned : Nat → Bool := fun _ => false
  /-- Frequency and every row field stay over the whole run (row 29, `stableHw`); without it they may
      change mid-run (`noise`, a fault, a glitch and a patched transient run are steps then). -/
  stableHw : Bool := false
  /-- No partial reset (row 30, `noPartialReset`); without it a `resetDev` step resets one started
    context, program or device, while the rest runs on, and a warm restart leaves device state alive. -/
  noPartialReset : Bool := false
  /-- A fresh allocation is zeroed (row 31, `zeroesFresh`); without it its contents are free. -/
  zeroesFresh : Bool := false
  /-- Return speculation cannot be sent to an arbitrary address (row 12): no return-stack underflow or
      poisoning (Retbleed, SRSO on AMD Zen 1/2 even with IBRS) redirects a transient run past the
      successors of its code; the deployment duty is IBRS/eIBRS plus return thunks, the SRSO mitigations
      and an IBPB on entry. Default: vulnerable. -/
  rsbSafe : Bool := false
  /-- Indirect branch prediction cannot be trained across contexts (row 12): no branch-history injection
      (BHI on eIBRS without `BHI_DIS_S`, BTB training by an SMT sibling) redirects a transient run past
      the successors of its code; the deployment duty is the BHI mitigations. Default: vulnerable. -/
  bhiSafe : Bool := false
  /-- A transient division or remainder never forwards a stale quotient of an earlier division, possibly
      another context's (row 15; AMD Zen 1's class); without it a `divStale` choice may take any value
      the shared register file holds, or any value at the top label. Default: vulnerable. -/
  divStaleSafe : Bool := false
  /-- The core (and package) is partitioned for domain `d` (rows 1 and 2, `corePartitioned`): a
      dedicated core with SMT off, fixed frequency and pinned placement, and bandwidth partitioning;
      without it another domain changes `d`'s durations through SMT-sibling port contention, the
      package's DVFS/power budget, DRAM bandwidth contention or thread migration, so a `noise` step
      may set `d`'s timing cell. Default: unselected (coupled). -/
  corePartitioned : Nat → Bool := fun _ => false

/-- The cryptographic hardness row 23 (`crypto`) assumes of the hardware's keyed hash and key store, as a
    predicate on the hardware choice, selected by a text that uses a keyed operation or a key allocation and
    never a premise of `PlatformOk`: the keyed hash reveals nothing of its data to one who lacks the key
    (perfect secrecy form: the ranges the issued keys reach are the same at every datum), and a known datum
    with its value determines neither the key nor the value at any other datum under that key (some other
    issued key agrees on the datum and differs on the other); the fourth clause states that difference over
    the observable output modulo `2 ^ 64`, for data words below `2 ^ 64`, since a register holds only the
    truncated word; and distinct key cells hold distinct keys. No clause claims injectivity of the unkeyed
    or the keyed hash, and no clause claims collision resistance or unforgeability at any use: equality of
    a digest or a tag in a register is no authenticity, an unbounded opponent produces collisions, and
    whether an image is genuine is program logic (`Genuine`), for which the model states no probabilistic
    bound. The quantifiers range over all (base, generation) pairs, not only over pairs a key cell is
    created at: clause three demands `keyOf` injective over every pair of naturals, an idealisation no
    finite key store meets literally — a realising key store is abstracted by an unbounded key space. The
    key-uniqueness clause is used by the hygiene counting per (base, generation); the mac secrecy clauses
    state the assumption for the mac's nonce-free use, whose single use per key hygiene enforces. -/
def Hw.CryptoOk (h : Hw) : Prop :=
  (∀ d₁ d₂ b g, ∃ b' g', h.mac (h.keyOf b' g') d₁ = h.mac (h.keyOf b g) d₂) ∧
    (∀ b g d, ∃ b' g', h.keyOf b' g' ≠ h.keyOf b g ∧
      h.mac (h.keyOf b' g') d = h.mac (h.keyOf b g) d) ∧
    (∀ b g b' g', h.keyOf b g = h.keyOf b' g' → b = b' ∧ g = g') ∧
    (∀ b g d d', d ≠ d' → d < 2 ^ 64 → d' < 2 ^ 64 → ∃ b'' g'',
      h.mac (h.keyOf b'' g'') d % 2 ^ 64 = h.mac (h.keyOf b g) d % 2 ^ 64 ∧
      h.mac (h.keyOf b'' g'') d' % 2 ^ 64 ≠ h.mac (h.keyOf b g) d' % 2 ^ 64)

/-- The platform assumptions: a page is a power of two words of exponent at most `63`
    (one page lies in the address space) and every instruction takes positive time. The unshared
    clock's starting at zero and advancing by every appended duration is row 28
    (`monotonicClock`), a row a text that reads the clock selects, never a premise of
    `PlatformOk`: without it the wall clock is an arbitrary function of the timeline (a real-time
    clock with an offset or jumps), and a `clockJump` step may move it backwards.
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
    of row 23 carries it), and cache lines are 64 bytes. The random source's draw replacement in the
    probabilistic legs (`expOfF`/`probBF`/`probSF`, with premises `ValidF`/`BlindF` over the same
    histories) is fresh and independent only under row 17 (`freshRandom`), the image and bookkeeping
    intact only under row 18 (`imageIntact`, the deployment duty its field names), fairness only under
    row 19 (`fair` with its bound `fairBound`), and the cryptographic hardness of `CryptoOk` only under
    row 23 (`crypto`), which a text with a keyed operation or a key allocation selects. `CryptoOk`
    idealises over unbounded words and claims no injectivity over register-truncated outputs, and no
    clause of it claims collision resistance or unforgeability of hash or mac at any use: equality of a
    digest or tag is no authenticity, and whether an image is genuine is program logic. -/
def Hw.PlatformOk (h : Hw) : Prop :=
  (∃ k, k ≤ 63 ∧ h.pageWords = 2 ^ k) ∧ (∀ ins w v, 0 < h.dur ins w v)

/-- The trivial choice: zero durations/state, nothing isolated or confined, no faults or crashes. -/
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

/-- Exactly the row kinds with a catalogue row: 0 to 31. Kinds beyond 31 have no row and are refused by
`DeclsWellFormed` (the kind of every selected row lies in this list). -/
def rowKinds : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]

/-- The one catalogue of rows. Row `i` is read as `i = 32 * arg + kind`: kind 0 confines outside party
    `arg` to pages of cells it holds (`OnPages`), until revocation (device translation cache is model
    state; a stale write may land until a flush, unless row 21); kind 1: domain `arg`'s clock shows its
    own elapsed time and its core is partitioned (`corePartitioned`: dedicated core, SMT off, fixed
    frequency, pinned placement, bandwidth partitioning); kind 2: domain `arg` has a timing cell no
    other domain/outside uses and its core is partitioned as in kind 1 (rows 1/2 hold only with
    time-partitioned shared state, row 14); kind 3 reliable memory; kind 4 bounds every
    instruction's duration by `arg` (allocation per word cleared); kind 5 timing independent of values
    (no store bypass/prediction/value-following prefetch, fixed frequency; durations depend on
    instruction, addresses, cells named and branch outcomes only, division/hash/send/take/allocation
    timing free; the touch-independence clause holds only without buffer sampling — with sampling
    the timing-cell update may depend on sampled values, and row 15 covers sampling); kind 6:
    constant-time comparisons take exactly `arg`; kind 7 reliable registers/units;
    kind 8 never stops by itself; kind 9 multi-copy-atomic; kind 10 speculation barrier at every fence
    (a timing flush serialises transient execution only with it: a flush without a serialising fence
    does not stop younger µops, a deployment duty);
    kind 11 eight aligned bytes persist atomically; kind 12 speculation follows the code (transient runs
    start at their context, leave only by misprediction/jump straight on; no phantom speculation, host
    mitigates its own; and no return-stack or branch-history redirect leaves the successors — the
    deployment duty is IBRS/eIBRS plus return thunks, the SRSO mitigations, an IBPB on entry and the
    BHI mitigations); kind 13 coherent device writes; kind 14 timing flush (one state, one duration, resets only the
    timing cell; holds only with per-core timing state, shared state partitioned or still — buffered
    copies need the speculation rows); kind 15 no transient reading of
    another context's data (every buffer/register/prediction class, and no stale quotient forwarded to
    a transient division or remainder); kind 16 bounds page size by
    `2 ^ arg` words; kind 17 fresh independent random draws at the declared weights, at most once per
    ask (`Hw.freshRandom`; at-most-once is the legs' gated premise); kind 18 deployment duty: image and
    bookkeeping kept intact (RX/W^X, IOMMU, ECC, exact loader; machines hold them apart every run, no
    step reads the field, every accepted text selects it); kind 19 fairness (`Hw.fair`/`fairBound`,
    named assumption only); kind 20 authentic link; kind 21 device-translation flush at revocation;
    kind 22 no signals/outside preempt; kind 23 cryptographic hardness (`CryptoOk`); kind 24 no
    undeclared access; kind 25 resident private; kind 26 no physical observation; kind 27 no restore.
    kind 28 monotonic clock from zero (a `clockJump` step deviates backwards included); kind 29
    stable hardware (a mid-run field change admits faults, glitches and patched transient runs);
    kind 30 no partial reset (a `resetDev` step resetting any started context, and a warm restart
    leaving device caches alive);
    kind 31 zeroed fresh allocations (an unzeroed creation's contents are free, top where unwritten).
    Kinds beyond 31 are no rows. A kind reading no argument (all except
    0, 1, 2, 4, 6, 16) is selected only with argument zero. -/
def catalogue (i : Nat) : Row :=
  match i % 32 with
  | 0 => ⟨"confined", fun h => h.confined (i / 32) = true ∧ h.pageWords ≠ 0⟩
  | 1 => ⟨"isolated", fun h => h.isolated (i / 32) = true ∧ h.memPartitioned (i / 32) = true ∧
      h.corePartitioned (i / 32) = true⟩
  | 2 => ⟨"partitioned", fun h => (∀ d, d ≠ i / 32 → h.timingCell d ≠ h.timingCell (i / 32)) ∧
      h.outsideTouches (h.timingCell (i / 32)) = false ∧ h.memPartitioned (i / 32) = true ∧
      h.corePartitioned (i / 32) = true⟩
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
  | 12 => ⟨"speculationFollowsCode", fun h => h.specFollowsCode = true ∧ h.rsbSafe = true ∧ h.bhiSafe = true⟩
  | 13 => ⟨"dmaCoherent", fun h => h.dmaCoherent = true⟩
  | 14 => ⟨"timingFlush", fun h => (∀ w w' t t', h.touch w .flushTiming t = h.touch w' .flushTiming t') ∧
      ∀ w w' v v', h.dur .flushTiming w v = h.dur .flushTiming w' v'⟩
  | 15 => ⟨"bufferSamplingOff", fun h => h.bufferSampling = false ∧ h.divStaleSafe = true⟩
  | 16 => ⟨"pageBound", fun h => h.pageWords ≤ 2 ^ (i / 32)⟩
  | 17 => ⟨"freshRandom", fun h => h.freshRandom = true⟩
  | 18 => ⟨"imageIntact", fun h => h.imageIntact = true⟩
  | 19 => ⟨"fair", fun h => h.fair = true ∧ 0 < h.fairBound⟩
  | 20 => ⟨"authenticLink", fun h => h.authenticLink = true⟩
  | 21 => ⟨"iommuFlush", fun h => h.iommuFlushOnRevoke = true⟩
  | 22 => ⟨"noSignals", fun h => h.noSignals = true⟩
  | 28 => ⟨"monotonicClock", fun h => h.wall [] = 0 ∧ ∀ tl x, h.wall tl + x.2 ≤ h.wall (tl ++ [x])⟩
  | 29 => ⟨"stableHw", fun h => h.stableHw = true⟩
  | 30 => ⟨"noPartialReset", fun h => h.noPartialReset = true⟩
  | 31 => ⟨"zeroesFresh", fun h => h.zeroesFresh = true⟩
  | 23 => ⟨"crypto", fun h => h.CryptoOk⟩
  | 24 => ⟨"noUndeclaredAccess", fun h => h.noUndeclaredAccess = true⟩
  | 25 => ⟨"residentPrivate", fun h => h.residentPrivate = true⟩
  | 26 => ⟨"noPhysicalObservation", fun h => h.noPhysicalObservation = true⟩
  | 27 => ⟨"noRestore", fun h => h.noRestore = true⟩
  | _ => ⟨"none", fun _ => False⟩

end Gabbro.Core.Ref
