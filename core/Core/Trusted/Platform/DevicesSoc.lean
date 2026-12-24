module

public import Core.Trusted.Instr

/-
  Device programs of the trusted base (DevicesSoc); the declaration assumption is stated in `Devices`.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A measurement and attestation unit (TPM-like). Its attestation key (handle `1`) lives in a cell the unit creates
    itself and never passes on, its measurement register in a register of the unit (data register `2`, zero at every
    start): no program can use the key or change the register, which only an extend changes, as a real register is
    extend-only, and neither is on the bus. The key store is volatile (`Hw.keyOf`), so the key is fresh at every start;
    that a verifier learns each start's key (a TPM certifies a fresh attestation key under its persistent endorsement
    key) is a named assumption (`Goal.Legs`). A quote is the keyed hash, under the attestation key, of the hash of the
    register and the caller's nonce (word `3`), as a TPM quote signs the register together with the caller's qualifying
    data: the quote names the nonce it answers and the key never leaves the unit. No clause of the model makes the keyed
    hash unforgeable or collision-resistant (`Hw.mac`, row 23, states its secrecy form only), and the opponent is
    unbounded: equality of a tag is no authenticity, so that an old quote cannot pass for a new one is not a consequence
    of any row — whether a quote is genuine is program logic (`Genuine`), whose collision case no clause or declared
    bound excludes. A keyed hash is deterministic, so under cryptographic hygiene a key without a nonce serves one
    operation; a unit that quotes again takes a tag purpose (`TagPurpose`), whose quotes keep the label of what they
    name. The unit creates its key cell with a status (register `10`); when the provider refuses it, the unit stays idle
    at that point and never uses the empty handle. -/
def tpmProgram (purpose : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 3 3, .const 5 4,
    .pick 0 0,
    .allocS 1 10 1 0 1 purpose (fun _ => some (0, 1)) false,
    .branch 10 8,
    .jump 7,
    .const 2 0,
    .load 6 0 0 .afterDevice 0 1,
    .branch 6 12,
    .jump 9,
    .arith .eq 7 6 1,
    .branch 7 20,
    .load 9 0 3 .rlx 0 1,
    .hash 8 2 9,
    .mac 8 1 8 purpose,
    .store 0 5 8 .rlx 0 1 none,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 9,
    .load 9 0 1 .rlx 0 1,
    .hash 2 2 9,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 9 ]

/-- A memory scrubber (ECC): it compares each data word with its check word (read relaxed: the row names that
    the scrubbed region is accessed atomically) and logs a mismatching index (word `1` of its log cell) only
    when the driver cleared the log flag (word `2`, read with acquire order), then counts it (word `0`) and sets
    the flag (release); otherwise it leaves the word for the next pass. -/
def eccScrubberProgram (size : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 9 size,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .const 3 0,
    .arith .lt 4 3 9,
    .branch 4 11,
    .jump 7,
    .load 5 0 3 .rlx 0 1,
    .load 6 1 3 .rlx 0 1,
    .arith .eq 7 5 6,
    .branch 7 22,
    .load 10 2 2 .afterDevice 0 1,
    .branch 10 22,
    .store 2 1 3 .rlx 0 1 none,
    .load 8 2 0 .rlx 0 1,
    .arith .add 8 8 1,
    .store 2 0 8 .beforeDevice 0 1 none,
    .store 2 2 1 .beforeDevice 0 1 none,
    .arith .add 3 3 1,
    .jump 8 ]

/-- The translation engine of the IOMMU and the MMU over a table of `tableSize` entries and pages of `pageSize`
    words: a request names a page (word `1`), an offset (word `2`) and a kind (word `3`); a page outside the
    table, an unmapped page or an offset outside the page takes the fault path (the page is logged and counted),
    as a real walk reads only its fixed-width levels and a page bounds its offsets; the offset is read once and
    checked before the page is touched. A table entry is `2 · position + w`: it names a page by its position among
    the handles the engine holds (`pick`), so mapping another page shifts what earlier entries name (a driver
    shares pages in the order its entries count them and invalidates the cached entry of a page, kind `2`, when it
    changes the table), and `w` is the write right: a write request (a nonzero kind) to a page mapped without it takes
    the fault path, as a write to a read-only mapping faults. The positions below `4` are the engine's own cells
    (request, table, log, cache): an entry naming one takes the fault path. The cache cell holds one word per page of
    the table (`0`: none): a miss fills it with the entry read, and only an invalidation of that page clears it, as a
    real cache may keep every entry for ever, so a missing invalidation always shows. -/
def translationProgram (tableSize pageSize : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3, .const 4 4,
    .pick 0 0, .pick 1 1, .pick 2 2, .pick 4 3,
    .load 6 0 0 .afterDevice 0 1,
    .branch 6 12,
    .jump 9,
    .load 10 0 3 .rlx 0 1,
    .load 7 0 1 .rlx 0 1,
    .const 16 tableSize,
    .arith .lt 17 7 16,
    .branch 17 18,
    .jump 25,
    .arith .eq 13 10 2,
    .branch 13 41,
    .load 6 4 7 .rlx 0 1,
    .branch 6 44,
    .load 6 1 7 .rlx 0 1,
    .store 4 7 6 .rlx 0 1 none,
    .branch 6 44,
    .store 2 1 7 .rlx 0 1 none,
    .load 12 2 0 .rlx 0 1,
    .arith .add 12 12 1,
    .store 2 0 12 .beforeDevice 0 1 none,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 9,
    .pick 3 17,
    .jump 33,
    .branch 10 37,
    .load 11 3 16 .rlx 0 1,
    .store 0 4 11 .rlx 0 1 none,
    .jump 39,
    .load 11 0 4 .rlx 0 1,
    .store 3 16 11 .rlx 0 1 none,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 9,
    .store 4 7 0 .rlx 0 1 none,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 9,
    .load 16 0 2 .rlx 0 1,
    .const 18 pageSize,
    .arith .lt 19 16 18,
    .branch 19 49,
    .jump 25,
    .const 20 2,
    .arith .div 17 6 20,
    .arith .mod 22 6 20,
    .const 23 4,
    .arith .lt 24 17 23,
    .branch 24 25,
    .branch 10 57,
    .jump 31,
    .branch 22 31,
    .jump 25 ]

/-- A flush unit for shared timing state (time protection): on a request it erases the cell it was given, marks
    its point and clears the request. It resets no timing state: a unit can reset only the state of its own
    domain, so a domain resets its own timing state itself (`flushTiming`, row `timingFlush`). -/
def timingFlushProgram (point : Nat) : List Instr :=
  [ .const 0 0, .const 1 1,
    .pick 0 0, .pick 1 1,
    .load 2 0 0 .afterDevice 0 1,
    .branch 2 7,
    .jump 4,
    .erase 1,
    .mark point,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 4 ]

/-- The order of a raise: on a platform where the interrupt is itself a write of the device that overtakes none of its
    earlier writes (`ordered`, row `messageOrdered`), it stands behind them; elsewhere it orders nothing. -/
def raiseOrder (ordered : Bool) : Order := if ordered then .beforeDevice else .rlx

/-- An interrupt controller over `lines` lines. Its line cell (handle `0`) holds one pending word per line (a
    source raises line `i` with a store of one into word `i`); its enable cell (handle `2`, which no
    source holds) one enable word per line (set by the driver, read with acquire order). It takes a pending
    line atomically (`swap` with zero), puts a line that is not enabled back, and delivers an enabled one into
    the mailbox (handle `1`: word `0` the line, word `1` the flag) only after the handler cleared the flag (read
    with acquire order), setting the flag with release order, so no line is lost and no delivery races with
    the handler. A device raises a line relaxed (but under
    the row `messageOrdered`, `raiseOrder`): that it arrives says nothing of what the device wrote
    before it. The handler orders itself after the device by a flag the device released, or by reading a register of
    the device and the fence `afterDevice`. For safety the line may come at any time, twice or without a cause: every
    device may be compromised at any step (`busSide`), and its bus side then writes the mailbox as it likes. That a line
    is delivered at all is owed only by the row `lineDelivered`, on fair runs (`Decl.delivers`). -/
def interruptControllerProgram (lines : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 9 lines,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .const 3 0,
    .arith .lt 4 3 9,
    .branch 4 11,
    .jump 7,
    .rmw .swap 5 0 3 0 .afterDevice 0 1,
    .branch 5 15,
    .arith .add 3 3 1,
    .jump 8,
    .load 6 2 3 .afterDevice 0 1,
    .branch 6 19,
    .store 0 3 1 .rlx 0 1 none,
    .jump 13,
    .load 7 1 1 .afterDevice 0 1,
    .branch 7 19,
    .store 1 0 3 .rlx 0 1 none,
    .store 1 1 1 .beforeDevice 0 1 none,
    .jump 13 ]

/-- A performance counter: while enabled (word `0`, read with acquire order) it publishes the count (word `1`,
    release), and once the count reaches the threshold (word `2`, read with acquire order) it disables itself and
    then raises its line `bit` (a store of one into word `bit` of the line cell), as a real counter
    freezes before its interrupt is delivered, so a re-enable the handler writes after the line is never lost. -/
def perfCounterProgram (bit : Nat) (ordered : Bool := false) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 7 bit,
    .pick 0 0, .pick 1 1,
    .load 3 0 0 .afterDevice 0 1,
    .branch 3 9,
    .jump 6,
    .clock 4,
    .store 0 1 4 .beforeDevice 0 1 none,
    .load 5 0 2 .afterDevice 0 1,
    .arith .lt 6 4 5,
    .branch 6 6,
    .store 0 0 0 .beforeDevice 0 1 none,
    .store 1 7 1 (raiseOrder ordered) 0 1 none,
    .jump 6 ]

/-- A microcode update unit: on a request it computes the hardware's hash of the image (word `0` of handle `1`)
    and installs the image as the version (word `1` of handle `0`) only when the hash equals the digest its row
    fixes (`digest`, a public value fused into the processor, as a vendor's key hash is); it clears the request
    either way. No key of the program takes part. The unit installs exactly the images whose (truncated)
    hash is the fused digest: no clause makes the hash collision-resistant (`CryptoOk` states no clause
    about the unkeyed hash at all, and row 23 none about unforgeability), and the opponent is unbounded,
    so any image colliding with the fused digest passes — equality of a digest is no authenticity, and
    whether an image is the vendor's is program logic (`Genuine`), whose collision case no clause or
    declared bound excludes. The version word lies in the request cell, which
    the driver may write too: the unit's own write of the version names an image that passed the digest
    check; what the word holds otherwise is what the program wrote. -/
def microcodeProgram (digest : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 digest,
    .pick 0 0, .pick 1 1,
    .load 3 0 0 .afterDevice 0 1,
    .branch 3 8,
    .jump 5,
    .load 4 1 0 .rlx 0 1,
    .hash 5 4 0,
    .arith .eq 7 5 2,
    .branch 7 13,
    .jump 14,
    .store 0 1 4 .rlx 0 1 none,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 5 ]

/-- A persistence unit. -/
def persistenceProgram : List Instr :=
  [ .const 0 0, .const 1 1,
    .pick 0 0, .pick 1 1,
    .load 2 0 0 .afterDevice 0 1,
    .branch 2 7,
    .jump 4,
    .persist 1,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 4 ]

/-- A random source. It publishes a value only once the source has answered (register `13` tests that an
    answer is present), never a value the line has not given. -/
def rngProgram (qbase stride : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 7 qbase, .const 8 stride,
    .pick 0 0,
    .load 2 0 1 .afterDevice 0 1,
    .branch 2 5,
    .ask 7,
    .take 0 7,
    .msgPresent 13 0,
    .branch 13 12,
    .jump 8,
    .msgPayload 3 0,
    .store 0 0 3 .rlx 0 1 none,
    .store 0 1 1 .beforeDevice 0 1 none,
    .arith .add 7 7 8,
    .jump 5 ]

/-- A timer: word `0` of its cell is a mailbox for a deadline, which the driver sets with an atomic store of the
    deadline plus one (a stored zero is an empty mailbox) and the timer takes atomically (`swap` with zero), so
    the timer never overwrites a deadline the driver set; the newest value taken minus one is the deadline in
    force (register `2`), and a stored one sets it to zero, which disarms the timer, as writing zero to a
    deadline register does. Once the clock reached the deadline, the timer disarms and raises its line `bit` (a
    store of one into word `bit` of the line cell), as a deadline comparator fires once per deadline
    and keeps one set again. -/
def timerProgram (bit : Nat) (ordered : Bool := false) : List Instr :=
  [ .const 0 0, .const 1 1, .const 7 bit,
    .pick 0 0, .pick 1 1,
    .const 2 0,
    .rmw .swap 6 0 0 0 .afterDevice 0 1,
    .branch 6 9,
    .jump 10,
    .arith .sub 2 6 1,
    .branch 2 12,
    .jump 6,
    .clock 3,
    .arith .lt 4 3 2,
    .branch 4 6,
    .const 2 0,
    .store 1 7 1 (raiseOrder ordered) 0 1 none,
    .jump 6 ]

/-- A power controller that starts cores (PSCI-like): it starts the context the request names (word `1`). A
    context starts at most once per start of the machine, so turning a core on again starts a fresh context the
    driver names, which resumes from the state the core's software saved, as a core powered up again begins at
    its entry. Word `1` then says whether the core started (one) or not (zero). -/
def powerProgram (dom : Nat) : List Instr :=
  [ .const 0 0, .const 1 1,
    .pick 0 0,
    .load 2 0 0 .afterDevice 0 1,
    .branch 2 6,
    .jump 3,
    .load 3 0 1 .rlx 0 1,
    .spawn 4 3 dom,
    .store 0 1 4 .rlx 0 1 none,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 3 ]

/-- A debug watchpoint unit, which polls: it sees a change only when it reads the word, so it misses a write of the
    same value and a change undone between two reads, which a watchpoint of the processor traps. While enabled
    (word `0`, acquire) it reads the watched word (relaxed: the row names
    that a watched word is accessed atomically) at the address the driver set (word `1`, acquire), and when it
    changed from the recorded value (word `2`, acquire) records the new value (release) and raises its line
    `bit` (a store of one into word `bit` of the line cell). -/
def watchProgram (bit : Nat) (ordered : Bool := false) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 7 bit,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 0 .afterDevice 0 1,
    .branch 3 10,
    .jump 7,
    .load 4 0 1 .afterDevice 0 1,
    .load 5 1 4 .rlx 0 1,
    .load 6 0 2 .afterDevice 0 1,
    .arith .eq 8 5 6,
    .branch 8 7,
    .store 0 2 5 .beforeDevice 0 1 none,
    .store 2 7 1 (raiseOrder ordered) 0 1 none,
    .jump 7 ]

end Gabbro.Core.LibAB
