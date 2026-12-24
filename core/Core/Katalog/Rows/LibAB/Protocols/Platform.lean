module

public import Core.Katalog.Rows.LibAB.Protocol
public import Core.Trusted.Runs.Flow
public import Core.Katalog.Rows.LibAB.Platform.InterruptController
public import Core.Katalog.Rows.LibAB.Platform.Timer
public import Core.Katalog.Rows.LibAB.Platform.Power
public import Core.Katalog.Rows.LibAB.Platform.Rng
public import Core.Katalog.Rows.LibAB.Platform.Tpm
public import Core.Katalog.Rows.LibAB.Platform.Persistence
public import Core.Katalog.Rows.LibAB.Platform.PerfCounter
public import Core.Katalog.Rows.LibAB.Platform.Watch
public import Core.Katalog.Rows.LibAB.Platform.EccScrubber
public import Core.Katalog.Rows.LibAB.Platform.TimingFlush
public import Core.Katalog.Rows.LibAB.Platform.Microcode

/-
  libAB: the protocols of the platform devices, read off their code (see `Protocol`): each acts only on the
  path its request, flag or test selects, and publishes with release order only after the work it
  announces.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The interrupt controller takes a pending line only atomically (swap with zero, acquire and release), delivers
    only a line whose enable word (in a cell no source holds) it read set with acquire order, and only after it
    read the mailbox flag clear with acquire order; it writes the line into the mailbox before it sets the flag
    with release order. -/
theorem interruptController_protocol (n : Nat) :
    (interruptControllerProgram n)[11]? = some (.rmw .swap 5 0 3 0 .afterDevice 0 1) ∧
        (interruptControllerProgram n)[12]? =
        some (.branch 5 15) ∧
    entersOnlyFrom (interruptControllerProgram n) 15 23 [12] = true ∧
    (interruptControllerProgram n)[15]? = some (.load 6 2 3 .afterDevice 0 1) ∧ (interruptControllerProgram n)[16]? =
        some (.branch 6 19) ∧
    entersOnlyFrom (interruptControllerProgram n) 19 22 [16] = true ∧
    (interruptControllerProgram n)[19]? = some (.load 7 1 1 .afterDevice 0 1) ∧ (interruptControllerProgram n)[20]? =
        some (.branch 7 19) ∧
    entersOnlyFrom (interruptControllerProgram n) 21 22 [20] = true ∧
    (interruptControllerProgram n)[21]? = some (.store 1 0 3 .rlx 0 1 none) ∧ (interruptControllerProgram n)[22]? =
        some (.store 1 1 1 .beforeDevice 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The timer takes a deadline only atomically from its mailbox (swap with zero, acquire and release) and never
    writes the mailbox otherwise; the deadline in force is the value taken minus one (a value of one disarms
    it); it reads the clock only with a deadline in force, and raises its line, with a store of one into
    the word of its line (it orders what the timer wrote where row `messageOrdered` says so), only when the clock is
    not below that deadline, right after disarming. -/
theorem timer_protocol (bit : Nat) (ordered : Bool) :
    (timerProgram bit ordered)[6]? = some (.rmw .swap 6 0 0 0 .afterDevice 0 1) ∧
    onlyAt (timerProgram bit ordered) (sameKind (.store 0 0 0 .rlx 0 1 none)) [16] = true ∧
    (timerProgram bit ordered)[9]? = some (.arith .sub 2 6 1) ∧ entersOnlyFrom (timerProgram bit ordered) 9 9 [7] =
        true ∧
    onlyAt (timerProgram bit ordered) (sameKind (.clock 0)) [12] = true ∧
    (timerProgram bit ordered)[13]? = some (.arith .lt 4 3 2) ∧ (timerProgram bit ordered)[14]? = some (.branch 4 6) ∧
    entersOnlyFrom (timerProgram bit ordered) 15 17 [14] = true ∧
    (timerProgram bit ordered)[16]? = some (.store 1 7 1 (raiseOrder ordered) 0 1 none) ∧ entersOnlyFrom (timerProgram
        bit ordered) 16 16 [15] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The power controller starts a core only on a request it read nonzero with acquire order, and clears the
    request only after the start, whose outcome it reports. -/
theorem power_protocol (dom : Nat) :
    (powerProgram dom)[3]? = some (.load 2 0 0 .afterDevice 0 1) ∧ (powerProgram dom)[4]? = some (.branch 2 6) ∧
    entersOnlyFrom (powerProgram dom) 4 4 [3] = true ∧ entersOnlyFrom (powerProgram dom) 6 10 [4] = true ∧
    onlyAt (powerProgram dom) (sameKind (.spawn 0 0 0)) [7] = true ∧
    (powerProgram dom)[8]? = some (.store 0 1 4 .rlx 0 1 none) ∧ entersOnlyFrom (powerProgram dom) 9 9 [8] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The random source asks for a value only when the consumer cleared the valid flag (read with acquire
    order), reads the value only after the source answered, and sets the flag (release) only after it wrote the
    value. -/
theorem rng_protocol (q st : Nat) :
    (rngProgram q st)[5]? = some (.load 2 0 1 .afterDevice 0 1) ∧ (rngProgram q st)[6]? = some (.branch 2 5) ∧
    entersOnlyFrom (rngProgram q st) 6 6 [5] = true ∧ entersOnlyFrom (rngProgram q st) 7 16 [6] = true ∧
    onlyAt (rngProgram q st) (sameKind (.ask 0)) [7] = true ∧
    (rngProgram q st)[9]? = some (.msgPresent 13 0) ∧ (rngProgram q st)[10]? = some (.branch 13 12) ∧
    (rngProgram q st)[12]? = some (.msgPayload 3 0) ∧ entersOnlyFrom (rngProgram q st) 12 12 [10] = true ∧
    (rngProgram q st)[13]? = some (.store 0 0 3 .rlx 0 1 none) ∧
    (rngProgram q st)[14]? = some (.store 0 1 1 .beforeDevice 0 1 none) ∧
    entersOnlyFrom (rngProgram q st) 14 14 [13] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The measurement unit creates its key cell itself, takes only its request cell from outside, and writes its
    measurement register (data register `2`) only at its start and on the extend path; it acts only
    on a request it read nonzero with acquire order; it uses the attestation key only on the quote path, only as
    a keyed hash of the register and the caller's nonce (no other use of a key), and publishes a quote only
    right after it computed it. -/
theorem tpm_protocol (purpose : Nat) :
    (tpmProgram purpose)[5]? = some (.allocS 1 10 1 0 1 purpose (fun _ => some (0, 1)) false) ∧
    onlyAt (tpmProgram purpose) (sameKind (.allocS 0 0 0 0 0 0 (fun _ => none) false)) [5] = true ∧
    onlyAt (tpmProgram purpose) (sameKind (.pick 0 0)) [4] = true ∧
    (tpmProgram purpose)[8]? = some (.const 2 0) ∧ (tpmProgram purpose)[21]? = some (.hash 2 2 9) ∧
    onlyAt (tpmProgram purpose) (fun i => i.flow.1.contains 2) [8, 21] = true ∧
    entersOnlyFrom (tpmProgram purpose) 8 8 [6] = true ∧
    (tpmProgram purpose)[9]? = some (.load 6 0 0 .afterDevice 0 1) ∧ (tpmProgram purpose)[10]? = some (.branch 6 12) ∧
    entersOnlyFrom (tpmProgram purpose) 10 10 [9] = true ∧ entersOnlyFrom (tpmProgram purpose) 12 23 [10] = true ∧
    (tpmProgram purpose)[12]? = some (.arith .eq 7 6 1) ∧ (tpmProgram purpose)[13]? = some (.branch 7 20) ∧
    entersOnlyFrom (tpmProgram purpose) 13 13 [12] = true ∧
    entersOnlyFrom (tpmProgram purpose) 14 19 [13] = true ∧ entersOnlyFrom (tpmProgram purpose) 20 23 [13] = true ∧
    (tpmProgram purpose)[14]? = some (.load 9 0 3 .rlx 0 1) ∧ (tpmProgram purpose)[15]? = some (.hash 8 2 9) ∧
    (tpmProgram purpose)[16]? = some (.mac 8 1 8 purpose) ∧
    onlyAt (tpmProgram purpose) (sameKind (.mac 0 0 0 0)) [16] = true ∧
    onlyAt (tpmProgram purpose) (sameKind (.crypto 0 none 0 none)) [] = true ∧
    onlyAt (tpmProgram purpose) (sameKind (.hash 0 0 0)) [15, 21] = true ∧
    (tpmProgram purpose)[17]? = some (.store 0 5 8 .rlx 0 1 none) ∧
    entersOnlyFrom (tpmProgram purpose) 17 17 [16] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

/-- The persistence unit makes the region durable only on a request it read nonzero with acquire order, and
    clears the request (release) only after the region is durable. -/
theorem persistence_protocol :
    persistenceProgram[4]? = some (.load 2 0 0 .afterDevice 0 1) ∧ persistenceProgram[5]? = some (.branch 2 7) ∧
    entersOnlyFrom persistenceProgram 5 5 [4] = true ∧ entersOnlyFrom persistenceProgram 7 9 [5] = true ∧
    onlyAt persistenceProgram (sameKind (.persist 0)) [7] = true ∧
    persistenceProgram[8]? = some (.store 0 0 0 .beforeDevice 0 1 none) ∧
    entersOnlyFrom persistenceProgram 8 8 [7] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The performance counter reads the clock only while enabled (read with acquire order), publishes the count
    with release order, reads the threshold with acquire order, and only when the count reached the threshold
    disables itself (release) and right after raises its line (a store into the word of its line), so a
    re-enable written after the line is never overwritten. -/
theorem perfCounter_protocol (bit : Nat) (ordered : Bool) :
    (perfCounterProgram bit ordered)[6]? = some (.load 3 0 0 .afterDevice 0 1) ∧ (perfCounterProgram bit ordered)[7]? =
        some (.branch 3 9) ∧
    entersOnlyFrom (perfCounterProgram bit ordered) 7 7 [6] = true ∧ entersOnlyFrom (perfCounterProgram bit ordered) 9
        16 [7] = true ∧
    onlyAt (perfCounterProgram bit ordered) (sameKind (.clock 0)) [9] = true ∧
    (perfCounterProgram bit ordered)[10]? = some (.store 0 1 4 .beforeDevice 0 1 none) ∧ (perfCounterProgram bit
        ordered)[11]? = some (.load 5 0 2 .afterDevice 0 1) ∧
    (perfCounterProgram bit ordered)[12]? = some (.arith .lt 6 4 5) ∧ (perfCounterProgram bit ordered)[13]? = some
        (.branch 6 6) ∧
    entersOnlyFrom (perfCounterProgram bit ordered) 13 13 [12] = true ∧
    entersOnlyFrom (perfCounterProgram bit ordered) 14 16 [13] = true ∧
    (perfCounterProgram bit ordered)[14]? = some (.store 0 0 0 .beforeDevice 0 1 none) ∧
    (perfCounterProgram bit ordered)[15]? = some (.store 1 7 1 (raiseOrder ordered) 0 1 none) ∧
    entersOnlyFrom (perfCounterProgram bit ordered) 15 15 [14] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The watchpoint unit reads the watched word only while enabled (read with acquire order) and atomically
    (relaxed), reads its address and recorded value with acquire order, and raises its line (a store into
    the word of its line) only when the value changed, right after recording the new value with release order. -/
theorem watch_protocol (bit : Nat) (ordered : Bool) :
    (watchProgram bit ordered)[7]? = some (.load 3 0 0 .afterDevice 0 1) ∧ (watchProgram bit ordered)[8]? = some
        (.branch 3 10) ∧
    entersOnlyFrom (watchProgram bit ordered) 8 8 [7] = true ∧ entersOnlyFrom (watchProgram bit ordered) 10 17 [8] =
        true ∧
    (watchProgram bit ordered)[10]? = some (.load 4 0 1 .afterDevice 0 1) ∧ (watchProgram bit ordered)[11]? = some
        (.load 5 1 4 .rlx 0 1) ∧
    (watchProgram bit ordered)[12]? = some (.load 6 0 2 .afterDevice 0 1) ∧
    (watchProgram bit ordered)[13]? = some (.arith .eq 8 5 6) ∧ (watchProgram bit ordered)[14]? = some (.branch 8 7) ∧
    entersOnlyFrom (watchProgram bit ordered) 14 14 [13] = true ∧ entersOnlyFrom (watchProgram bit ordered) 15 17 [14]
        = true ∧
    (watchProgram bit ordered)[15]? = some (.store 0 2 5 .beforeDevice 0 1 none) ∧ (watchProgram bit ordered)[16]? =
        some (.store 2 7 1 (raiseOrder ordered) 0 1 none) ∧
    entersOnlyFrom (watchProgram bit ordered) 16 16 [15] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The scrubber reads a data word and its check value (relaxed) only below the size, and logs only a word
    whose check value differs and only after it read the log flag clear with acquire order, publishing the count
    and then the flag with release order after recording the word. -/
theorem eccScrubber_protocol (size : Nat) :
    (eccScrubberProgram size)[8]? = some (.arith .lt 4 3 9) ∧ (eccScrubberProgram size)[9]? = some (.branch 4 11) ∧
    entersOnlyFrom (eccScrubberProgram size) 9 9 [8] = true ∧ entersOnlyFrom (eccScrubberProgram size) 11 23 [9] = true ∧
    (eccScrubberProgram size)[11]? = some (.load 5 0 3 .rlx 0 1) ∧ (eccScrubberProgram size)[12]? = some (.load 6 1 3 .rlx 0 1) ∧
    (eccScrubberProgram size)[14]? = some (.branch 7 22) ∧ entersOnlyFrom (eccScrubberProgram size) 15 21 [14] = true ∧
    (eccScrubberProgram size)[15]? = some (.load 10 2 2 .afterDevice 0 1) ∧ (eccScrubberProgram size)[16]? = some
        (.branch 10 22) ∧
    entersOnlyFrom (eccScrubberProgram size) 17 21 [16] = true ∧
    (eccScrubberProgram size)[20]? = some (.store 2 0 8 .beforeDevice 0 1 none) ∧ (eccScrubberProgram size)[21]? = some
        (.store 2 2 1 .beforeDevice 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The flush unit acts only on a request it read nonzero with acquire order; it marks the point the domain
    switch requires only right after erasing the shared cell, and clears the request after both. -/
theorem timingFlush_protocol (point : Nat) :
    (timingFlushProgram point)[4]? = some (.load 2 0 0 .afterDevice 0 1) ∧
    (timingFlushProgram point)[5]? = some (.branch 2 7) ∧
    entersOnlyFrom (timingFlushProgram point) 5 5 [4] = true ∧
    entersOnlyFrom (timingFlushProgram point) 7 10 [5] = true ∧
    onlyAt (timingFlushProgram point) (sameKind (.erase 0)) [7] = true ∧
    onlyAt (timingFlushProgram point) (sameKind (.mark 0)) [8] = true ∧
    entersOnlyFrom (timingFlushProgram point) 8 8 [7] = true ∧
    entersOnlyFrom (timingFlushProgram point) 9 9 [8] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The microcode unit acts only on a request it read nonzero with acquire order, uses no key, and installs the
    image only when the hardware's hash of it equals the digest its row fixes, which no step of the unit
    changes. -/
theorem microcode_protocol (digest : Nat) :
    (microcodeProgram digest)[2]? = some (.const 2 digest) ∧
    onlyAt (microcodeProgram digest) (fun i => (Instr.flow i).1.contains 2) [2] = true ∧
    (microcodeProgram digest)[5]? = some (.load 3 0 0 .afterDevice 0 1) ∧ (microcodeProgram digest)[6]? = some (.branch
        3 8) ∧
    entersOnlyFrom (microcodeProgram digest) 6 6 [5] = true ∧ entersOnlyFrom (microcodeProgram digest) 8 15 [6] = true ∧
    (microcodeProgram digest)[9]? = some (.hash 5 4 0) ∧ (microcodeProgram digest)[8]? = some (.load 4 1 0 .rlx 0 1) ∧
    onlyAt (microcodeProgram digest) (fun i => (Instr.flow i).1.contains 5) [9] = true ∧
    onlyAt (microcodeProgram digest) (sameKind (.mac 0 0 0 0)) [] = true ∧
    onlyAt (microcodeProgram digest) (sameKind (.crypto 0 none 0 none)) [] = true ∧
    (microcodeProgram digest)[10]? = some (.arith .eq 7 5 2) ∧ (microcodeProgram digest)[11]? = some (.branch 7 13) ∧
    (microcodeProgram digest)[13]? = some (.store 0 1 4 .rlx 0 1 none) ∧
    entersOnlyFrom (microcodeProgram digest) 13 13 [11] = true ∧
    onlyAt (microcodeProgram digest) (sameKind (.pick 0 0)) [3, 4] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.LibAB
