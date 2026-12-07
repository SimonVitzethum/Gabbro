module

public import Core.Katalog.Rows.LibAB.Protocol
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

/-- The interrupt controller delivers only when an enabled line is pending (pending lines read with acquire
    order), clears the delivered lines before it delivers, and sets the mailbox flag (release) only after it
    wrote the delivered lines. -/
theorem interruptController_protocol :
    interruptControllerProgram[5]? = some (.load 3 0 0 .acq 0 1) ∧
    interruptControllerProgram[7]? = some (.arith .land 5 3 4) ∧ interruptControllerProgram[8]? = some (.branch 5 10) ∧
    entersOnlyFrom interruptControllerProgram 6 8 [5] = true ∧
    entersOnlyFrom interruptControllerProgram 10 14 [8] = true ∧
    entersOnlyFrom interruptControllerProgram 11 13 [10] = true ∧
    interruptControllerProgram[12]? = some (.store 1 0 5 .na 0 1 none) ∧
    interruptControllerProgram[13]? = some (.store 1 1 1 .rel 0 1 none) ∧
    entersOnlyFrom interruptControllerProgram 13 13 [12] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The timer reads the clock only with a deadline set (read with acquire order), raises its line only when
    the clock is not below the deadline, and clears the deadline only after raising the line. -/
theorem timer_protocol (bit : Nat) :
    (timerProgram bit)[5]? = some (.load 2 0 0 .acq 0 1) ∧ (timerProgram bit)[6]? = some (.branch 2 8) ∧
    entersOnlyFrom (timerProgram bit) 6 6 [5] = true ∧ entersOnlyFrom (timerProgram bit) 8 15 [6] = true ∧
    onlyAt (timerProgram bit) (sameKind (.clock 0)) [8] = true ∧
    (timerProgram bit)[9]? = some (.arith .lt 4 3 2) ∧ (timerProgram bit)[10]? = some (.branch 4 5) ∧
    entersOnlyFrom (timerProgram bit) 9 10 [8] = true ∧ entersOnlyFrom (timerProgram bit) 11 15 [10] = true ∧
    (timerProgram bit)[13]? = some (.store 1 0 5 .rel 0 1 none) ∧
    entersOnlyFrom (timerProgram bit) 14 14 [13] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The power controller starts a core only on a request it read nonzero with acquire order, and clears the
    request only after the start. -/
theorem power_protocol (dom : Nat) :
    (powerProgram dom)[3]? = some (.load 2 0 0 .acq 0 1) ∧ (powerProgram dom)[4]? = some (.branch 2 6) ∧
    entersOnlyFrom (powerProgram dom) 4 4 [3] = true ∧ entersOnlyFrom (powerProgram dom) 6 9 [4] = true ∧
    onlyAt (powerProgram dom) (sameKind (.spawn 0 0)) [7] = true ∧
    entersOnlyFrom (powerProgram dom) 8 8 [7] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The random source asks for a value only when the consumer cleared the valid flag (read with acquire
    order), reads the value only after the source answered, and sets the flag (release) only after it wrote the
    value. -/
theorem rng_protocol (q st : Nat) :
    (rngProgram q st)[5]? = some (.load 2 0 1 .acq 0 1) ∧ (rngProgram q st)[6]? = some (.branch 2 5) ∧
    entersOnlyFrom (rngProgram q st) 6 6 [5] = true ∧ entersOnlyFrom (rngProgram q st) 7 16 [6] = true ∧
    onlyAt (rngProgram q st) (sameKind (.ask 0)) [7] = true ∧
    (rngProgram q st)[9]? = some (.msgPresent 13 0) ∧ (rngProgram q st)[10]? = some (.branch 13 12) ∧
    (rngProgram q st)[12]? = some (.msgPayload 3 0) ∧ entersOnlyFrom (rngProgram q st) 12 12 [10] = true ∧
    (rngProgram q st)[13]? = some (.store 0 0 3 .na 0 1 none) ∧
    (rngProgram q st)[14]? = some (.store 0 1 1 .rel 0 1 none) ∧
    entersOnlyFrom (rngProgram q st) 14 14 [13] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The measurement unit acts only on a request it read nonzero with acquire order; it uses the attestation
    key only on the quote path, only as a keyed hash of the register and the caller's nonce, and never
    otherwise (no other use of a key), and publishes a quote only right after it computed it. -/
theorem tpm_protocol (purpose : Nat) :
    (tpmProgram purpose)[7]? = some (.load 6 0 0 .acq 0 1) ∧ (tpmProgram purpose)[8]? = some (.branch 6 10) ∧
    entersOnlyFrom (tpmProgram purpose) 8 8 [7] = true ∧ entersOnlyFrom (tpmProgram purpose) 10 24 [8] = true ∧
    (tpmProgram purpose)[10]? = some (.arith .eq 7 6 1) ∧ (tpmProgram purpose)[11]? = some (.branch 7 19) ∧
    entersOnlyFrom (tpmProgram purpose) 11 11 [10] = true ∧
    entersOnlyFrom (tpmProgram purpose) 12 18 [11] = true ∧ entersOnlyFrom (tpmProgram purpose) 19 24 [11] = true ∧
    (tpmProgram purpose)[13]? = some (.load 9 0 3 .na 0 1) ∧ (tpmProgram purpose)[14]? = some (.hash 8 8 9) ∧
    (tpmProgram purpose)[15]? = some (.mac 8 1 8 purpose) ∧
    onlyAt (tpmProgram purpose) (sameKind (.mac 0 0 0 0)) [15] = true ∧
    onlyAt (tpmProgram purpose) (sameKind (.crypto 0 none 0 none)) [] = true ∧
    onlyAt (tpmProgram purpose) (sameKind (.hash 0 0 0)) [14, 21] = true ∧
    (tpmProgram purpose)[16]? = some (.store 0 5 8 .na 0 1 none) ∧
    entersOnlyFrom (tpmProgram purpose) 16 16 [15] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The persistence unit makes the region durable only on a request it read nonzero with acquire order, and
    clears the request (release) only after the region is durable. -/
theorem persistence_protocol :
    persistenceProgram[4]? = some (.load 2 0 0 .acq 0 1) ∧ persistenceProgram[5]? = some (.branch 2 7) ∧
    entersOnlyFrom persistenceProgram 5 5 [4] = true ∧ entersOnlyFrom persistenceProgram 7 9 [5] = true ∧
    onlyAt persistenceProgram (sameKind (.persist 0)) [7] = true ∧
    persistenceProgram[8]? = some (.store 0 0 0 .rel 0 1 none) ∧
    entersOnlyFrom persistenceProgram 8 8 [7] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The performance counter reads the clock only while enabled (read with acquire order), raises its line
    only when the count reached the threshold, and disables itself only after raising the line. -/
theorem perfCounter_protocol (bit : Nat) :
    (perfCounterProgram bit)[6]? = some (.load 3 0 0 .acq 0 1) ∧ (perfCounterProgram bit)[7]? = some (.branch 3 9) ∧
    entersOnlyFrom (perfCounterProgram bit) 7 7 [6] = true ∧ entersOnlyFrom (perfCounterProgram bit) 9 18 [7] = true ∧
    onlyAt (perfCounterProgram bit) (sameKind (.clock 0)) [9] = true ∧
    (perfCounterProgram bit)[12]? = some (.arith .lt 6 4 5) ∧ (perfCounterProgram bit)[13]? = some (.branch 6 6) ∧
    entersOnlyFrom (perfCounterProgram bit) 13 13 [12] = true ∧
    entersOnlyFrom (perfCounterProgram bit) 14 18 [13] = true ∧
    (perfCounterProgram bit)[16]? = some (.store 1 0 8 .rel 0 1 none) ∧
    entersOnlyFrom (perfCounterProgram bit) 17 17 [16] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The watchpoint unit reads the watched word only while enabled (read with acquire order) and atomically
    (relaxed), and raises its line only when the value changed, after recording the new value. -/
theorem watch_protocol (bit : Nat) :
    (watchProgram bit)[7]? = some (.load 3 0 0 .acq 0 1) ∧ (watchProgram bit)[8]? = some (.branch 3 10) ∧
    entersOnlyFrom (watchProgram bit) 8 8 [7] = true ∧ entersOnlyFrom (watchProgram bit) 10 19 [8] = true ∧
    (watchProgram bit)[11]? = some (.load 5 1 4 .rlx 0 1) ∧
    (watchProgram bit)[13]? = some (.arith .eq 8 5 6) ∧ (watchProgram bit)[14]? = some (.branch 8 7) ∧
    entersOnlyFrom (watchProgram bit) 14 14 [13] = true ∧ entersOnlyFrom (watchProgram bit) 15 19 [14] = true ∧
    (watchProgram bit)[18]? = some (.store 2 0 9 .rel 0 1 none) ∧
    entersOnlyFrom (watchProgram bit) 16 18 [15] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The scrubber reads a data word and its check value (relaxed) only below the size, and logs only a word
    whose check value differs, publishing the count (release) after recording the word. -/
theorem eccScrubber_protocol (size : Nat) :
    (eccScrubberProgram size)[7]? = some (.arith .lt 4 3 9) ∧ (eccScrubberProgram size)[8]? = some (.branch 4 10) ∧
    entersOnlyFrom (eccScrubberProgram size) 8 8 [7] = true ∧
    entersOnlyFrom (eccScrubberProgram size) 10 20 [8] = true ∧
    (eccScrubberProgram size)[10]? = some (.load 5 0 3 .rlx 0 1) ∧
    (eccScrubberProgram size)[11]? = some (.load 6 1 3 .rlx 0 1) ∧
    (eccScrubberProgram size)[13]? = some (.branch 7 19) ∧
    entersOnlyFrom (eccScrubberProgram size) 14 18 [13] = true ∧
    (eccScrubberProgram size)[17]? = some (.store 2 0 8 .rel 0 1 none) ∧
    entersOnlyFrom (eccScrubberProgram size) 15 17 [14] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The flush unit acts only on a request it read nonzero with acquire order; it marks the point the domain
    switch requires only right after erasing the shared timing state, and clears the request after both. -/
theorem timingFlush_protocol (point : Nat) :
    (timingFlushProgram point)[4]? = some (.load 2 0 0 .acq 0 1) ∧
    (timingFlushProgram point)[5]? = some (.branch 2 7) ∧
    entersOnlyFrom (timingFlushProgram point) 5 5 [4] = true ∧
    entersOnlyFrom (timingFlushProgram point) 7 10 [5] = true ∧
    onlyAt (timingFlushProgram point) (sameKind (.erase 0)) [7] = true ∧
    onlyAt (timingFlushProgram point) (sameKind (.mark 0)) [8] = true ∧
    entersOnlyFrom (timingFlushProgram point) 8 8 [7] = true ∧
    entersOnlyFrom (timingFlushProgram point) 9 9 [8] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The microcode unit acts only on a request it read nonzero with acquire order, and installs a version
    only right after using the vendor key on the image. -/
theorem microcode_protocol (purpose : Nat) :
    (microcodeProgram purpose)[6]? = some (.load 3 0 0 .acq 0 1) ∧
    (microcodeProgram purpose)[7]? = some (.branch 3 9) ∧
    entersOnlyFrom (microcodeProgram purpose) 7 7 [6] = true ∧
    entersOnlyFrom (microcodeProgram purpose) 9 13 [7] = true ∧
    onlyAt (microcodeProgram purpose) (sameKind (.crypto 0 none 0 none)) [9] = true ∧
    (microcodeProgram purpose)[11]? = some (.store 0 1 4 .na 0 1 none) ∧
    entersOnlyFrom (microcodeProgram purpose) 10 13 [9] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.LibAB
