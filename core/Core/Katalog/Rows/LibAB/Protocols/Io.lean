module

public import Core.Katalog.Rows.LibAB.Protocol
public import Core.Katalog.Rows.LibAB.Io.Uart
public import Core.Katalog.Rows.LibAB.Io.Nic
public import Core.Katalog.Rows.LibAB.Io.Block
public import Core.Katalog.Rows.LibAB.Io.Dma

/-
  libAB: the protocols of the input and output devices, read off their code. Each is a statement about how
  control moves (`enters_only_from` makes every `entersOnlyFrom` fact a statement about every step of A,
  wherever the device is linked): an outside interaction happens only on the path a flag or count read
  with acquire order selects, and a release store that publishes data is reached only through the store of
  that data.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The serial device sends only after it read the send flag (word 1) nonzero with acquire order, clears
    the flag only after the send, and announces a received byte (word 3, release) only after it stored the
    byte (word 2); it asks the line only on the receive path, and reads the byte only after the line answered. -/
theorem uart_protocol (q st : Nat) :
    (uartProgram q st)[7]? = some (.load 4 0 1 .acq 0 1) ∧ entersOnlyFrom (uartProgram q st) 8 8 [7] = true ∧
    (uartProgram q st)[8]? = some (.branch 4 19) ∧ entersOnlyFrom (uartProgram q st) 19 22 [8] = true ∧
    onlyAt (uartProgram q st) (sameKind (.send 0 0 0 0 false none)) [20] = true ∧
    (uartProgram q st)[21]? = some (.store 0 1 0 .rel 0 1 none) ∧
    entersOnlyFrom (uartProgram q st) 21 21 [20] = true ∧
    onlyAt (uartProgram q st) (sameKind (.ask 0)) [9] = true ∧ entersOnlyFrom (uartProgram q st) 9 18 [8] = true ∧
    (uartProgram q st)[11]? = some (.msgPresent 13 0) ∧ (uartProgram q st)[12]? = some (.branch 13 14) ∧
    (uartProgram q st)[14]? = some (.msgPayload 5 0) ∧ entersOnlyFrom (uartProgram q st) 14 14 [12] = true ∧
    (uartProgram q st)[15]? = some (.store 0 2 5 .na 0 1 none) ∧
    (uartProgram q st)[16]? = some (.store 0 3 1 .rel 0 1 none) ∧
    entersOnlyFrom (uartProgram q st) 16 16 [15] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The network card sends only after it read the send request (word 1) nonzero with acquire order and
    clears the request only after the send; it reads a frame only after the line delivered it, and publishes a
    new receive count (word 0, release) only after it stored the received word into the receive buffer at the
    old count. -/
theorem nic_protocol (q st sz : Nat) :
    (nicProgram q st sz)[8]? = some (.load 3 0 1 .acq 0 1) ∧ entersOnlyFrom (nicProgram q st sz) 9 9 [8] = true ∧
    (nicProgram q st sz)[9]? = some (.branch 3 26) ∧ entersOnlyFrom (nicProgram q st sz) 26 30 [9] = true ∧
    onlyAt (nicProgram q st sz) (sameKind (.send 0 0 0 0 false none)) [27] = true ∧
    (nicProgram q st sz)[29]? = some (.store 0 1 0 .rel 0 1 none) ∧
    entersOnlyFrom (nicProgram q st sz) 28 29 [27] = true ∧
    onlyAt (nicProgram q st sz) (sameKind (.ask 0)) [10] = true ∧ entersOnlyFrom (nicProgram q st sz) 10 25 [9] = true ∧
    (nicProgram q st sz)[12]? = some (.msgPresent 13 0) ∧ (nicProgram q st sz)[13]? = some (.branch 13 15) ∧
    (nicProgram q st sz)[15]? = some (.msgPayload 5 0) ∧ entersOnlyFrom (nicProgram q st sz) 15 15 [13] = true ∧
    (nicProgram q st sz)[21]? = some (.store 1 4 5 .na 0 1 none) ∧
    (nicProgram q st sz)[23]? = some (.store 0 0 4 .rel 0 1 none) ∧
    entersOnlyFrom (nicProgram q st sz) 22 23 [21] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The block device works on an entry only while fewer entries are completed than submitted (the
    submitted count read with acquire order), transfers on the path the entry's operation selects, stores a
    read block only after the medium answered, and publishes the completion count (word 1, release) only
    after the transfer of the entry. -/
theorem block_protocol (q st : Nat) :
    (blockProgram q st)[7]? = some (.load 3 0 0 .acq 0 1) ∧
    (blockProgram q st)[9]? = some (.arith .lt 5 4 3) ∧ (blockProgram q st)[10]? = some (.branch 5 12) ∧
    entersOnlyFrom (blockProgram q st) 8 10 [7] = true ∧ entersOnlyFrom (blockProgram q st) 12 30 [10] = true ∧
    onlyAt (blockProgram q st) (sameKind (.ask 0)) [18] = true ∧
    onlyAt (blockProgram q st) (sameKind (.send 0 0 0 0 false none)) [27] = true ∧
    (blockProgram q st)[20]? = some (.msgPresent 13 0) ∧ (blockProgram q st)[21]? = some (.branch 13 23) ∧
    (blockProgram q st)[23]? = some (.msgPayload 12 0) ∧ entersOnlyFrom (blockProgram q st) 23 23 [21] = true ∧
    (blockProgram q st)[30]? = some (.store 0 1 4 .rel 0 1 none) ∧
    entersOnlyFrom (blockProgram q st) 28 28 [25, 27] = true ∧
    entersOnlyFrom (blockProgram q st) 29 30 [28] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The DMA engine copies a word only while its index is below the length it read with acquire order, and
    sets the completion word (release) only when the copy loop is left. -/
theorem dma_protocol :
    dmaProgram[6]? = some (.load 3 0 0 .acq 0 1) ∧ dmaProgram[8]? = some (.arith .lt 4 2 3) ∧
    dmaProgram[9]? = some (.branch 4 11) ∧ entersOnlyFrom dmaProgram 9 9 [8] = true ∧
    entersOnlyFrom dmaProgram 11 14 [9] = true ∧ dmaProgram[12]? = some (.store 2 2 6 .na 0 1 none) ∧
    entersOnlyFrom dmaProgram 10 10 [9] = true ∧ entersOnlyFrom dmaProgram 15 16 [10] = true ∧
    dmaProgram[15]? = some (.store 0 1 1 .rel 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.LibAB
