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

/-- The serial device sends only after it read the send flag (word 1) nonzero with acquire order and clears the
    flag only after the send; it asks the line only when no question is outstanding, reads a received byte only
    after the line answered and the driver cleared the receive flag (word 3, read with acquire order), and
    announces the byte (word 3, release) only after it stored it (word 2). -/
theorem uart_protocol (q st : Nat) :
    (uartProgram q st)[8]? = some (.load 4 0 1 .afterDevice 0 1) ∧ entersOnlyFrom (uartProgram q st) 9 9 [8] = true ∧
    (uartProgram q st)[9]? = some (.branch 4 25) ∧ entersOnlyFrom (uartProgram q st) 25 28 [9] = true ∧
    onlyAt (uartProgram q st) (sameKind (.send 0 0 0 0 false none)) [26] = true ∧
    (uartProgram q st)[27]? = some (.store 0 1 0 .beforeDevice 0 1 none) ∧
    entersOnlyFrom (uartProgram q st) 27 27 [26] = true ∧
    (uartProgram q st)[10]? = some (.branch 14 13) ∧
    onlyAt (uartProgram q st) (sameKind (.ask 0)) [11] = true ∧ entersOnlyFrom (uartProgram q st) 11 11 [10] = true ∧
    (uartProgram q st)[14]? = some (.msgPresent 13 0) ∧ (uartProgram q st)[15]? = some (.branch 13 17) ∧
    entersOnlyFrom (uartProgram q st) 17 19 [15] = true ∧
    (uartProgram q st)[18]? = some (.load 9 0 3 .afterDevice 0 1) ∧ (uartProgram q st)[19]? = some (.branch 9 23) ∧
    (uartProgram q st)[20]? = some (.msgPayload 5 0) ∧ entersOnlyFrom (uartProgram q st) 20 22 [19] = true ∧
    (uartProgram q st)[21]? = some (.store 0 2 5 .rlx 0 1 none) ∧
    (uartProgram q st)[22]? = some (.store 0 3 1 .beforeDevice 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The network card sends only after it read the send request (word 1) nonzero with acquire order and clears
    the request only after the send; it asks the line only when no question is outstanding, reads a frame only
    after the line delivered it, stores it into the ring only while fewer frames are unconsumed than the ring
    holds (the head, word 3, read with acquire order), at the tail modulo the size, and publishes the new tail
    (word 0, release) only after the store. -/
theorem nic_protocol (q st sz : Nat) :
    (nicProgram q st sz)[11]? = some (.load 3 0 1 .afterDevice 0 1) ∧ entersOnlyFrom (nicProgram q st sz) 12 12 [11] =
        true ∧
    (nicProgram q st sz)[12]? = some (.branch 3 35) ∧ entersOnlyFrom (nicProgram q st sz) 35 39 [12] = true ∧
    onlyAt (nicProgram q st sz) (sameKind (.send 0 0 0 0 false none)) [36] = true ∧
    (nicProgram q st sz)[38]? = some (.store 0 1 0 .beforeDevice 0 1 none) ∧
    entersOnlyFrom (nicProgram q st sz) 37 38 [36] = true ∧
    (nicProgram q st sz)[13]? = some (.branch 14 16) ∧
    onlyAt (nicProgram q st sz) (sameKind (.ask 0)) [14] = true ∧ entersOnlyFrom (nicProgram q st sz) 14 14 [13] = true ∧
    (nicProgram q st sz)[17]? = some (.msgPresent 13 0) ∧ (nicProgram q st sz)[18]? = some (.branch 13 20) ∧
    (nicProgram q st sz)[21]? = some (.msgPayload 5 0) ∧ entersOnlyFrom (nicProgram q st sz) 20 21 [18] = true ∧
    (nicProgram q st sz)[23]? = some (.load 11 0 15 .afterDevice 0 1) ∧
    (nicProgram q st sz)[26]? = some (.arith .lt 10 12 9) ∧ (nicProgram q st sz)[27]? = some (.branch 10 29) ∧
    entersOnlyFrom (nicProgram q st sz) 29 32 [27] = true ∧
    (nicProgram q st sz)[30]? = some (.store 1 12 5 .rlx 0 1 none) ∧
    (nicProgram q st sz)[32]? = some (.store 0 0 4 .beforeDevice 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The block device works on an entry only when the slot the environment chose is below the submitted count
    (read with acquire order) and its done word is clear (read with acquire order); the entry of slot `s` lies at
    words `3s + 2` (operation), `3s + 3` (block) and `3s + 4` (done) with `s` the chosen entry modulo the size,
    which register `16` holds as three; it transfers on the path the
    entry's operation selects, stores a read block only after the medium answered, asks questions only at its three
    asks, and sets the entry's done word (release) only after the transfer of the entry and the medium's answer how
    it ended, to a word that tells an error from success. -/
theorem block_protocol (q st sz : Nat) :
    (blockProgram q st sz)[20]? = some (.load 3 0 0 .afterDevice 0 1) ∧
    (blockProgram q st sz)[21]? = some (.arith .lt 5 4 3) ∧
    (blockProgram q st sz)[22]? = some (.branch 5 24) ∧
    entersOnlyFrom (blockProgram q st sz) 21 22 [20] = true ∧
    entersOnlyFrom (blockProgram q st sz) 24 58 [22] = true ∧
    (blockProgram q st sz)[24]? = some (.arith .mod 14 4 15) ∧
    (blockProgram q st sz)[25]? = some (.arith .mul 6 14 16) ∧
    (blockProgram q st sz)[26]? = some (.arith .add 6 6 2) ∧
    (blockProgram q st sz)[27]? = some (.arith .add 10 6 2) ∧
    (blockProgram q st sz)[28]? = some (.load 18 0 10 .afterDevice 0 1) ∧
    (blockProgram q st sz)[29]? = some (.branch 18 13) ∧
    entersOnlyFrom (blockProgram q st sz) 30 58 [29] = true ∧
    (blockProgram q st sz)[30]? = some (.load 9 0 6 .rlx 0 1) ∧
    (blockProgram q st sz)[31]? = some (.arith .add 10 6 1) ∧
    (blockProgram q st sz)[32]? = some (.load 11 0 10 .rlx 0 1) ∧
    onlyAt (blockProgram q st sz) (sameKind (.ask 0)) [13, 34, 47] = true ∧
    onlyAt (blockProgram q st sz) (sameKind (.send 0 0 0 0 false none)) [45] = true ∧
    (blockProgram q st sz)[36]? = some (.msgPresent 13 0) ∧
    (blockProgram q st sz)[37]? = some (.branch 13 39) ∧
    (blockProgram q st sz)[39]? = some (.msgPayload 12 0) ∧
    entersOnlyFrom (blockProgram q st sz) 39 39 [37] = true ∧
    entersOnlyFrom (blockProgram q st sz) 46 46 [41, 43, 45] = true ∧
    entersOnlyFrom (blockProgram q st sz) 47 58 [46] = true ∧
    (blockProgram q st sz)[48]? = some (.take 0 19) ∧
    (blockProgram q st sz)[49]? = some (.msgPresent 13 0) ∧
    (blockProgram q st sz)[50]? = some (.branch 13 52) ∧
    (blockProgram q st sz)[52]? = some (.msgPayload 22 0) ∧
    entersOnlyFrom (blockProgram q st sz) 52 58 [50] = true ∧
    (blockProgram q st sz)[54]? = some (.arith .eq 22 22 0) ∧
    (blockProgram q st sz)[55]? = some (.arith .sub 22 2 22) ∧
    (blockProgram q st sz)[56]? = some (.arith .add 10 6 2) ∧
    (blockProgram q st sz)[57]? = some (.store 0 10 22 .beforeDevice 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The DMA engine starts a transfer only after it read the completion flag clear with acquire order, copies a
    word only while its index is below the length it read with acquire order, and sets the completion flag
    (release) only when the copy loop is left. -/
theorem dma_protocol :
    dmaProgram[6]? = some (.load 7 0 1 .afterDevice 0 1) ∧ dmaProgram[7]? = some (.branch 7 6) ∧
    entersOnlyFrom dmaProgram 8 18 [7] = true ∧
    dmaProgram[8]? = some (.load 3 0 0 .afterDevice 0 1) ∧ dmaProgram[10]? = some (.arith .lt 4 2 3) ∧
    dmaProgram[11]? = some (.branch 4 13) ∧ entersOnlyFrom dmaProgram 11 11 [10] = true ∧
    entersOnlyFrom dmaProgram 13 16 [11] = true ∧ dmaProgram[14]? = some (.store 2 2 6 .rlx 0 1 none) ∧
    entersOnlyFrom dmaProgram 12 12 [11] = true ∧ entersOnlyFrom dmaProgram 17 18 [12] = true ∧
    dmaProgram[17]? = some (.store 0 1 1 .beforeDevice 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.LibAB
