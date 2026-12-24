module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: a driver for any device, standard or not. A device that has no program in libAB is an outside
  party of the program (`Decl.outside`, with its clearance): it may do anything with the cells it holds.
  Its hardware row says only whether it is confined (an IOMMU or the host's memory protection keeps it to
  those cells); an unconfined bus master may write any cell, and then no guarantee can hold, so a program
  that enables such a device is refused by the checker.

  A driver talks to the device through a register window it shares with the device (`share`: both hold the
  cell), DMA buffers it shares or maps through the translation engine, an interrupt line of the interrupt
  controller whose cell it shares, and questions and answers where the device sits beyond a bus the host
  owns. Every word the device writes is an outside value: the driver reads it with an atomic access (a
  plain access would race with the device, which the race leg reports), waits for it a bounded number of
  times, and checks it before it uses it as a number with a meaning.

  `driverSetupProgram` creates the register window of `size` words, device memory, and shares it with the device context
  `device`: it allocates with a status register and shares only on success (register `14` nonzero), and
  stops without sharing when the provider refuses the allocation, so the empty handle of a refusal is
  never shared. `driverCommandProgram` writes the command `cmd` to word 0, polls the status word 1 at most
  `limit` times, reads the result word 2 and accepts it only below `bound`; register 11 ends as `1` for an
  accepted result in register 8 and `0` for a timeout or a rejected answer.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- Create the register window and share it with the device, only when the allocation succeeded
    (status register `14` nonzero); on refusal it stops at once and shares nothing. -/
def driverSetupProgram (size device label : Nat) : List Instr :=
  [ .const 0 0, .const 12 size, .const 13 device,
    .allocS 0 14 12 label 3 0 (fun off => if off < size then some (0, 1) else none) false,
    .branch 14 6,
    .stop,
    .share 0 13,
    .stop ]

/-- Issue a command, wait boundedly, and accept only a checked answer. -/
def driverCommandProgram (cmd limit bound : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 9 limit, .const 10 bound, .const 4 cmd,
    .pick 0 0,
    .store 0 0 4 .beforeDevice 0 1 none,
    .const 5 0,
    .load 6 0 1 .afterDevice 0 1,
    .branch 6 15,
    .arith .add 5 5 1,
    .arith .lt 7 5 9,
    .branch 7 9,
    .jump 21,
    .load 8 0 2 .afterDevice 0 1,
    .arith .lt 7 8 10,
    .branch 7 19,
    .jump 21,
    .const 11 1,
    .stop,
    .const 11 0,
    .stop ]

/-- The setup creates one cell and shares it; it does nothing else with authority and talks to no
    outside party. -/
theorem driverSetupProgram_profile (size device label : Nat) :
    (driverSetupProgram size device label).all
      (fun i => Instr.keepsAuthorityButSetsUp i && Instr.quiet i && Instr.handlesWithin 1 i) = true := rfl

/-- The command keeps authority, talks to no outside party beyond the shared window, and uses one handle
    register. -/
theorem driverCommandProgram_profile (cmd limit bound : Nat) :
    (driverCommandProgram cmd limit bound).all
      (fun i => Instr.keepsAuthority i && Instr.quiet i && Instr.handlesWithin 1 i) = true := rfl

/-- Every access of the command to the shared window is atomic: no load or store of it is plain. -/
def Instr.atomicAccess : Instr → Bool
  | .load _ _ _ o _ _ => o.atomic
  | .store _ _ _ o _ _ _ => o.atomic
  | .rmw _ _ _ _ _ o _ _ => o.atomic
  | _ => true

/-- The command reads and writes the device's window only atomically, so the device's writes never race
    with it. -/
theorem driverCommandProgram_atomic (cmd limit bound : Nat) :
    (driverCommandProgram cmd limit bound).all Instr.atomicAccess = true := rfl

end Gabbro.Core.LibAB
