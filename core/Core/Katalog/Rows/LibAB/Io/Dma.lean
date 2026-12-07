module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesIo

/-
  libAB: a DMA copy engine as code. The engine is a context of its own. The program hands it three
  handles (a descriptor cell, a source cell and a destination cell) with `grant`; the engine picks them up,
  serves one transfer after another: once the completion word of the descriptor reads clear (acquire order)
  it reads the length from the descriptor with acquire order, copies that many words from source to
  destination and sets the completion word with release order. Every word it touches is
  touched through a handle it holds, so memory safety, race freedom and confinement of the transfer are
  the legs of A and B for this context, and the engine itself never creates, frees, grants or takes
  authority. The hardware row of a DMA engine names this program.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The DMA engine as code; every context running it starts at its first instruction. -/
def dmaCode : Code := Code.ofList dmaProgram fun _ => 0

/-- Every instruction of the DMA engine keeps authority. -/
theorem dmaProgram_keepsAuthority : dmaProgram.all Instr.keepsAuthority = true := rfl

/-- The DMA engine never changes authority: whatever it touches, it touches through the handles the
    program granted it. -/
theorem dmaCode_keepsAuthority {a : Nat} {i : Instr} (h : dmaCode.instr a = some i) :
    Instr.keepsAuthority i = true :=
  ofList_all dmaProgram_keepsAuthority h

end Gabbro.Core.LibAB
