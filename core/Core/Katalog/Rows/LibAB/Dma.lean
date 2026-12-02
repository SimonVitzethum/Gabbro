module

public import Core.Katalog.Rows.LibAB.Link

/-
  libAB: a DMA copy engine as code. The engine is a context of its own. The program hands it three
  handles (a descriptor cell, a source cell and a destination cell) with `grant`; the engine picks them up,
  reads the length from the descriptor with acquire order, copies that many words from source to
  destination and sets the completion word of the descriptor with release order. Every word it touches is
  touched through a handle it holds, so memory safety, race freedom and confinement of the transfer are
  the legs of A and B for this context, and the engine itself never creates, frees, grants or takes
  authority. The hardware row of a DMA engine names this program.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The DMA copy engine. Registers: `0` zero, `1` one, `2` the word index, `3` the length, `4` a test,
    `5` two, `6` the word in transit. Handle registers: `0` descriptor, `1` source, `2` destination. -/
def dmaProgram : List Instr :=
  [ .const 0 0,
    .const 1 1,
    .const 5 2,
    .pick 0 0,
    .pick 1 1,
    .pick 2 5,
    .load 3 0 0 .acq 0 1,
    .const 2 0,
    .arith .lt 4 2 3,
    .branch 4 11,
    .jump 15,
    .load 6 1 2 .na 0 1,
    .store 2 2 6 .na 0 1 none,
    .arith .add 2 2 1,
    .jump 8,
    .store 0 1 1 .rel 0 1 none,
    .stop ]

/-- The DMA engine as code; every context running it starts at its first instruction. -/
def dmaCode : Code := Code.ofList dmaProgram fun _ => 0

/-- An instruction that neither creates, frees, grants, revokes nor widens authority, and starts or
    moves no context. -/
def Instr.keepsAuthority : Instr → Bool
  | .alloc .. | .free _ | .grant .. | .quarantine _ | .revoke _ | .protect .. | .spawn .. | .switchDomain _ => false
  | _ => true

/-- Every instruction of the DMA engine keeps authority. -/
theorem dmaProgram_keepsAuthority : dmaProgram.all Instr.keepsAuthority = true := rfl

/-- The DMA engine never changes authority: whatever it touches, it touches through the handles the
    program granted it. -/
theorem dmaCode_keepsAuthority {a : Nat} {i : Instr} (h : dmaCode.instr a = some i) :
    Instr.keepsAuthority i = true :=
  List.all_eq_true.mp dmaProgram_keepsAuthority i (List.mem_of_getElem? h)

end Gabbro.Core.LibAB
