module

public import Core.Trusted.Platform.S.Trace

/-
  The host contract: the named assumption about the operating system a program runs under on S. A program
  text selects one contract of the catalogue (`declare os N`), as it selects hardware rows; the model of the
  language supplies none of it. A contract says which system calls are inputs, outputs, mappings of memory, the
  start of a thread and the exit of a thread, and an operating system keeps it when it answers every call,
  stores only into the memory the call names, starts a thread only for the start call and at the address the
  program passes, and ends the calling thread exactly for the exit call.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- A host contract: the classification of the system calls, and the calls that start and end a thread. -/
structure OsContract where
  io : SysIO
  spawnCall : Nat
  exitCall : Nat

/-- The operating system `os` keeps the contract `c`. -/
structure OsOk (c : OsContract) (os : Os) : Prop where
  /-- Every call is answered. -/
  total : ∀ n args view, ∃ r ps, os.answer n args view r ps
  /-- The operating system stores only into the range of memory the call names. -/
  stores : ∀ n args view r ps, os.answer n args view r ps → ∀ p ∈ ps, ∃ a len,
    c.io.fills n args = some (a, len) ∧ a ≤ p.addr ∧ p.addr + p.bytes.length ≤ a + len
  /-- A thread starts only for the start call, at the address the program passes as the first argument. -/
  spawns : ∀ n args entry sp, os.spawn n args = some (entry, sp) → n = c.spawnCall ∧ args.head? = some entry
  /-- Exactly the exit call ends the calling thread. -/
  exits : ∀ n, os.exits n = true ↔ n = c.exitCall

/-- The generic contract: call `0` asks the question `rdi` with the answer of label `rsi` in `rax`; call `1`
    sends `rdx` on channel `rdi` as an answer to question `rsi`, with the memory `[r10, r10 + r8)`; call `2`
    maps `rdi` bytes at the address it returns; call `3` starts a thread at `rdi` with the stack `rsi`; call
    `4` ends the calling thread. Every other call is a device site of the program or no call of the contract. -/
def genericContract : OsContract where
  io :=
    { output := fun n args => if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none
      input := fun n args => if n = 0 then some (args.getD 0 0, args.getD 1 0) else none
      maps := fun n args r => if n = 2 then some (r, args.getD 0 0) else none
      reads := fun n args => if n = 1 then some (args.getD 3 0, args.getD 4 0) else none
      fills := fun _ _ => none }
  spawnCall := 3
  exitCall := 4

/-- The catalogue of host contracts a program text may select. -/
def osCatalogue : Nat → OsContract := fun _ => genericContract

end Gabbro.Core.S
