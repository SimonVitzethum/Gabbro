module

public import Core.Trusted.Platform.S.TraceOut

/-
  The host contract: the named assumption about the operating system a program runs under on S. A
  program text selects one contract of the catalogue (`declare os N`), as it selects hardware rows;
  the model supplies none of it, and a number the catalogue does not hold selects none. A contract
  classifies the system calls (inputs, outputs, mappings, thread start/exit/stop, windows); what
  keeping it owes is stated field by field at `OsOk` below.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- A host contract: the classification of the system calls, and the calls that start and end a thread. -/
structure OsContract where
  io : SysIO
  spawnCall : Nat
  exitCall : Nat
  /-- The addresses the operating system backs with persistent memory. -/
  persistent : Nat → Bool := fun _ => false
  /-- The program selects row 17 (`freshRandom`) for its host contract: the host's random service is fresh
      (the text selects it, `Goal.CodeModel.scontract`). -/
  freshRandom : Bool := false
  /-- The program selects row 19 (`fair`) for its host contract: the host's scheduler is fair. -/
  fairSched : Bool := false
  /-- The program selects row 31 (`zeroesFresh`) for its host contract: the host zeroes a fresh range
      it maps (`Os.zeroesMaps`, `OsOk.zeroesMaps`); without it the machine leaves the earlier bytes. -/
  zeroesMaps : Bool := false
  /-- Signals may end a blocking call (`SStep.intr`): the contract excludes them where `false`
      (`OsOk.signalsAgree`). Default `true`. -/
  signals : Bool := true
  /-- The program selects row 28 (`monotonicClock`) for its host contract: the calls `SysIO.times` read the time. -/
  clock : Bool := false
  /-- The ranges the loader maps with the image of the program (`Goal.CodeModel.loaded`). -/
  loaded : List (Nat × Nat) := []

/-- The memory `v` and `v'` agree wherever the call `n` with `args` reads under the contract `c`. -/
def SameReads (c : OsContract) (n : Nat) (args : List Nat) (v v' : Bytes) : Prop :=
  ∀ a b len, c.io.reads n args = some (b, len) → b ≤ a → a < b + len → v a = v' a

/-- A host-history entry with an output call's payload argument, result and stores blanked: what a blind
    host may not learn from the entry. Every other entry stands unchanged. -/
def blindBlankEntry (io : SysIO) (e : Nat × Nat × List Nat × Nat × List Pending) :
    Nat × Nat × List Nat × Nat × List Pending :=
  let (k, n, args, r, ps) := e
  if (io.output n args).isSome = true then
    (k, n, args.mapIdx fun j a => if io.payloadArg n = some j then 0 else a, 0, [])
  else e

/-- Two host histories are blindly alike under `c`: they agree entry by entry once the payload argument,
    the result and the stores of every output entry are blanked (`blindBlankEntry`). A blind host's
    answer may not distinguish blindly alike histories, so a payload can reach no later answer through
    the history either (not only at the call that carries it). -/
def HistBlindEq (c : OsContract) (h h' : HostHist) : Prop :=
  h.map (blindBlankEntry c.io) = h'.map (blindBlankEntry c.io)

/-- The readings of the clock `c` in the start the history `h` ends in, in order. -/
def readings (io : SysIO) (h : HostHist) (c : Nat) : List Nat :=
  h.foldl (fun l e => if e.2.1 = 2 ^ 64 then [] else if io.times e.2.1 = true ∧ e.2.2.1.getD 0 0 = c then
    l ++ [e.2.2.2.1] else l) []

/-- The clock may show `r` after the readings `l`: no less than any of them, and moved by one at least with every `n`
    readings, until it stands at `2 ^ 64 - 1`. -/
def ClockGoes (n : Nat) (l : List Nat) (r : Nat) : Prop :=
  ∀ i v, l[i]? = some v → min (v + (l.length - i) / n) (2 ^ 64 - 1) ≤ r

/-- Every byte of `[a, a + len)` lies in some mapped range (adjacent mappings together cover; a
    range of length 0 is covered). -/
def covered (mapped : List (Nat × Nat)) (a len : Nat) : Bool :=
  (List.range len).all fun i => mapped.any fun p => decide (p.1 ≤ a + i ∧ a + i < p.1 + p.2)

/-- The operating system `os` keeps the contract `c`. -/
structure OsOk (c : OsContract) (os : Os) : Prop where
  /-- Every call is answered. -/
  total : ∀ hist n args view mapped, ∃ r ps, os.answer hist n args view mapped r ps
  /-- Every answer is a word: the operating system returns it in a 64-bit register. -/
  answerWord : ∀ hist n args view mapped r ps, os.answer hist n args view mapped r ps → r < 2 ^ 64
  /-- An input whose read range (if the call reads) is covered by mapped ranges may be answered with
      every word and every content of stores it may make (byte values below 256, as `stores` requires
      of every store), whatever memory holds: the outside chooses the answer, and the operating system
      passes it on. (Where the range is not covered, `faultAnswer` binds the answer instead.) -/
  inputsFree : ∀ hist n args view view' mapped r r' ps ps', (c.io.input n args).isSome →
    os.answer hist n args view mapped r ps →
    (∀ a len, c.io.reads n args = some (a, len) → covered mapped a len = true) →
    r' < 2 ^ 64 → (∀ p ∈ ps', ∀ b ∈ p.bytes, b < 256) →
    (ps'.map (fun p => (p.addr, p.bytes.length)) = ps.map (fun p => (p.addr, p.bytes.length)) ∨ ps' = []) →
    os.answer hist n args view' mapped r' ps'
  /-- Every other answer depends on memory only where the call reads it. -/
  readsOnly : ∀ hist n args v v' mapped r ps, c.io.input n args = none → SameReads c n args v v' →
    os.answer hist n args v mapped r ps →
    os.answer hist n args v' mapped r ps
  /-- The operating system stores only bytes into the range of memory the call names. -/
  stores : ∀ hist n args view mapped r ps, os.answer hist n args view mapped r ps → ∀ p ∈ ps, (∀ b ∈ p.bytes, b < 256) ∧
    p.addr + p.bytes.length ≤ 2 ^ 64 ∧ ∃ a len, c.io.fills n args = some (a, len) ∧ a ≤ p.addr ∧
      p.addr + p.bytes.length ≤ a + len
  /-- Only the start call starts a thread, at the address and with the stack pointer the program passes as
      its first two arguments; each call may fail and start none, whatever equal calls before it did. -/
  spawns : ∀ hist n args e sp, os.spawn hist n args = some (e, sp) →
    n = c.spawnCall ∧ e = args.getD 0 0 ∧ sp = args.getD 1 0
  /-- Exactly the exit call ends the calling thread. -/
  exits : ∀ n, os.exits n = true ↔ n = c.exitCall
  /-- Exactly the stop calls signal a thread, the one their first argument names (a stop that names the
      calling thread has no step: the thread waits for ever, as on A): the call returns at once and the
      signalled thread executes nothing more and stands still once its buffered stores have drained
      (`SStep.stopNow`), as with a signal to another thread (`tgkill`). -/
  stops : ∀ n args k, os.stops n args = some k ↔ c.io.stops n = true ∧ k = args.getD 0 0
  /-- The start call may return any word: the machine returns the index of the thread it starts. -/
  spawnAnswers : ∀ hist n args view mapped r, (os.spawn hist n args).isSome → r < 2 ^ 64 →
    ∃ ps, os.answer hist n args view mapped r ps
  /-- A start call that starts no thread returns `-1` (as a word), which no thread index reaches. -/
  spawnFails : ∀ hist n args view mapped r ps, c.io.spawns n = true → os.spawn hist n args = none →
    os.answer hist n args view mapped r ps →
    r = 2 ^ 64 - 1
  /-- A stop call returns zero. -/
  stopAnswer : ∀ hist n args view mapped r ps, c.io.stops n = true → os.answer hist n args view mapped r ps → r = 0
  /-- A fixed mapping maps at the address the program passes, or fails with an answer that is no success. -/
  mapsFixed : ∀ hist n args view mapped r ps, c.io.fixed n = true → os.answer hist n args view mapped r ps →
    r = args.getD 0 0 → c.io.maps n args r ≠ none
  /-- The operating system backs exactly the addresses the contract names with persistent memory. -/
  persists : ∀ x, os.persistent x = c.persistent x
  /-- Where the output path is blind, the host answers every non-input call alike on blindly alike
      histories (`HistBlindEq`: histories differing only in output payloads and their results and
      stores), at the same view and mapped ranges, and — for an output call — whatever its payload
      in the arguments (the arguments agree at every position but the payload argument; for every
      other call they agree everywhere), so no earlier payload reaches any later answer through
      the history, not even washed through the answer of a non-output call, and no output payload
      shapes its own answer; a payload the host reads from memory is part of the view and may
      still shape the answer. Input calls are exempt: their answer is the outside's to choose
      (under row 17, `freshRandom` binds them instead). -/
  blindAnswers : ∀ hist hist' n args args' view mapped r ps, HistBlindEq c hist hist' → c.io.blind = true →
    (c.io.input n args).isSome = false →
    args.length = args'.length →
    (∀ j, ¬((c.io.output n args).isSome = true ∧ c.io.payloadArg n = some j) → args[j]? = args'[j]?) →
    os.answer hist n args view mapped r ps → os.answer hist' n args' view mapped r ps
  /-- A blind host starts a thread, or refuses it, alike on blindly alike histories. -/
  blindSpawns : ∀ hist hist' n args, HistBlindEq c hist hist' → c.io.blind = true →
    os.spawn hist n args = os.spawn hist' n args
  /-- A call that closes a window returns zero and closes it before it returns: a host whose unmapping may
      fail, or completes later, keeps no contract with a revoke call. -/
  revokeAnswer : ∀ hist n args view mapped r ps, (c.io.revokes n args).isSome = true →
    os.answer hist n args view mapped r ps → r = 0
  /-- A call keeps the registers and the flags the contract says it keeps. -/
  keepsRegs : ∀ n args regs f r, c.io.keeps r = true → os.callRegs n args regs f r = regs r
  keepsFlags : ∀ n args regs f, c.io.keepsFlags = true → os.callFlags n args regs f = f
  /-- The host maps where the contract says it maps, so the machine zeroes exactly those ranges. -/
  mapsAgree : ∀ n args r, os.maps n args r = c.io.maps n args r
  /-- The host's fixed mappings are the contract's. -/
  fixedAgree : ∀ n, os.fixed n = c.io.fixed n
  /-- The calls that block are the contract's: a host blocks an input or output exactly where the contract classifies it
  as blocking, so no host invents or drops a blocking call. -/
  blocksAgree : ∀ n args, os.blocks n args = c.io.blocks n args
  /-- A host-chosen range an answer maps lies apart from every range mapped in this start and not unmapped: the host
    chooses it from the mapped ranges every answer is given, as a kernel chooses a fresh range from its own mappings.
    -/
  disjointMaps : ∀ hist n args view mapped r ps a len a' len', os.answer hist n args view mapped r ps →
    os.maps n args r = some (a, len) → (a', len') ∈ mapped → os.fixed n = true ∨ a + len ≤ a' ∨ a' + len' ≤ a
  /-- Where the contract selects row 17 (`freshRandom`), the host's random service is fresh: it carries the
      field, and an answer to an input is available for every host history, whatever memory and mapped
      ranges the host has seen: the clause is exactly this independence of the answer *relation* from
      the history and everything the run chose before (it names the draw semantics of `drawSF`).
      Unrestricted is only the selection: which available answer a pick carries. Without the
      field the adversary may pick an answer replaying an earlier draw (`probSF` draws nothing; the
      payload is then the host's answer as picked), and the probabilistic legs on S quantify over
      those histories (`ProbGuaranteesS`), as over A and B. -/
  freshRandom : c.freshRandom = true → os.freshRandom = true ∧
    ∀ hist hist' n args view view' mapped mapped' r ps, (c.io.input n args).isSome →
      os.answer hist n args view mapped r ps → os.answer hist' n args view' mapped' r ps
  /-- Where the contract selects row 31 (`zeroesFresh`), the host zeroes fresh ranges it maps
      (`Os.zeroesMaps`): the machine zeroes a fresh range only under this field, so a host that does
      not zero keeps no contract with a text that selects the row. -/
  zeroesMaps : c.zeroesMaps = true → os.zeroesMaps = true
  /-- Where the contract selects row 19 (`fair`), the host owes fair runs with a bound (`Os.fairSched`
      and `0 < Os.fairBound`): the named assumption that real runs are fair (`Fair`, `BoundedFair`),
      as on A and B (`Hw.fair`, `Hw.fairBound`). -/
  fairSched : c.fairSched = true → os.fairSched = true ∧ 0 < os.fairBound
  /-- A blind contract names a payload argument for every output call (otherwise `blindBlankEntry`
      could not blank the payload out of a history entry and `blindAnswers` would not bind). -/
  blindPayload : c.io.blind = true → ∀ n args, (c.io.output n args).isSome → (c.io.payloadArg n).isSome
  /-- A call whose read range is not covered by mapped ranges never sends a byte from unmapped
      memory: it answers `-EFAULT` (the word `2 ^ 64 - 14`) without stores, or a short count
      `r ≤ len` over the covered prefix `[a, a + r)`, again without stores, as Linux may answer a
      partly mapped buffer with a short count instead of `-EFAULT`. -/
  faultAnswer : ∀ hist n args view mapped r ps a len, os.answer hist n args view mapped r ps →
    c.io.reads n args = some (a, len) → covered mapped a len = false →
    (r = 2 ^ 64 - 14 ∧ ps = []) ∨ (r ≤ len ∧ covered mapped a r = true ∧ ps = [])
  /-- Signals end blocking calls exactly where the contract allows them (`SStep.intr`). -/
  signalsAgree : os.signals = c.signals
  /-- No store of a fill lands outside mapped ranges (a fill over unmapped memory stores nothing
      there: `-EFAULT` or a short count, as for reads in `faultAnswer`). -/
  fillFault : ∀ hist n args view mapped r ps, os.answer hist n args view mapped r ps →
    (∃ a len, c.io.fills n args = some (a, len)) →
    ∀ p ∈ ps, covered mapped p.addr p.bytes.length = true
  /-- The host's looks are the contract's, and a look asks a question and never waits: at every look the outside
      chooses whether an answer is there (`SStep.miss`) and which (`inputsFree`), so a program may find none each time,
      and one at any later look. -/
  looksAgree : ∀ n args, os.looks n args = c.io.looks n args ∧
    (c.io.looks n args = true → (c.io.input n args).isSome = true ∧ c.io.blocks n args = false)
  /-- A call takes no mapping but the one the contract says it gives back. A host may refuse with an answer other than
      zero, or answer zero and leave the range mapped (`Os.leavesMapped`); it never hands a range out again that is
      still mapped. -/
  unmapsAgree : ∀ n args, os.unmaps n args = c.io.unmaps n args
  /-- A program that starts has the memory it is loaded with. -/
  loads : os.loaded = c.loaded
  /-- The host waits for a thread to end exactly where the contract says a call does. -/
  awaitsAgree : ∀ n args, os.awaits n args = c.io.awaits n args
  /-- Where the contract selects row 28, no clock goes back within a start, whichever threads read it, and whoever reads
      it again and again sees it move (`ClockGoes`); a start begins it anew. Nothing else is promised of a reading, and
      nothing between two clocks: every thread of a domain that is not isolated reads the clock `0` and an isolated
      domain one of its own (by `Goal.SRealises`: only so S reads what A's clock may show, and A what S may read). -/
  timeForward : c.clock = true → ∃ m, 0 < m ∧ ∀ hist n args view mapped r ps, c.io.times n = true →
    os.answer hist n args view mapped r ps → ClockGoes m (readings c.io hist (args.getD 0 0)) r

/-- The generic contract: call `0` asks the question `rdi` and returns the answer in `rax`; call `1` sends `rdx` on
    channel `rdi` as an answer to question `rsi`, with the memory `[r10, r10 + r8)`; call `2` maps `rdi` bytes at the
    address it returns; call `3` starts a thread at `rdi` with the stack `rsi`; call `4` ends the calling thread; call
    `5` maps `rsi` bytes at the address `rdi`; call `6` opens to party `rdi` a window onto `rdx` bytes at `rsi`,
    writable when `r10` is not zero, and call `7` closes the window of party `rdi` at `rsi`; call `8` signals the
    thread `rdi`, which executes nothing more and stands still once its buffered stores have drained (a
    stop of the calling thread has no step; S blocks per thread, A per context, so a program whose
    threads share a context and stop each other does not run on S as on A, `SRealises`). Every call keeps every
    register but `rax`, `rcx` and `r11`, and the flags (as Linux keeps them on x86-64). A mapping succeeds only with a
    4 KiB-aligned result inside the user range `[2 ^ 32, 2 ^ 47)` (the image lies below it) — 4 KiB ranges by
    definition of this contract, a host with larger pages keeping another contract — and a fixed mapping never
    replaces an earlier one (overlap is refused, `MemSafe`); any other result is a failure, which maps nothing. Call
    `9` asks the question `rdi` and never waits, with `rdx` not zero: with an answer it returns it in `rax` and keeps
    `rdx`, without one it returns zero in both, so `rdx` tells the thread which (a receive that does not wait; the
    receive calls of a given kernel lay their answer down otherwise, and its contract states its own registers). Call
    `10` gives the mapping of `rsi` bytes at `rdi` back whole (`munmap`): answered with zero, it is no longer mapped,
    and the host may map there again; answered with another word, it stays. Call `11` returns once the
    thread `rdi` has ended, by its exit or by a stop (a wait for a thread's exit, or a suspension that returns when the
    thread stands still): only after it does a program that stopped a thread use what it took over from it. Call
    `12` reads the time of the clock `rdi`, where the program selects row 28 (`OsContract.clock`). Call `13` asks for
    the memory behind the `rsi` bytes at `rdi`: answered with zero it is there until the program ends, and any other
    answer refuses it. Every other call is no call of the contract (which `S.EffectsFaithful` refuses). -/
def genericContract : OsContract where
  io :=
    { output := fun n args => if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none
      payloadArg := fun n => if n = 1 then some 2 else none
      argIs := fun n j => ([[1], [1, 1, 1, 2, 1], [1], [2, 2], [], [2, 1], [1, 2, 1, 1], [1, 2], [3], [1, 0, 1],
        [2, 1], [3], [1], [2, 1]].getD n []).getD j 0
      input := fun n args => if n = 0 then some (args.getD 0 0) else if n = 9 ∧ args.getD 2 0 ≠ 0 then
        some (args.getD 0 0) else none
      maps := fun n args r => if (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
          r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47 then some (r, args.getD (if n = 2 then 0 else 1) 0)
        else none
      reads := fun n args => if n = 1 then some (args.getD 3 0, args.getD 4 0) else none
      fills := fun _ _ => none
      mapsKind := fun n _ => n = 2 ∨ n = 5
      fixed := fun n => decide (n = 5)
      grants := fun n args => if n = 6 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0, args.getD 3 0 != 0)
        else none
      revokes := fun n args => if n = 7 then some (args.getD 0 0, args.getD 1 0) else none
      spawns := fun n => decide (n = 3)
      stops := fun n => decide (n = 8)
      blocks := fun n _ => n == 0
      looks := fun n args => decide (n = 9 ∧ args.getD 2 0 ≠ 0)
      unmaps := fun n args => if n = 10 then some (args.getD 0 0, args.getD 1 0) else none
      awaits := fun n args => if n = 11 then some (args.getD 0 0) else none
      times := fun n => n == 12
      commits := fun n args => if n = 13 then some (args.getD 0 0, args.getD 1 0) else none
      pageBytes := 4096 }
  spawnCall := 3
  exitCall := 4
  zeroesMaps := true

/-- The generic contract with a blind output path (`SysIO.blind`): the host hands an output's payload to the
    channel's party only and handles it in time and footprint independent of its value. -/
def blindContract : OsContract := { genericContract with io := { genericContract.io with blind := true } }

/-- The catalogue of host contracts a program text may select: number `0` is the generic contract, number `1`
    the generic contract with a blind output path, and no other number selects one, so a program that names
    another is refused (`Goal.GabbroGoal`). -/
def osCatalogue : Nat → Option OsContract
  | 0 => some genericContract
  | 1 => some blindContract
  | _ => none

/-- The host the generic contract describes, concretely: it answers input calls freely (call `0` blocks until an
    outside act), output calls from their arguments (payload argument excluded) and the bytes of the range it reads —
    with `-EFAULT` (`2 ^ 64 - 14`) and no stores where that range is not covered by mapped ranges — mapping calls `2`
    with a 4 KiB-aligned address at or above `2 ^ 32` ending by `2 ^ 47` that lies apart from every mapped range when
    one exists (the contract maps it), else with zero, spawn calls with any word, fixed-mapping calls with the
    requested address when it maps and with the error `-22` (or `-12` at that address, so no failure reads as success)
    when it does not, a look for an answer with any word, a reading of the time with any word its clock may show
    (`ClockGoes 2`), and every other call with zero; it never stores, starts a thread exactly for the start call at
    the passed entry and stack, exits exactly for the exit call, stops exactly for the stop call naming its first
    argument, and backs no persistent memory. It keeps the generic contract, blind output path included: its output
    answer never reads the payload argument. -/
def genericOs : Os where
  answer := fun hist n args view mapped r ps => ps = [] ∧
    if n = 0 then r < 2 ^ 64
    else if n = 1 then r = if covered mapped (args.getD 3 0) (args.getD 4 0) then
        (args.getD 0 0 + args.getD 1 0 +
        ((List.range (args.getD 4 0)).map (fun i => view (args.getD 3 0 + i))).sum) % 2 ^ 64
      else 2 ^ 64 - 14
    else if n = 2 then (∃ a, 2 ^ 32 ≤ a ∧ a % 4096 = 0 ∧ a + args.getD 0 0 ≤ 2 ^ 47 ∧
        (∀ a' len', (a', len') ∈ mapped → a + args.getD 0 0 ≤ a' ∨ a' + len' ≤ a) ∧ r = a) ∨
      (r = 0 ∧ ¬ ∃ a, 2 ^ 32 ≤ a ∧ a % 4096 = 0 ∧ a + args.getD 0 0 ≤ 2 ^ 47 ∧
        ∀ a' len', (a', len') ∈ mapped → a + args.getD 0 0 ≤ a' ∨ a' + len' ≤ a)
    else if n = 3 then r < 2 ^ 64
    else if n = 5 then r = if (args.getD 0 0 % 4096 = 0 ∧ 2 ^ 32 ≤ args.getD 0 0 ∧
        args.getD 0 0 + args.getD 1 0 ≤ 2 ^ 47) then args.getD 0 0 % 2 ^ 64
      else if args.getD 0 0 = 2 ^ 64 - 22 then 2 ^ 64 - 12 else 2 ^ 64 - 22
    else if n = 9 then r < 2 ^ 64
    else if n = 12 then ClockGoes 2 (readings genericContract.io hist (args.getD 0 0)) r ∧ r < 2 ^ 64
    else r = 0
  spawn := fun _ n args => if n = 3 then some (args.getD 0 0, args.getD 1 0) else none
  exits := fun n => decide (n = 4)
  persistent := fun _ => false
  startRegs := fun _ => 0
  startFlags := ⟨false, false, false, false, false, false⟩
  spawnRegs := fun _ _ _ _ _ => 0
  spawnFlags := fun _ _ _ _ => ⟨false, false, false, false, false, false⟩
  stops := fun n args => if n = 8 then some (args.getD 0 0) else none
  blocks := fun n _ => n == 0
  looks := fun n args => decide (n = 9 ∧ args.getD 2 0 ≠ 0)
  unmaps := fun n args => if n = 10 then some (args.getD 0 0, args.getD 1 0) else none
  awaits := fun n args => if n = 11 then some (args.getD 0 0) else none
  maps := fun n args r => if (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
      r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47 then some (r, args.getD (if n = 2 then 0 else 1) 0)
    else none
  fixed := fun n => decide (n = 5)
  fairSched := true
  fairBound := 1
  freshRandom := true
  zeroesMaps := true

end Gabbro.Core.S
