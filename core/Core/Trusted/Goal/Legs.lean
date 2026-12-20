module

public import Core.Trusted.Code
public import Core.Trusted.Platform.Start
public import Core.Trusted.Decl.WellFormed
public import Core.Trusted.Reading
public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Ideal
public import Core.Trusted.Runs.Fair
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Runs.Prob
public import Core.Trusted.Runs.ProbSecure
public import Core.Trusted.Runs.Compose
public import Core.Trusted.Runs.Shared
public import Core.Trusted.Runs.Forms
public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Properties2
public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Axiomatic.ComposeB
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Platform.S.Rules
public import Core.Trusted.Runs.OnS
public import Core.Trusted.Axiomatic.FlowB

/-
  The goal over the trusted base. The model is the language: the code each text elaborates to and the
  checker, both computable functions of the text (the guard refuses a goal theorem over a model that is
  not computed). Declarations, starting domains, releases and selected rows are read from the text
  (`Decl.Text`); accepted programs declare only in listed forms. The text also fixes what the outside
  cannot choose: every answer's label, the durable region (a crash ends every cell/handle in A, B and
  S; the durable cell recreated by the same domain, kind and a label the old flows into keeps its
  contents), each context's entry code on S (`declare entry C L`), and permitted domain changes (a
  switch clears every register). A executes the code operationally, B as event graphs without A; every
  leg is stated over A and over B. For every accepted program and hardware the selected catalogue rows
  (`catalogue`) admit, `GabbroGoal` (`Goal.Statement`) requires: all A guarantees and declared releases
  only; A runs read as B executions; all B guarantees (limits, labels, clauses, clearances, confinement,
  holds, releases, typed memory); noninterference in time at every level and probabilistic
  noninterference over A and B; ideal-run refinement; fair progress over A and B; sequential consistency
  and portability for clock-free programs; determinism (`InputAt`); the probabilistic bounds, privacy and
  guessing bounds (`Prob`/`ProbB`); bounded-fair shares; dual-session systems (`Compose`/`ComposeB`, row
  20); effects from text sites (`Forms`/`Sites`); declared fault masking. (Each conjunct is stated in
  `GabbroGoal`; its assumptions are listed below.)
  The code on S (an independent x86-64 subset) keeps every S leg (`S.SGoal`) under every OS keeping the
  selected host contract, and runs as meant both ways (every S run exchanges with the outside, context
  by context in one order, what some A run does; every A run is done on S). `NonVacuous`: every
  breakable leg over A, B and S and each other leg is broken by some refused program, every step/event
  kind occurs in an accepted run, and conditional legs' premise bundles hold for accepted programs.
  Assumptions: the selected rows, and the host duties below (resident memory; no tracing, signals or
  handlers in a thread; no third party changing a thread's registers/flags/instruction pointer; no
  counter exposed) — tier-3 named assumptions outside the Lean statement (PERFECT-MODEL §7), not
  conjuncts of `GabbroGoal`. On S also: the processor runs S's instructions as S defines them (x86-TSO,
  no transient behaviour beyond `S.Transient`/`S.SState.sampleOf`); `hash`/`mac` rows do what `S.SHw`
  says (a `mac` begins with `lfence`, writes no memory, leaves no key material, clears every register
  outside S it uses); the image loads below `2 ^ 32`; unobserved instructions take data-independent time
  (S observes every access/transient address, jump direction, division operands, unkeyed-hash operands,
  call arguments — an output payload under a blind contract aside, a declared release included only
  there — with host-read bytes and, under a non-blind contract, every other caller register and the
  flags; unless `dataIndependent` (fixed frequency, no value-following prefetch, row 5 via `hwOkS`) and
  `bufferSamplingOff` both hold, also every arithmetic/comparison operand, every value a register move
  or `setcc` writes and every word a load/store/locked instruction moves, with its line's words); a
  declared device acts as its catalogue kind's program (`Platform.Devices`, part of its row; on S part
  of the host, confined to its windows where `confined` names it); on S `isolated`/`partitioned`/
  `timingFlush` count for nothing (S shows every observation live to a core-sharing party); without
  `speculationFollowsCode` and `bufferSamplingOff` a core-sharing party reads memory/registers itself,
  so a program holding a secret (answer above the lowest label, random/private question, guessing bound,
  key) selects both (a key adds them itself; for other secrets S time-noninterference and the
  privacy/guessing bounds hold only with them); S privacy speaks of everything an observer at every
  level sees, loaded words included (a private answer reaches no loaded word before its noise is added);
  every question above the lowest label needs a blind contract on S (else the host's answer is seen);
  the host mitigates its own branch-target/return speculation on every entry (row
  `speculationFollowsCode`). The selected host contract also: keeps dual links authentic where the
  receiver selects row 20; maps memory to outside parties only outside the durable region; sees every
  call and keeps what calls pass it to itself (it is no observer); keeps program memory resident and to
  itself outside calls (no compression/merging/swapping/dumping/access by another process,
  speculatively too — no host conditional-branch, speculative-race or loaded-code path reaches the
  program's pages/saved registers transiently; the host's branch/
  return speculation is the hardware half above); keeps saved registers/flags/instruction pointer to
  itself as it keeps memory (no ptrace/perf/`/proc` architectural reads; transient reads stay with
  `speculationFollowsCode`); exposes no energy/power/current reading; no other party changes a thread's
  registers/flags/ip or runs a handler in it; an outside party may stop one thread at an instruction
  boundary (a `preempt` outside step, handles passing as at a program preempt) only where row 22
  (`noSignals`) fails — with row 22 no single context is stopped and no handler runs there (in A and B
  alike); a program-ending signal is a crash (`Hw.crashes`, excluded by row 8) or ignored; threads end
  by exit/stop calls, a trap or a crash (stopping one thread without row 22 yet without handing its
  handles outside is open work of the model, not this contract); page handling is address-only in
  time/footprint; call time/footprint depends only on the call number, read/filled ranges, stored-to
  addresses, arguments and (non-blind) every caller register (a blind host saves/handles them
  value-independently), bytes read and, of an input, its answer and stored bytes shown to a co-resident
  party, but not an output's payload nor an input's answer under a blind contract (`S.SysIO.blind`,
  contract 1), which also answers an output alike whatever its payload in the arguments, at the same
  view; durable backing contents at a start are free (no start reads zero there by promise; a first
  allocation of the region zeroes its words (no earlier cell there keeps them), and a program carrying a
  declared recovery invariant carries it for every such contents (a sanitising step cannot precede a crash
  at the first step); outside the region a start reads zero), between starts only the program changes them, and
  a completed flush/eviction is durable at once (eight aligned bytes atomic on power failure only under row 11
  `persistAtomic`; without it a crash may tear an aligned word, shown by a `fault` step; an
  offline-edited store is no store of this contract); a call keeps what `S.SysIO.keeps` says (generic:
  all but `rax`/`rcx`/`r11`); a stop completes before returning; a revoke closes its
  window before returning zero; a division fault ends the program; a grant/share to an outside party is
  ordered after everything that party did before . Further: every
  party reaching program memory is text-declared (outside party or device; no other bus master); a
  crash ends every window the host gave an outside party (platform resets memory protection/devices;
  non-durable memory reads zero at every start, as a loader zeroes recycled pages); a processor fault
  hits data only (ip/flags/fetched code keep values, `Hw.cpuFaults`); on S registers do not fault where
  row 7 is selected (`hwOkS` ties `reliableCompute` to `SHw.cpuFaults = false`; every accepted text
  selects it); a memory fault never changes code or runtime bookkeeping (cells with extent/generation/
  kind/label, held handles, held locks, call return addresses) except under row 18 (`imageIntact`,
  `Hw.imageIntact`, selected by every accepted text — ECC etc.; the model keeps bookkeeping outside
  memory so a fault hits only data words, while on S image bytes lie in memory and a fault/outside
  write overwrites them only without the row); no physical observation beyond the machines (power,
  emanation, probing, remanence); a declared device reaches memory only under selected rows (queued
  write visible at drain, coherently at once only under row 13 `dmaCoherent`; through a cached
  translation it may still write after revocation until a flush, only under row 21
  `iommuFlushOnRevoke`); fairness is row 19, selected by every accepted text (`Hw.fair`/`Hw.fairBound`
  on A/B, `Os.fairSched`/`Os.fairBound` on S; the fields are the named assumption, no step reads them;
  legs quantify over fair runs themselves, shares over runs fair with every positive bound, and over fair
  system runs — A with buffer delivery as fairness, B/S scheduler fairness with delivery duties in
  stuck/extension clauses). The outside is otherwise free in all three machines. Legs treat release
  functions as functions: a declared release sends their value. The one cryptographic assumption: a
  hardware keyed hash (`Hw.mac`, same on A/B/S; on S a target-table row — the processor's key store or
  the host's key service) reveals nothing of its data outside; its keys are generated/held by the
  hardware (`Hw.keyOf`) out of every program, access and call reach, each hashing one data only
  (`CryptoHygiene`: a nonceless operation is its key's one use, so no released result is compared
  against another). A wrap puts the key under another key into its destination; that the wrapped key
  reveals neither key is a platform instantiation duty (named with `PlatformOk`), not a predicate on
  `Hw`: A and B leave the destination's words as they are, as if the wrapped key were a value
  independent of the key (a modelling choice, not part of the assumption; no wrap goes into the durable
  range, so hygiene legs forbid reading/RMW the destination's words back or comparing such a word
  against a different word before a write intervenes — comparing a destination word against itself is
  excepted — and the divergence stays unobservable). An unkeyed hash releases nothing (a dictionary
  would invert it). No injectivity of `Hw.hash`/`Hw.mac` is assumed (`CryptoOk` carries none): a digest
  in a register is truncated to a word, so distinct data collide there, and finding a second word with a
  given hash is no part of the statement — a unit installing only what hashes to a fused digest
  (microcode) carries a collision as a possible event, excluded only by a declared probabilistic bound,
  never by `CryptoOk`. A keyed operation (`mac`/`crypto`/`wrap`) takes time and leaves a footprint
  independent of its key's value. The key store is volatile: every key, an attestation key included, is
  fresh at every start; that a verifier learns each start's attestation key (certified under a persistent
  endorsement key no program reaches) is assumed of a platform declaring such a unit. A crash closes every
  outside channel, so a peer begins
  a new session with the restarted program (protocol legs walk each start anew). A microcode update
  during a run changes no row. The random source (catalogue entropy device or host random service, under
  the host contract) is fresh only under row 17 (`Hw.freshRandom` on A/B, `Os.freshRandom` under the
  contract on S, tied by `OsOk.freshRandom`): each answer drawn anew, independent of earlier draws and
  outside choices, at declared weights, each ask answered at most once, shown to no party but the
  program. Every accepted text declaring a random question or guessing bound selects row 17
  (`GabbroGoal`), so the probabilistic legs (ending, expected steps, guessing, over A/B/S) rest on the
  selected row there, as noninterference rests on the host keeping answers to itself; without the row
  they quantify over every source, replaying ones included.
-/
@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- What the model of the language supplies: for every program text, the code it elaborates to, and the
    checker, both functions computed from the text. The declarations, the starting domains and the selected
    rows are not supplied by the model: the trusted base reads them from the text itself (`Decl.Text`). -/
structure CodeModel where
  /-- The code a program text elaborates to, before the declared devices are placed. -/
  elaborate : String → Code
  /-- The checker: it decides every program text. -/
  accepts : String → Bool
  /-- The site of the text that each code address performs, if any (`Forms`). -/
  siteOf : String → Nat → Option Nat
  /-- The program rules of the translation to machine S, over forms that are pieces of the text (`S.Rules`). -/
  srules : S.Rules
  /-- The loader of the model: from a code and a boot input to a start state with its entry
      controls, or failure. `GabbroGoal` judges this field (`LoaderOkFreeCtl`): the canonical
      loader delivers every declared start unchanged with the free entry controls. -/
  loadFree : Code → (Ctx → Domain) → Option (Nat × Nat) → (Loc → Nat) →
    Option (State × (Ctx → Ctl)) := Gabbro.Core.Ref.canonicalLoaderFreeCtl

end Gabbro.Core.Goal
