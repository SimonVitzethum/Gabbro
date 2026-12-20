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
  The goal. Model = language: elaborated code and checker are computable functions of the text (guard
  refuses a goal theorem over an uncomputed model). Declarations/start domains/releases/selected rows are
  read from the text by the trusted base (`Decl.Text`); accepted programs declare only listed forms. Text
  fixes what the outside cannot choose: answer labels; durable region (crash ends every cell/handle in
  A/B/S; durable cell recreated by same domain/kind, label flowing from the old, keeps contents); S entry
  code (`declare entry C L`); allowed domain switches (switch clears registers). A executes code
  operationally, B as event graphs without A; every leg over A and B (an error in either shows against
  the other). For every accepted program and hardware choice the selected rows of `catalogue` admit:
  A runs satisfy all A guarantees, release only where declared; A runs read as B executions; B executions
  satisfy all B guarantees, declared memory limits, stored-data labels, clauses, outside clearance, share
  confinement, hold limits, declared releases, typed memory; noninterference at every level (observers:
  outside parties + domains up to the level; what/when they see — domains delay each other unless
  time-partitioned, co-resident shared-timing-cell probes included — as with secrets zero) and probabilistic
  NI over A/B under view-deciding schedulers/outside (`Prob`/`ProbB`); ideal refinement (private stretches
  indivisible) over A/B (`IdealB`); A progress on infinite fair runs (started unended contexts advance:
  synchronise or wait outside; unless crash/forced out), B extension crash/fault-free to a synchronising
  step and fair-chain synchronise/wait/end; SC clock-free program: B as A when outside writes no memory or
  hardware MCA; clock-free portability across same confinement/hash/keyed-hash/key-store/crashes/fault-kinds
  (only durations/transients differ) in A, and B unless only the new choice is MCA (every A run is);
  determinism (same answers + provider decisions, allocation outcomes inputs `InputAt`, up to renaming
  instances, register-nonfaulting hardware; register fault = no answer, clock reading = answer so values
  fixed) in A/B; under policy-valid adversaries (random answers ≤once/ask, fresh payloads at declared
  weights only with row 17 `freshRandom`, else adversary's incl. replaying/correlated): ending/almost-sure/
  expected-steps bounds, differential privacy at declared factor vs view-deciders, guessing ≤ declared
  probability (`Prob` A, `ProbB` B); shares: advance within share of bounded-fair rounds; dual sessions:
  sessions kept where both ends select row 20 (`authenticLink`), no endless cyclic waits on fair system
  runs (`Compose` A, `ComposeB` B); effects only from naming text sites (`Forms` A, `Sites` B); declared
  masked-fault counts honoured in A/B. S (x86-64 subset, independent): program's S code keeps all S-only
  legs (`S.SGoal`) under OSs keeping the text-selected host contract, and runs as meant (`LegsS.SRealises`:
  S↔A exchanges context-by-context in one order, both directions). `NonVacuous`: every breakable A/B/S leg
  (and each other leg) broken by a refused program; every step/event kind occurs accepted; conditional
  premises satisfiable accepted. Assumptions (tier-3 named platform/host duties, PERFECT §7, NOT conjuncts
  of `GabbroGoal`): selected rows; resident memory; no tracing/signals/handlers in a thread; no third party
  changing registers/flags/IP; no counter exposed. Rows 24–27 (`noUndeclaredAccess`,
  `residentPrivate`, `noPhysicalObservation`, `noRestore`) ARE conjuncts: every accepted text selects
  all four; without a row the matching step occurs on A, B and S (effects differ per machine: B shows
  undRead/undWrite/copyOut/physObs/restore as events only, undSet as a step; S splits undSet/undRip).
  Remaining duties beyond row 22 are tier-3 (for S also
  x86-64 runs S instructions as S defines, x86-TSO, transients only `S.Transient`/`S.SState.sampleOf`;
  target rows `hash`/`mac` as `S.SHw` says (`mac`: `lfence` first, no memory write, no key material left,
  clears used registers outside S); image loaded below `2 ^ 32` (no host mapping there); unobserved
  instructions data-independent in time — S observes: every access/transient address, jump direction,
  division operands, unkeyed-hash operands, syscall arguments (output payload under blind contract aside,
  declared release only there) + host-read bytes, non-blind: all other caller registers/flags, and unless
  `dataIndependent` (→ fixed frequency + no value-following prefetch, `hwOkS`, row 5) AND `bufferSamplingOff`
  both selected: all arithmetic/comparison operands, register-move/`setcc` written values, every
  load/store/locked word with its line's words; declared devices act as catalogue programs of their kind
  (`Platform.Devices`, part of row; on S host part), confined to given windows where `confined` names them;
  S: rows `isolated`/`partitioned`/`timingFlush` count for nothing (observations live to core-sharers);
  without `speculationFollowsCode`+`bufferSamplingOff` core-sharers read memory/registers themselves, so
  secret-holders (above-lowest label, random/private question, guessing bound, key) select both (a key adds
  them itself; other secrets: timed NI + privacy/guessing bounds on S only with both); S privacy = all any-
  level observers see incl. loaded words (private answer reaches no loaded word before noise: sums of
  private records registers-only); above-lowest-label questions need blind S contract (else host answer
  seen); host mitigates own BTB/return speculation every entry (`speculationFollowsCode`)),
  selected host contract (authentic links where receiver selects row 20; outside mappings only outside
  durable region, no host/device window on persistent memory; host sees calls, keeps call data itself (no
  observer); memory resident/private outside calls — no compression/merge-equal-pages/swap/dump/other-process
  access, speculative too (host paths via branch/speculative-race/other-loaded code never reach pages/saved
  registers transiently; BTB/return speculation = `speculationFollowsCode` hardware half); saved regs/flags/
  IP private as memory (no `ptrace`/perf/`/proc` reads; transient = that row); no energy/power/current
  exposure; no third-party reg/flag/IP change or handler in thread; single-thread `preempt` stops only
  without row 22 (`noSignals`: none/handler-free, A+B; whole-program signal = crash `Hw.crashes` (row 8
  excludes) or ignored; ends via exit/stop/trap/crash); stop-without-22-without-handles-outside = open work;
  page time/footprint: address only; call time/cache footprint: number, read/filled ranges, stored addrs,
  args, non-blind all caller regs (blind: value-independent), bytes read, input answer+stores (S-shown) —
  not output payload/input answer under blind (`S.SysIO.blind`, contract `1`, payload-alike output answers);
  durable backing free at start (prior/foreign/loader contents, no zero promise; first allocation zeroes;
  recovery invariant for all contents, no pre-first-crash sanitising; outside-region starts zero); only
  program changes it between starts; write-back durable at once (8B atomic power-loss only row 11
  `persistAtomic`, else tear shown by `fault`; offline edits ∉ contract); calls keep `S.SysIO.keeps` regs/
  flags (generic: all but `rax`/`rcx`/`r11`, Linux-like); stop completes/revoke closes-window before return
  zero; division fault ends program; outside grant/share ordered after party's prior acts; memory-reachers
  text-declared only (no other bus master); crash ends host windows (platform resets protection/devices;
  non-durable zero at starts); CPU faults hit data only (`Hw.cpuFaults`: IP/flags/code kept); S register
  faults excluded where row 7 (`hwOkS`→`SHw.cpuFaults=false`, every accepted text: all S access/call via
  register); memory faults never change code/bookkeeping (cells/handles/locks/returns) only row 18
  (`imageIntact`, every accepted text). Machines separate image/bookkeeping from data always (fetch=code
  table; no step writes tables/held-lists/code entries) — row 18 = deployment duty (RX/W^X, IOMMU vs DMA,
  ECC, exact-image loader), claimed by no leg without it; no physical observation beyond machines (power,
  EM, probing, remanence); devices reach memory only via selected rows (queued=drained-visible, row 13
  `dmaCoherent` coherent-immediate, stale translation until row-21 `iommuFlushOnRevoke` flush); fairness
  row 19 always (`Hw.fair`/`fairBound` A/B, `Os.fairSched`/`fairBound` S; unread named assumption; progress
  over fair runs themselves, shares over all-positive-bound fair + fair system runs: A delivery-in-fairness,
  B/S scheduler + stuck/extension delivery duties); outside otherwise free. The legs
  treat release functions as functions only (declared release sends their value). One crypto assumption,
  row 23 (`crypto`, every keyed-op/key-alloc text, never `PlatformOk` premise): hardware keyed hash
  (`Hw.mac`, A/B/S same, target-table row: CPU key store/host key service) reveals nothing of its data;
  keys hardware-generated in `Hw.keyOf`, unreachable by programs/accesses/calls, each hashes one datum only
  (`CryptoHygiene`: nonce-less op = key's one use; released results never compared). Wrap (target row too)
  puts key under another into destination; wrapped-key secrecy = platform instantiation duty (no row-23
  clause, no `Hw` predicate): A/B leave destination words unchanged, as if independent (modelling choice,
  not assumption; no wrap into durable range; hygiene forbids reading/RMW destination or comparing it to a
  different word pre-write — self-comparison excepted, same word twice; divergence unobservable). Unkeyed
  hash releases nothing (dictionary inversion). No `Hw.hash`/`Hw.mac` injectivity (`CryptoOk` carries none),
  no collision-resistance/unforgeability anywhere: register digests truncate to a word (collisions), opponent
  unbounded (a hash/tag-colliding word is a possible event no clause/bound excludes). Digest/tag equality ≠
  authenticity (fused-digest microcode unit installs any collider); genuineness is program logic (`Genuine`).
  Keyed ops (`mac`/`crypto`/`wrap`): key-value-independent time/footprint (durations blind to key). Key store
  volatile: all keys incl. measurement attestation keys fresh per start; verifier learns each start's
  attestation key assumed of such platform (TPM-style: persistent endorsement certifies fresh keys only,
  program-unreachable). Crash closes outside channels (peer restarts session; protocol legs per start).
  Mid-run microcode updates change no row (rows hold before/after). Random source (catalogue entropy/host
  service under contract) fresh only row 17 (`Hw.freshRandom` A/B; S field `Os.freshRandom`, one-sidedly tied
  by `OsOk.freshRandom`: selection ⇒ field, field ⇏ selection): fresh independent draws, ≤1 answer/ask (S:
  ask = call step, `OnceS`), blind decisions draw-independent (`BlindF`/`PickMatch` null payloads in view).
  Declared weights = `random` semantics (draw replaces payload at weights only under row: `expOfF` A,
  `probBF` B, `probSF` S). Accepted random/guessing texts select row 17 (`GabbroGoal`): probabilistic legs
  rest there (NI rests on host keeping answers); without row, all valid/replaying/correlated payloads
  quantified (ending/expected/privacy need no freshness, hold likewise on A/B/S).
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
