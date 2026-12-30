# PLAN-COMPILER-READY — from the model to programs, and to a kernel written in Gabbro

The steps, their order and their gates are those of [PERFECT-MODEL.md](PERFECT-MODEL.md) §8 and stand nowhere else. This
plan holds what a step does not say: which requirement belongs to which step, what is proved of the checker and the
compiler as programs, how cryptography becomes a library, and what follows after the deployed compiler. Forms are
defined in [SYNTAX.md](SYNTAX.md) alone; a spelling here that differs from it is not syntax.

## 0. The end state

A kernel written entirely in Gabbro, with no assembly anywhere, that boots on x86-64, AArch64 and RISC-V 64 from the
same source, checked and compiled by programs that are proved for every input. What is left to its author is its logic:
the clauses it writes and whatever it wants to prove about itself in Lean
([MODEL-PROGRAM-PROOFS.md](MODEL-PROGRAM-PROOFS.md)).

What may be said after which step (M12, K, E4) is in the first part of PERFECT-MODEL.

## 1. Requirements and their steps

Comments and inventories in `core/` name requirements by the letters and numbers of the first column. A requirement is
kept when the leg or theorem of the third column says it and the step is done.

| Requirement | Form | What says it | Step |
|---|---|---|---|
| substring, bounded `while`, effect groups, tuples, records and arrays as values, building in place (§0, P1) | SYNTAX 4, 5, 7.6, 8 | `lower_correct` | M₀.1 group 1 |
| functions, calls, `dyn`, recursion with a measure (S1, S2, S5) | 7 | X5; bounds of the stack G4 | M₀.0c, M₀.1 group 1 |
| tasks, `await`, `join`, an executor (S8) | 11.9 | a task is a function rewritten into a union of its states; no new step kind, X7 carries the waiting | M₀.1 group 3 |
| state checked without run-time work (S9), scope regions (S10), index types (U2) | 6, 9.2, 10 | `MemorySafe`; §8.3 | M₀.1 group 2 |
| foreign software outside the address space alone (A1, A6) | 12, 12.5 | the outside is free in A and B | M₀.1 group 4 |
| stack depth (B9), memory of functions and domains (B21), availability (B25) | 11.1, 15 | legs G4, budgets, shares | G4 |
| probability (B11), privacy (B40) | 13.2, 22 | `ProbGuarantees`, `gabbro_dp` | M₀.5 |
| plain payloads behind a flag (B12), invariants inside a writer (B14) | 11.3, 11.4 | races, clauses | M₀.1 group 3, M₀.4 |
| waiting bounds, fair locks (B13), progress (B7) | 11.2 | progress legs, X8 | M₀.0c, M₀.5 |
| flow (B15), constant time (B16), speculation (B17), erasure (B26) | 13.1, 13.4 | noninterference, `Erasure` | M₀.4, M₀.5, G3 |
| isolation (B18), time between domains (B41), confinement of components (B42) | 16, 18.4, 21.6 | `confined`, `TimeIsolation`, `gabbro_confined` | G3, G6 |
| real time (B8, B19) | 15 | `WithinBounds` with duration rows | M₀.5, G4 |
| linearizability (B20) | 7.2 clauses with ghost states | clauses over the unit at its linearisation point | M₀.3 |
| crash consistency (B22), migration of stored data (B38) | 10.6 | recovery leg, X15 | M₀.0c, M₀.1 group 2 |
| no use of a stale answer (B23) | 12 | `ToctouFree` | done with M₀.4 |
| no leak (B27) | 10 | `LeakFree` | M₀.4 |
| same behaviour on every target (B28), sequential consistency (B29), determinism (B35) | 11.4, 22.5 | `gabbro_portable`, `gabbro_sc`, `gabbro_deterministic` | M₀.5 |
| modules at run time and their update (B30), re-randomised code (C14) | 18.3 | X24, `Genuine`, the linking theorem | G6 |
| protection against faults (B32), hammering (B44) | 13.5 | `gabbro_faults`, X29 | M₀.1 group 6 |
| accelerators (B33, L19, C12) | 19 | every leg over their contexts, X12, X32 | M₀.0c, M₀.1 group 5, E5 |
| protocols (B34) | 12.3 | `gabbro_compose` | M₀.5 |
| cryptography (B36) | 13.3 and §3 here | [MODEL-CRYPTO.md](MODEL-CRYPTO.md) | M₀.0c, then §3 |
| attestation (B37) | 13.4 | `gabbro_attested` | G6 |
| every configuration (B39, L14) | 5, 21 | `Accepted` over all of them | M₀.3 |
| raw addresses, spaces, frames (L1, L3, L5, L6) | 10.4, 16.2, 16.11 | X16, X24 | M₀.0c, M₀.1 group 4 |
| devices (L2), interrupts (L7), modes and starts (L4, L9, L13), guests (L8, L15), IOMMU (L16), secure worlds (L17), hard timing (L18), firmware (L12) | 16 to 18 | libAB, X6, X14, X26 | M₀.0c, M₀.1 group 4 |
| every refusal explained (U1) | 27 | `checker_explains` | M₀.3, K |
| arithmetic on handles, vectors, views of plain data, buffers that are not cleared, no overflow checks, specialisation (F1 to F7) | 6.6, 9.4, 10.3 | `lower_correct`, facts of GIR | M₀.1 groups 1 and 2, E1 |
| diversified images (C13) | build record | `emit_ok` for every seed | E2 |

A hint for speed (`@inline(.rare)`, a prefetch) changes no meaning: `lower` drops it, and GIR takes it as a wish. A
bound of the stack is always decided or the program is refused; there is no stop at run time for it.

## 2. The three programs

| Program | Written in | Does | Proved |
|---|---|---|---|
| C1 | Gabbro, in the forms of groups 1 and 2 and the calls of a host | reads sources, confirms a certificate, writes the bytes of `translate` | T3 |
| `gpruef` | Gabbro | reads sources, searches, confirms, answers, writes the certificate | K |
| `gkomp` | Gabbro | the same front end and checker, whose facts it uses, GIR, passes, emission by table | E3 |

**What is proved of each, once and for every input:** it ends within its step limit; what it writes is a function of
what it reads (no address, order of a table or time enters the output); and it computes what its line of PERFECT-MODEL
§8.4 says. The first versions have one thread. A later version with several owes that its result does not depend on the
schedule, which `gabbro_deterministic` gives for parallel blocks.

**Where the search stands.** Which proof the checker looks for, in which order and how long is free and may be changed
any day ([CLAUSE-SEARCH.md](CLAUSE-SEARCH.md)); nothing of it is proved but that it ends. What it finds is taken by
`confirm`, what it refutes is evaluated.

**What tests are for.** Programs that cover every rule, runs of the rows of a table on processors, and measured times
find faults early and say what no proof can say: whether a processor does what its table says, and how fast it is. No
theorem has a test as a premise, and nothing checks a single output of a proved program. That the end compiler writes
itself again byte for byte is looked at, and follows from its theorem.

**Speed.** Minimum: every workload class reaches the faster of `gcc -O3` and `clang -O3` on the same machine with the
same semantics (no `-ffast-math`), on x86-64 and AArch64; the compiler itself is one of the workloads. No claim before
it is measured on hardware ([MACHINE-IR-PLAN.md](MACHINE-IR-PLAN.md) §13). C1 may be slow. Where a bit-identical result
and speed conflict and the program has not written the exact form or order, speed wins within the declared bound
([SYNTAX.md](SYNTAX.md) 6.3).

## 3. Cryptography as a library

The language keeps what no library can give: labels, constant time, erasure, declared releases, keys as a kind of
memory, draws, and single instructions of the processor. Everything that has a name in the science of ciphers becomes
ordinary Gabbro in `std`, checked like every program. The leg is general ([MODEL-CRYPTO.md](MODEL-CRYPTO.md)), so a
program may bring a cipher of its own under the same rules, and `std` has no rights that it does not have.

### 3.1 What stays and what moves

| Stays in the language | Moves to `std.crypto` |
|---|---|
| `secret[T]`, levels, `@constant_time`, `select`, channels of the hardware | `Sealer`, `Opener`, `Sealing`, AES-GCM, ChaCha20-Poly1305, `nonce` |
| `declare … reveal(...)` with one more kind, `key[P]` for any purpose `P`, `fresh[T]` | `exchange_*`, `session_secret`, `Side`, `extract`, `expand`, `traffic_keys` |
| `erase`, erasure at every end | `tag`, `sign`, `hash`, `wrap`, `tag_context`, their fixed costs |
| `random.fill`, `random.key`, `random.public` | sectors: XTS for disks that others wrote, a form of its own for new ones (3.6) |
| `cipher` rounds, hash rounds, `carryless_multiply` in `simd` and `bits`, as total functions | `signed_question`, `wait_signed`: a question whose carrier tags |
| `@opaque(.linear)`; the rows `noRestore`, `freshRandom`, and the family `hard` | `attest.verify` (the quote itself stays a question to the unit) |

### 3.2 The declared release

```gabbro
declare sealing: reveal(
    from_level: .secret, to_level: .public,
    by: Sealer.seal, uses: key[Seal[A]],
    number: .once, most: 1 << 32, size: A.MOST,
    is: aes_gcm.sealed, rests_on: hard.indistinguishable(aes_gcm.sealed)
);
```

- `by:` names the function whose body is the use; only there `k.words()` reads the key, and what is computed from it has
  the level `.key`, which stands above every declared level and which no domain, party or channel has.
- `is:` names a function for clauses, the definition of the cipher, without tables and shared by every implementation.
  At the end of the body `sealing.reveal(&mut sealed)` is accepted when the checker decides that `sealed` holds what
  `is:` gives from key, number and text, normally by an `ensures` of the function that computed it. It costs nothing at
  run time. A use that is given up, as after a wrong tag, overwrites its result with zeros and ends the same way.
- `number: .once` asks for an argument `number` and refuses a call that cannot be shown to take one that was not taken;
  it is taken from a private field that only grows. Without it the result has at least the level of the data.
- `known_to:` names a party that may know the keys of this purpose too, because it takes part in an agreement or gets
  the key in a wrap. What is sealed under such a key must be allowed to flow to it. Without `known_to:` nobody but the
  program knows them, and no key of the purpose is shared, wrapped for somebody or derived from one that is.
- `most:` is the number of uses that the row allows with one key, `size:` the bytes of data in one use.
- `apart: true` stands at a release that derives a key when its row says that other data give another key. Without it,
  as for a key out of a wrap, the result opens, tags and derives, and seals nothing; derived twice from the same data it
  is one key, with one purpose and one count of uses.
- `rests_on:` names the row. `hard.indistinguishable(f)`, `hard.unforgeable(f)` and `hard.one_way(f)` are the family of
  rows about functions. The program selects them by using the library; the build report lists each with its function,
  and a policy may forbid one. A row speaks of all releases of a purpose together, since they use one key.
- The declaration may stand in a library. It is not counted among the bits a program reveals, since what it reveals
  tells nothing under its row.

What the library has today is built from this without another form:

| Operation | Releases and keys |
|---|---|
| seal | one use with a number: text of any level in, sealed bytes in the open out |
| open | two uses without a number over the sealed bytes: *genuine* gives one public bit; *text* gives the text at the level of the secret, after the bit was tested |
| tag, sign | one use without a number over public data |
| check a tag | a release of its own whose value is one public bit, *genuine or not*. To reveal the expected tag and compare it in the open would give its sender, through time, a tag for his own text |
| prepared key | round keys and tables are derived once and are a key of their own; `known_to:` and newness pass on |
| start value of the numbers | derived together with the key and part of it; associated data stands before the text in the data of the use |
| wrap, unwrap | a seal whose data is another key, in `carries:`; *genuine* as above, then a derivation without `apart:`. A key out of a wrap (a ticket of TLS) seals after a derivation with a salt |
| exchange | the own half is a `key[Exchange]` with `most: 1`, since two points can give one result; its open half is a use without a number over a constant; the common key is `derive` with the other half as info and `known_to:` the other end |
| expand, extract, traffic keys | `derive` with info and a salt, one derivation for each purpose, never one key cut in two; each direction has its own info, so two ends never count numbers under one key |
| hash | no key and no release: an ordinary total function |

### 3.3 A value drawn in this run

`fresh[T]` is a `T` that the random source of this run wrote and nobody has read. It is linear, its only origin is
`random.fresh::[T]()`, and it is consumed by one of two: `random.key(f)` makes the key of a purpose, `f.publish()` a
`salt[T]`, which everybody may read and nobody may write. `key.derive(..., salt: &s)` borrows one, so a random number
that a hello has sent still serves when the keys are made. So "drawn, and used once" is a type and not a sentence. The
model says the same: a key is made of a draw that nobody has read, a salt of one that nobody has changed. A key is `New`
when it was drawn or derived with a salt in its history; only such a key takes part in a release with `number: .once`. A
key from a file, a disk, a wrap or another program opens, tags and derives.

### 3.4 Purposes and parties as parameters

A purpose is a type, `key[P]` with `pub record Purpose;` of the library that needs it, instead of a name in a closed
union. `Tag[Context]`, `Seal[A]`, `Derive[Label]` are such types, so the compiler tells purposes apart as it tells types
apart, and the purpose goes into the derivation by the number of its name. A party that signs is declared with the
library function that knows how: `declare server: party(signs: SERVER_KEY, by: ed25519.Verify);`, where `Verify` is an
implementation of

```gabbro
pub interface Verifier {
    const KEY: usize;
    const PROOF: usize;
    fn verify(key: &[]u8, data: &[]u8, proof: &[]u8) -> bool;
}
pub interface Tagger[P] { const TAG: usize; fn tag(key: &key[P], data: &[]u8, tag: &out []u8); }
```

### 3.5 What takes the place of the ties outside section 13

| Tie | Becomes |
|---|---|
| `carrier.Header` holds the first bytes of the SHA-256 of a name | FNV-1a of the name in 64 bits, a public number for telling apart and not for safety; two names of a program with one number are refused, and the build record lists them |
| `party(signs: [32]u8)` | `party(signs:, by:)` with a `Verifier` |
| `code.load` checks a signature of a fixed kind | `code.load(image, proof, by: V)` with a `Verifier`; that a module is genuine stays the program's logic (`Genuine`) |
| `attest.quote`, `attest.verify` | the quote is a question to the unit whose row says what it signs; `verify` is a `Verifier` in `std` |
| `protected[T, .authenticated]` | `protected[T, .authenticated(G)]` with a `Tagger`, the key drawn at the start; `std` gives the default |
| core rows and refusals named after algorithms | the family `hard`, and `key-misuse` for a wrong purpose alone |

### 3.6 Order

1. M₀.0c part 2: the leg, `draw`, `use`, `keyLoad`, `reveal`, `keyMake` in the core; the old instructions leave.
2. SYNTAX.md section 13 gets the text of 3.7, with `Verifier` and `Tagger`; sections 12, 16, 18 their new parameters.
3. The definitions of the ciphers as functions for clauses, checked against the published vectors at compile time. An
   exchange is the ladder of its standard. The multiple of the base point in a signature is defined as the sum over the
   digits of the number, as fast code computes it, because its equality with doubling and adding needs that the addition
   of points is associative, which clauses do not reach in reasonable size; the vectors test it.
4. `std.crypto` in Gabbro: rounds of the hardware where the target has them, plain code elsewhere, one definition for
   both. Its steps are statements about values: powers of the key of GHASH and of Poly1305, limbs, prefixes of a hash.
5. The names that programs use today (`crypto.Sealer`, `crypto.tag`, `exchange_begin`) stay the names in `std.crypto`;
   the examples change only where they name a purpose or a party.
6. The old section goes when 4 passes. Until then the checker takes the present forms, whose meaning is an instance of
   the new leg; `key.seal_sector` has none and leaves with step 1.

Step 2 comes only after step 1 is proved: the text follows the model.

**Sectors.** Encrypting in place with the number of the sector (XTS) uses one number again for every new content, and
the leg allows a number once with a key. So `std` opens sectors that others wrote with XTS, since opening takes no
number of its own, and does not write them. What it writes has a format of its own: each start derives a key with a
salt, since a key from a disk seals nothing, and beside each sector stand its number, its tag and which salt was
used, so a changed sector is seen as well. There is no release for repeated numbers.

### 3.7 Sketch of section 13 of SYNTAX.md

> **13.1 Labels** as today, with one level more: `.key`, above every other, for keys and what is computed with them. No
> declaration names it. >
> **13.2 Reveal** as today, with one more row in its table: *`uses: key[P]` | `r.reveal(&mut x)` in the body of `by:` |
> what the function computed with a key, when `x` is what `is:` gives; under the row `rests_on:`*. A `reveal` has
> exactly one of `through:`, `times:`, `values:`, `loss:` and `uses:`. >
> **13.3 Keys.** `key[P]` owns the bytes of a key for the purpose `P`, a type. It is linear, not readable, not
> comparable and lives in a domain of level `.secret`. It comes from `random.key(f)`, from `parent.derive(info, salt:)`
> or from `key.given(bytes)`. Its bytes are read by `k.words()`, in a function that a `reveal` with `uses: key[P]`
> names, and nowhere else [`key-misuse`]. A release with `number: .once` takes only a key that is new in this run
> [`key-misuse`] and a number that the checker shows to be new, normally the private counter beside the key
> [`clause-undecided`]. A key is kept over the run only inside the release of another key that lists it with `carries:`.
>
> ```gabbro
> declare tagging: reveal(from_level: .public, by: mac.tag, uses: key[Mac],
>     is: hmac.value, rests_on: hard.unforgeable(hmac.value));
> pub fn mac.tag(k: &key[Mac], data: &[]u8) -> [32]u8 {
>     let mut t = hmac.run(k.words(), data);
>     return tagging.reveal(&mut t);
> }
> ``` >
> **Drawn values** as in 3.3. **Rows about functions** as in 3.2. **Interfaces** `Verifier` and `Tagger` as in 3.4.
>
> **13.4 Erasure, randomness, attestation** as today, without `attest.verify`. **13.5 Faults** as today, with
> `.authenticated(G)`. >
> Everything else of today's 13.3 is the documentation of `std.crypto`.

## 4. After the deployed compiler: the kernel

The kernel starts when E4 is done and rests on groups 3 and 4 of M₀.1 and on the privileged rows of the table of x86-64.

| Step | Builds | Gate |
|---|---|---|
| N1 | images that boot: UEFI, boot sector, flash with a reset vector; privileged rows, and those of 16 and 32 bits, measured on a bare machine | a Gabbro image starts from each of the three boundaries |
| N2 | the kernel: frames, spaces, threads, interrupts, system calls, one driver of each kind, users that are not trusted | accepted; the theorem that a user process gains a right only by a call that gives it, proved as [MODEL-PROGRAM-PROOFS.md](MODEL-PROGRAM-PROOFS.md) says |
| N3 | further processors, a guest that boots from its own reset, unloading of modules | the same |
| N4 | AArch64 and RISC-V 64 | the same source but for the platform module |

No source holds an instruction or a function that stands for one: every concept of the machine is a form with a rule of
the model (SYNTAX 16, 24), and the compiler generates frames, tables, invalidations and conventions. A number never
grants memory, a device or code; it selects inside authority the code holds. The boundary at which an image begins
(reset, loader, firmware) is an arrival with a declared contract, a row of the platform; moving it back means more code
in Gabbro, never less that is checked.

## 5. Open

1. How large C1 and its certificate become, and so how long the kernel evaluates: measured by step P.
2. How a certificate is found for the first compiler before the end checker exists: any program may do it, the prototype
   included; none is trusted.
