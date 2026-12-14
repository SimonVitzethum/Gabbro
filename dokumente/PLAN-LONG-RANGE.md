# Long-range plans: generated-program corpus, `async`, self-hosted checker and compiler

## 1. One-off corpus of ALL generated programs

**Goal.** Generate ONCE every valid program and every single-fault refusal up to the largest size bound that fits, over the 16
declarations of the family, store them zstd-compressed in a git SUBMODULE (at most 30 GiB on disk), generated one after another with
low RAM, reused until the next language change.

**Facts.**
- The set of all valid programs is infinite, so "all" means all up to a size bound. Skeletons grow ~10x per size (sizes 2..8:
  2/0/8/56/532/5170/56906). The bound reaching 30 GiB is estimated at size ~10
  (~50-200 bytes per program as a compact G-term encoding, ~30-60 bytes with a trained zstd dictionary).
- **Low RAM:** replace the memoised child tables (which need 2.3 GB at size 8 and exceed 16 GB at size 9) by COUNTING AND UNRANKING
  (functional enumeration of algebraic types, FEAT): a small table counts the terms per (type, context, size); `unrank n` returns the
  n-th term of a size without storing anything. Index ranges are generated independently (parallel, resumable, deterministic,
  constant memory); completeness stays the proved theorem (every term has an index).
- **Speed:** 10^8-10^9 programs need 10^4-10^5 programs/s, so a native parallel run (20 threads).
- **Storage:** shards of ~64 MB per (declaration, size, range) with checksums and a manifest. The submodule remote CANNOT be plain
  GitHub (100 MB file limit, ~5 GB advice): use an own server, a local bare repository, or git-annex/LFS with own storage. Keep the
  submodule WITHOUT history (every language version a fresh repository, the main repo holds only its id), otherwise every
  regeneration adds another 30 GiB to history.
- The manifest carries the hash of the Lean model in `core/` (syntax and `Akzeptiert`): a changed language makes the
  corpus stale.
- Stored are G terms, not source text, until a G-to-source printer exists (measurement needs source text, not G terms).
- This leaves the rule "no regenerable generated files in the repo" in place, because generating is expensive; the
  submodule lives outside the main repo.

## 2. `async fn` and `.await` in the Lean model

**No async form exists:** `awaits` is the acquire side of `publishes` (message passing on an atomic flag), not a suspension;
`stackless` only removes recursion; "async device step" is out of scope (SYNTAX 16.3).

**Design A, not B.** `async fn` is sugar, a VERIFIED transformation into a state machine (a record with a state field and the locals
that live across a `.await`, plus a `poll` function with `match` over the state), built only from existing forms (sums, `match`,
tables, atomics). Machine G stays untouched (layer approach, as for the interrupt mask and the
reader/writer lock). Option B (a suspension step in machine G) is NOT chosen: a saved `GRest` is not a finite data value in memory, so
a future would have to encode it, which is the transformation of A, and B changes the goal.

**To prove in Lean:**
1. a direct-style small-step semantics of `async fn` with suspension and resumption as the specification;
2. the transformation and its refinement (simulation);
3. the safety rules the checker must enforce at every `.await`: values living across it are fields of the state record (explicit
   save, no pointer into a stack: no Pin problem); NO lock held across a `.await` (or only with a rank rule: deadlock hazard);
   unique ownership across the suspension point; bounded cost and budget per `poll`;
4. drop/cancellation of a future and what happens to its resources (open decision).

**Goal statement.** Progress is NOT claimed (wait bounds and fairness are NOT CLAIMED). An `.await` on a future that is never woken is
a wait stop like a flag stop, not an error.

**Prerequisites for a usable runtime:** the ring buffers and lock-free structures of Phase B item 5 (task queue, wakers).

**Order:** (a) an executor library in Gabbro with hand-written state machines from the existing forms (shows where the forms fall
short); (b) `async fn` in the Lean model (estimate 4 000-8 000 lines); (c) parser, checker rules and
the transformation as a lowering.

## 3. Self-hosted checker and compiler

See [`PLAN-SELF-HOSTING.md`](PLAN-SELF-HOSTING.md): checker and compiler written in Gabbro,
every computation in Gabbro, Lean for specification and proof; both tools proved through M and N and logic proofs.
