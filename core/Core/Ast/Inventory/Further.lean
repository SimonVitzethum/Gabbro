module

public import Core.Ast.Inventory.Entry

@[expose] public section

namespace Gabbro.Core.Inventory

/-- The additional source and authority forms of M6F. -/
def further : List SurfaceForm :=
[
  ⟨"further.async.function", "An async function with its ordinary contract and explicit suspension points", ⟨"dokumente/PLAN-COMPILER-READY.md", "S8"⟩, .m6f⟩,
  ⟨"further.async.await", "Await a child call or a stored future", ⟨"dokumente/PLAN-COMPILER-READY.md", "S8"⟩, .m6f⟩,
  ⟨"further.async.join", "Join futures, including heterogeneous child results", ⟨"dokumente/PLAN-COMPILER-READY.md", "S8"⟩, .m6f⟩,
  ⟨"further.async.select", "Select a ready future and cancel the losers", ⟨"dokumente/PLAN-COMPILER-READY.md", "S8/O22"⟩, .m6f⟩,
  ⟨"further.async.cancel", "Cancel explicitly and release the saved state under its contract", ⟨"dokumente/PLAN-COMPILER-READY.md", "S8/O22"⟩, .m6f⟩,
  ⟨"further.async.spawn", "Spawn a task by transferring ownership of a future", ⟨"dokumente/PLAN-COMPILER-READY.md", "S8"⟩, .m6f⟩,
  ⟨"further.async.blockOn", "Run a future to completion through the executor", ⟨"dokumente/PLAN-COMPILER-READY.md", "S8"⟩, .m6f⟩,
  ⟨"further.async.executor", "Task queues, worker threads, wakeups, timers and readiness bindings", ⟨"dokumente/PLAN-COMPILER-READY.md", "S8"⟩, .m6f⟩,
  ⟨"further.internal.index", "Statically checked internal index, slot, length and range access", ⟨"dokumente/PLAN-COMPILER-READY.md", "S9"⟩, .m6f⟩,
  ⟨"further.internal.boundary", "Validate an outside value before putting it into internal state", ⟨"dokumente/PLAN-COMPILER-READY.md", "S9"⟩, .m6f⟩,
  ⟨"further.internal.narrow", "Explicit failure path for validation or capacity exhaustion", ⟨"dokumente/PLAN-COMPILER-READY.md", "S9"⟩, .m6f⟩,
  ⟨"further.internal.exit", "Maintain representation guarantees on success, reason and publishing exits", ⟨"dokumente/PLAN-COMPILER-READY.md", "S9"⟩, .m6f⟩,
  ⟨"further.region.scope", "Declare a region whose authority ends at the enclosing block", ⟨"dokumente/PLAN-COMPILER-READY.md", "S10"⟩, .m6f⟩,
  ⟨"further.region.allocate", "Allocate in a scope region with a declared capacity and failure channel", ⟨"dokumente/PLAN-COMPILER-READY.md", "S10"⟩, .m6f⟩,
  ⟨"further.region.exit", "Release the region on normal, loop, return and reason exits", ⟨"dokumente/PLAN-COMPILER-READY.md", "S10"⟩, .m6f⟩,
  ⟨"further.payload.publish", "Publish a plain payload through an atomic release", ⟨"dokumente/PLAN-COMPILER-READY.md", "B12"⟩, .m6f⟩,
  ⟨"further.payload.await", "Acquire a plain payload through the confirming atomic observation", ⟨"dokumente/PLAN-COMPILER-READY.md", "B12"⟩, .m6f⟩,
  ⟨"further.writer.invariant", "Declare an intermediate invariant inside a running writer", ⟨"dokumente/PLAN-COMPILER-READY.md", "B14"⟩, .m6f⟩,
  ⟨"further.writer.mask", "Exclude handler observation of a writer's broken state by a checked mask", ⟨"dokumente/PLAN-COMPILER-READY.md", "B14"⟩, .m6f⟩,
  ⟨"further.domain.declaration", "Declare a guest, process or compartment isolation domain", ⟨"dokumente/PLAN-COMPILER-READY.md", "B18"⟩, .m6f⟩,
  ⟨"further.domain.channel", "Declare an authority-tracked channel between domains", ⟨"dokumente/PLAN-COMPILER-READY.md", "B18"⟩, .m6f⟩,
  ⟨"further.fault.envelope", "Select a fault envelope row of the platform", ⟨"dokumente/PERFECT-MODEL.md", "§2.5 and PLAN B32"⟩, .m6f⟩,
  ⟨"further.fault.type", "Protected type: values carry a detecting, correcting or authenticating code", ⟨"dokumente/PERFECT-MODEL.md", "§2.5 and PLAN B32"⟩, .m6f⟩,
  ⟨"further.fault.variable", "Protected variable: its storage in memory and spilled is coded", ⟨"dokumente/PERFECT-MODEL.md", "§2.5 and PLAN B32"⟩, .m6f⟩,
  ⟨"further.fault.region", "Protected buffer region: every word coded", ⟨"dokumente/PERFECT-MODEL.md", "§2.5 and PLAN B32"⟩, .m6f⟩,
  ⟨"further.fault.heap", "Protected heap: every allocation and the allocator state coded", ⟨"dokumente/PERFECT-MODEL.md", "§2.5 and PLAN B32"⟩, .m6f⟩,
  ⟨"further.fault.function", "Protected function: redundant execution with its frame and code protected", ⟨"dokumente/PERFECT-MODEL.md", "§2.5 and PLAN B32"⟩, .m6f⟩,
  ⟨"further.fault.block", "Protected block: redundant execution of a statement block", ⟨"dokumente/PERFECT-MODEL.md", "§2.5 and PLAN B32"⟩, .m6f⟩,
  ⟨"further.fault.channel", "The else fault channel of a protected read or comparison", ⟨"dokumente/PERFECT-MODEL.md", "§2.5 and PLAN B32"⟩, .m6f⟩,
  ⟨"further.protocol.declaration", "Declare a message protocol for a channel", ⟨"dokumente/PLAN-COMPILER-READY.md", "B34"⟩, .m6f⟩,
  ⟨"further.protocol.channel", "Session-typed endpoint with send, recv, choose, offer and close", ⟨"dokumente/PLAN-COMPILER-READY.md", "B34"⟩, .m6f⟩,
  ⟨"further.parallel.for", "Deterministic parallel loop with disjoint writes", ⟨"dokumente/PLAN-COMPILER-READY.md", "B35"⟩, .m6f⟩,
  ⟨"further.parallel.block", "Deterministic parallel branches with disjoint writes", ⟨"dokumente/PLAN-COMPILER-READY.md", "B35"⟩, .m6f⟩,
  ⟨"further.parallel.reduce", "Parallel reduction with a decided associativity clause", ⟨"dokumente/PLAN-COMPILER-READY.md", "B35"⟩, .m6f⟩,
  ⟨"further.crypto.key", "Key type with a purpose that never mixes", ⟨"dokumente/PLAN-COMPILER-READY.md", "B36"⟩, .m6f⟩,
  ⟨"further.crypto.nonce", "Linear nonce used at most once per key", ⟨"dokumente/PLAN-COMPILER-READY.md", "B36"⟩, .m6f⟩,
  ⟨"further.crypto.wrap", "The only release of a key: wrapping under another key", ⟨"dokumente/PLAN-COMPILER-READY.md", "B36"⟩, .m6f⟩,
  ⟨"further.crypto.operation", "Use a key only for the purpose of its type, with a single-use nonce", ⟨"dokumente/PLAN-COMPILER-READY.md", "B36"⟩, .m6f⟩,
  ⟨"further.crypto.ctEq", "Constant-time comparison of MAC and signature values; plain equality is refused", ⟨"dokumente/PLAN-COMPILER-READY.md", "B36"⟩, .m6f⟩,
  ⟨"further.crypto.algorithm", "Choose the algorithm at compile time or from a declared allow-list, never from an outside answer", ⟨"dokumente/PLAN-COMPILER-READY.md", "B36"⟩, .m6f⟩,
  ⟨"further.attest.measure", "Record the image hash in the attestation row during boot", ⟨"dokumente/PLAN-COMPILER-READY.md", "B37"⟩, .m6l⟩,
  ⟨"further.attest.quote", "Obtain an attestation quote with an else channel", ⟨"dokumente/PLAN-COMPILER-READY.md", "B37"⟩, .m6l⟩,
  ⟨"further.persistence.migrate", "Crash-atomic migration of a persistent table version", ⟨"dokumente/PLAN-COMPILER-READY.md", "B38"⟩, .m9⟩,
  ⟨"further.privacy.budget", "Declare the privacy budget of a data source", ⟨"dokumente/PLAN-COMPILER-READY.md", "B40"⟩, .m9p⟩,
  ⟨"further.privacy.release", "Release from high data with noise within the budget", ⟨"dokumente/PLAN-COMPILER-READY.md", "B40"⟩, .m9p⟩,
  ⟨"further.time.isolated", "Declare two domains isolated in time with colours and slices", ⟨"dokumente/LOW-LEVEL-SYNTAX-PLAN.md", "§4.21"⟩, .m6f⟩,
  ⟨"further.time.colours", "Frames taken by cache colour, decided per domain", ⟨"dokumente/LOW-LEVEL-SYNTAX-PLAN.md", "§4.21"⟩, .m6f⟩,
  ⟨"further.time.switch", "Switch between domains with time protection", ⟨"dokumente/LOW-LEVEL-SYNTAX-PLAN.md", "§4.21"⟩, .m6f⟩,
  ⟨"further.index.type", "Index type bound to its collection, produced by for, enumerate and indices", ⟨"dokumente/PLAN-COMPILER-READY.md", "U2"⟩, .m6f⟩,
  ⟨"further.slice.length", "Slices with their length in the type; split_at, chunks, windows and zip keep the bounds", ⟨"dokumente/PLAN-COMPILER-READY.md", "U2"⟩, .m6f⟩,
  ⟨"further.perf.offset", "Offset arithmetic on handles: p + k, p - q in one region, slices and strides, every bound decided", ⟨"dokumente/PLAN-COMPILER-READY.md", "F1"⟩, .m6f⟩,
  ⟨"further.perf.vector", "Vector lanes vec<T, n> with lane-wise operations and masked accesses whose bounds are decided", ⟨"dokumente/PLAN-COMPILER-READY.md", "F2"⟩, .m6f⟩,
  ⟨"further.perf.plainView", "Read the bytes of a region as a plain-data type every bit pattern of which is valid", ⟨"dokumente/PLAN-COMPILER-READY.md", "F3"⟩, .m6f⟩,
  ⟨"further.perf.uninit", "Allocate without zeroing; write-before-read per cell range decided by the checker", ⟨"dokumente/PLAN-COMPILER-READY.md", "F4"⟩, .m6f⟩,
  ⟨"further.perf.noOverflow", "Plain machine arithmetic where decided ranges exclude overflow; wrapping and saturating explicit", ⟨"dokumente/PLAN-COMPILER-READY.md", "F5"⟩, .m6f⟩,
  ⟨"further.perf.hint", "Hints without meaning: likely, unlikely, cold, inline, prefetch, non-temporal stores", ⟨"dokumente/PLAN-COMPILER-READY.md", "F6"⟩, .m6f⟩,
  ⟨"further.perf.specialise", "Compile-time parameters specialised; soa, aos and packed layouts with decided alignment", ⟨"dokumente/PLAN-COMPILER-READY.md", "F7"⟩, .m6f⟩]

end Gabbro.Core.Inventory
