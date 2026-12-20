module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemRunsBClass

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Excluded events for `p_mem` over machine B (assignment K3-W2b), factored out of
  `MemGuaranteesB.lean`: an execution whose events all have the classified form
  `BEventFormMem` contains no grant, share, spawn, preemption, context end,
  domain switch, lock acquisition or release, requirement, clause,
  cryptographic step, wrap, constant-time equality, erasure, free,
  quarantine, revocation or protection.
-/
/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_grant {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c d hh a shp, x.event i ≠ some (.grant c d hh a shp) := by
    intro i c d hh a shp hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_share {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c d hh shp, x.event i ≠ some (.share c d hh shp) := by
    intro i c d hh shp hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_spawn {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c c' d, x.event i ≠ some (.spawn c c' d) := by
    intro i c c' d hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_preempt {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c c' hs shp, x.event i ≠ some (.preempt c c' hs shp) := by
    intro i c c' hs shp hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_endCtx {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c shp, x.event i ≠ some (.endCtx c shp) := by
    intro i c shp hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_switch {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c d shp, x.event i ≠ some (.switchDomain c d shp) := by
    intro i c d shp hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_lockAcquire {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c l r, x.event i ≠ some (.lockAcquire c l r) := by
    intro i c l r hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_lockRelease {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c l, x.event i ≠ some (.lockRelease c l) := by
    intro i c l hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_require {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c p, x.event i ≠ some (.require c p) := by
    intro i c p hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_clause {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c holds, x.event i ≠ some (.clause c holds) := by
    intro i c holds hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_crypto {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c key nonce purpose algo dur nf,
      x.event i ≠ some (.crypto c key nonce purpose algo dur nf) := by
    intro i c key nonce purpose algo dur nf hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_wrap {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c key dest, x.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_ctEq {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c a b dur fa fb, x.event i ≠ some (.ctEq c a b dur fa fb) := by
    intro i c a b dur fa fb hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_erase {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c hh, x.event i ≠ some (.erase c hh) := by
    intro i c hh hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_free {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c hh d shp, x.event i ≠ some (.free c hh d shp) := by
    intro i c hh d shp hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_quarantine {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c hh shp, x.event i ≠ some (.quarantine c hh shp) := by
    intro i c hh shp hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_revoke {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c hh shp, x.event i ≠ some (.revoke c hh shp) := by
    intro i c hh shp hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- No event of the excluded kind occurs in an execution classified by `BEventFormMem`. -/
theorem mem_no_protect {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e) :
    ∀ i c hh, x.event i ≠ some (.protect c hh) := by
    intro i c hh hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

end Gabbro.Core.Goal.M1.Inout
