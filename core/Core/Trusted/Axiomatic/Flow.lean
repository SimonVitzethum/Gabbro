module

public import Core.Trusted.Axiomatic.Control

/- The information, secret and time guarantees of machine B: no flow down a channel, cryptographic hygiene, erasure of
secrets, the order of taking a handle back, and budgets. Each is a
  statement over the event graph. The relational guarantees (noninterference, time isolation) compare two runs and are
  stated in `Axiomatic.Secrecy` and `Axiomatic.Timing`.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- No data flows down a channel explicitly: a send keeps the label of its data within its channel; a declared
    release leaves its payload out of its label, as in A. Flow through control is followed by `FlowsKeptB`. -/
def NoDownFlow (x : Execution) : Prop :=
  ∀ i c m ch r a, x.event i = some (.send c m ch r a) → Flows m.label ch

/-- Cryptographic hygiene: no access touches a cell of kind key; a cryptographic operation uses a cell of kind
    key for its own purpose, with an algorithm no outside answer chose, and a nonce from a cell of kind nonce
    whose value no other operation with the same key (base and generation: each creation of a key cell is its
    own key) uses, and without a nonce only as the one operation with that key (a keyed hash is deterministic),
    with a handle the context holds on its nonce cell and the claimed nonce value the value of the update `nf`
    names for that word (zero when it names none, with no certainly surviving update); a wrap takes a key cell
    and writes at the base of a live data cell outside the durable region (not code, no key and no nonce cell),
  through a writable handle the context holds; the key leaves only by wrap; a constant-time comparison reads
  no key cell on either side; key and nonce cells, and the cell a wrap writes, have positive size; and no read
  or persist after a wrap (by index, as in A), nor a comparison of its destination against a different word,
  touches its destination before an update of that word
  (a write, a zeroing allocation or erasure, or a fault); a comparison of the destination against itself is excepted. -/
def CryptoHygiene (x : Execution) : Prop :=
  (∀ i h e a d, x.event i = some (.access h e a d) →
    ∀ n size owner label purpose, x.Created n h.base size h.gen owner label .key purpose → False) ∧
  (∀ i c key nonce purpose algo d nf, x.event i = some (.crypto c key nonce purpose algo d nf) →
    (∃ n size owner label, x.Created n key.base size key.gen owner label .key purpose ∧ 0 < size) ∧ algo = none ∧
    (nonce = none → ∀ j c' key' nonce' purpose' algo' d' nf', j ≠ i →
      x.event j = some (.crypto c' key' nonce' purpose' algo' d' nf') → key'.base ≠ key.base ∨ key'.gen ≠ key.gen) ∧
    ∀ nl v, nonce = some (nl, v) →
      (∃ hn, x.Holds c hn i ∧ hn.base = nl ∧ x.LiveAt i hn.base hn.gen ∧
        ∃ n size owner label p, x.Created n nl size hn.gen owner label .nonce p ∧ 0 < size) ∧
      ((∃ w, nf = some w ∧ x.Updates w nl ∧ x.UpdateValue w v ∧ w < i ∧ ¬ Hb x i w ∧ x.Survives w nl i ∧
        ∀ u, x.Updates u nl → Hb x w u → Hb x u i → ¬ x.SurelySurvives u nl i) ∨
      (nf = none ∧ v = 0 ∧ ∀ u, x.Updates u nl → Hb x u i → ¬ x.SurelySurvives u nl i)) ∧
      ∀ j c' key' nonce' purpose' algo' d' nf', j ≠ i →
        x.event j = some (.crypto c' key' nonce' purpose' algo' d' nf') → key'.base = key.base → key'.gen = key.gen →
        ∀ nl', nonce' ≠ some (nl', v)) ∧
  (∀ i c key dest, x.event i = some (.wrap c key dest) →
    (∃ n size owner label purpose, x.Created n key.base size key.gen owner label .key purpose ∧ 0 < size) ∧
    (∃ b size gen owner label kind purpose n, x.Created n b size gen owner label kind purpose ∧
      b = dest ∧ 0 < size ∧ x.LiveAt i b gen ∧ kind = .data ∧
      ∃ hd, x.Holds c hd i ∧ hd.base = b ∧ hd.gen = gen ∧ hd.write = true) ∧
    (match x.durRegion with
    | some (b, n) => ¬ (b ≤ dest ∧ dest < b + n)
    | none => True)) ∧
  (∀ i c a b dur fa fb, x.event i = some (.ctEq c a b dur fa fb) →
    (∀ n size owner label purpose, x.Created n a.base size a.gen owner label .key purpose → False) ∧
    (∀ n size owner label purpose, x.Created n b.base size b.gen owner label .key purpose → False)) ∧
  (∀ i c key dest j h e a d, x.event i = some (.wrap c key dest) → x.event j = some (.access h e a d) →
    i < j → e.loc = dest → e.kind ≠ .write →
    ∃ k, x.Updates k dest ∧ i < k ∧ k < j) ∧
  (∀ i c key dest j c' a b dur fa fb, x.event i = some (.wrap c key dest) →
    x.event j = some (.ctEq c' a b dur fa fb) → i < j →
    ((a.base = dest ∧ b.base ≠ dest) ∨ (b.base = dest ∧ a.base ≠ dest)) →
    ∃ k, x.Updates k dest ∧ i < k ∧ k < j) ∧
  ((∀ i c key dest j c' h, x.event i = some (.wrap c key dest) → x.event j = some (.persist c' h) →
    i < j → h.base = dest →
    ∃ k, x.Updates k dest ∧ i < k ∧ k < j) ∧
    /- A restore (row 27) is a replay on A and S: it sets the reference state, the control of
      every context and the microarchitectural state back to the snapshot, so the program
      executes the snapshotted steps again, visibly in the run; and it rewinds the key and
      nonce bookkeeping, so a key the snapshot had not used may be used again. On B a restore
      is the hardware event `.restore`, which `CryptoHygiene` forbids in every execution; its
      effect on the contexts is not modelled, since every execution containing it already
      breaks that leg. An execution with a restore is therefore never cryptographically
      hygienic, by the replay and by the hygiene ban alike. -/
  (∀ i, x.event i = some .restore → False))

/-- Erasure: when a context switches out of a domain, every write of secret data (a label above zero) that any context
of that domain made before the switch has been erased before the switch: the word was zeroed after the write and
happens-before the switch (by an erasure of a cell covering it, as in A where race freedom orders an erasure after
the write and before the switch; by a creation covering it that does not keep its contents, or by a fault writing
zero to it, counted by their order in the execution, as A counts them when it clears its record), or a crash lies
between and the word lies outside the durable region. And, as in A (`SecretsErased`), every word a
context of the program wrote into a secret cell of that domain still reached by the newest creation at its base, which
covers the word and is a secret cell of that domain, and every creation at that base since the write that covers the
word keeps its contents, for a creation that does not cover the word neither erases nor keeps it and a creation that
keeps it does not erase — has been overwritten since (an erasure or a creation covering it, or a fault zeroing it), or a
crash came since outside the durable region; this part follows the order of the execution, as A follows its trace.
Outside data carries no secret of the domain. -/
def Erasure (x : Execution) (outside : Ctx → Bool) : Prop :=
  (∀ i c d', x.event i = some (.switchDomain c d') → ∀ d, x.DomainAt c i d →
    ∀ w h e a dur, x.event w = some (.access h e a dur) → e.kind.writes = true → 0 < e.label →
      x.DomainAt e.ctx w d → w < i →
        (∃ z, ((∃ c h, x.event z = some (.erase c h) ∧ x.Covers h e.loc) ∧ Hb x w z ∧ Hb x z i) ∨
          (((∃ c base size gen owner label kind purpose d ly shp, x.event z = some (.alloc c base size gen owner label
              kind purpose d ly shp) ∧ base ≤ e.loc ∧ e.loc < base + size ∧ ¬ x.KeepsAt z) ∨
            x.FreshAt z e.loc ∨
            ∃ v, x.Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i)) ∨
        (x.CrashBetween w i ∧ ∀ b n, x.durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n))) ∧
  ∀ i c d', x.event i = some (.switchDomain c d') → ∀ d, x.DomainAt c i d →
    ∀ w h e a dur, x.event w = some (.access h e a dur) → e.kind.writes = true → outside e.ctx = false → w < i →
      (∃ n size label kind purpose, x.Created n h.base size h.gen d label kind purpose ∧ 0 < label) →
      (∀ u c' size' gen' o' l' k' p' d'' ly' shp, w < u → u < i →
        (x.event u = some (.alloc c' h.base size' gen' o' l' k' p' d'' ly' shp) ∨
          ∃ content, x.event u = some (.allocFresh c' h.base size' gen' o' l' k' p' d'' ly' shp content)) →
          e.loc < h.base + size' → x.KeepsAt u) →
      (∃ u c' size' gen' o' l' k' p' d'' ly' shp, u < i ∧
        (x.event u = some (.alloc c' h.base size' gen' o' l' k' p' d'' ly' shp) ∨
          ∃ content, x.event u = some (.allocFresh c' h.base size' gen' o' l' k' p' d'' ly' shp content)) ∧
          e.loc < h.base + size' ∧ o' = d ∧ 0 < l' ∧
        ∀ u' c'' size'' gen'' o'' l'' k'' p'' d''' ly'' shp', u < u' → u' < i →
          x.event u' ≠ some (.alloc c'' h.base size'' gen'' o'' l'' k'' p'' d''' ly'' shp') ∧
          ∀ content, x.event u' ≠ some (.allocFresh c'' h.base size'' gen'' o'' l'' k'' p'' d''' ly'' shp' content)) →
      (∃ z, (x.Zeroes z e.loc ∨ x.FreshAt z e.loc ∨ ∃ v, x.Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i) ∨
      ((∃ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) ∧ w < k ∧ k < i) ∧
        ∀ b n, x.durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n))

/-- Budgets: for every domain with a budget, the architectural durations (ticks only; a transient
    run's duration charges the timeline and observation time, not a budget, as in A) of any set of
    distinct events that contexts perform while in that domain, with no crash between them, add up
    to at most the budget (a crash restarts the machine, so each start has the whole budget). -/
def BudgetsMet (x : Execution) (budget : Nat → Option Nat) : Prop :=
  ∀ d b, budget d = some b → ∀ is : List Nat, is.Nodup →
    (∀ i j k, i ∈ is → j ∈ is → i < k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) →
    (∀ i, i ∈ is → ∃ e, x.event i = some e ∧ x.DomainAt e.ctx i d) →
    (is.filterMap fun i => (x.event i).map Ev.archDuration).sum ≤ b

end Gabbro.Core.Axiomatic
