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

/-- No data flows down a channel explicitly: a send keeps the label of its data within its channel's level; a declared
    release leaves its payload out of its label, as in A. Flow through control is followed by `FlowsKeptB`. -/
def NoDownFlow (x : Execution) (chan : Nat → Nat) : Prop :=
  ∀ i c m ch r a, x.event i = some (.send c m ch r a) → Flows m.label (chan ch)

/-- Cryptographic hygiene: no access touches a key cell; a crypto operation uses a key cell for its own purpose,
    algorithm chosen by no outside answer, nonce from a nonce cell whose value no other operation with the same key
    (base+gen) uses (without a nonce only the one operation with that key, a tag purpose apart), on a held handle with
    the claimed nonce the value the update `nf` names (the start word if none); a wrap takes a key cell and writes at a
    live data cell outside the durable region (not code/key/nonce) through a held writable handle; the key leaves only
    by wrap; a constant-time comparison reads no key cell; key/nonce/wrap cells have positive size; no read/persist
    after a wrap (by index, as in A), nor comparison of its destination against a different word, touches its
    destination before an event that reconverges that word (`ConvergesAt`, as A's `Step.writeConverges`: a writing
    access, a zeroing or fresh creation, an erasure or a fault; a drain, partial reset or undeclared write update the
    word but do not reconverge it, as in A) (comparison against itself excepted). -/
def CryptoHygiene (x : Execution) : Prop :=
  (∀ i h e a d, x.event i = some (.access h e a d) →
    ∀ n size owner label purpose, x.Created n h.base size h.gen owner label .key purpose → False) ∧
  (∀ i c key nonce purpose algo d nf, x.event i = some (.crypto c key nonce purpose algo d nf) →
    (∃ n size owner label, x.Created n key.base size key.gen owner label .key purpose ∧ 0 < size) ∧ algo = none ∧
    (TagPurpose purpose → nonce = none) ∧
    (nonce = none → ¬ TagPurpose purpose → ∀ j c' key' nonce' purpose' algo' d' nf', j ≠ i →
      x.event j = some (.crypto c' key' nonce' purpose' algo' d' nf') → key'.base ≠ key.base ∨ key'.gen ≠ key.gen) ∧
    ∀ nl v, nonce = some (nl, v) →
      (∃ hn, x.Holds c hn i ∧ hn.base = nl ∧ x.LiveAt i hn.base hn.gen ∧
        ∃ n size owner label p, x.Created n nl size hn.gen owner label .nonce p ∧ 0 < size) ∧
      ((∃ w, nf = some w ∧ x.Updates w nl ∧ x.UpdateValue w nl v ∧ w < i ∧ ¬ Hb x i w ∧ x.Survives w nl i ∧
        ∀ u, x.Updates u nl → Hb x w u → Hb x u i → ¬ x.SurelySurvives u nl i) ∨
      (nf = none ∧ v = x.seedVal nl ∧ ∀ u, x.Updates u nl → Hb x u i → ¬ x.SurelySurvives u nl i)) ∧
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
  (∀ i c a b dur fa fb told, x.event i = some (.ctEq c a b dur fa fb told) →
    (∀ n size owner label purpose, x.Created n a.base size a.gen owner label .key purpose → False) ∧
    (∀ n size owner label purpose, x.Created n b.base size b.gen owner label .key purpose → False)) ∧
  (∀ i c key dest j h e a d, x.event i = some (.wrap c key dest) → x.event j = some (.access h e a d) →
    i < j → e.loc = dest → e.kind ≠ .write →
    ∃ k, x.ConvergesAt k dest ∧ i < k ∧ k < j) ∧
  (∀ i c key dest j c' a b dur fa fb told, x.event i = some (.wrap c key dest) →
    x.event j = some (.ctEq c' a b dur fa fb told) → i < j →
    ((a.base = dest ∧ b.base ≠ dest) ∨ (b.base = dest ∧ a.base ≠ dest)) →
    ∃ k, x.ConvergesAt k dest ∧ i < k ∧ k < j) ∧
  ((∀ i c key dest j c' h, x.event i = some (.wrap c key dest) → x.event j = some (.persist c' h) →
    i < j → h.base = dest →
    ∃ k, x.ConvergesAt k dest ∧ i < k ∧ k < j) ∧
    /- A restore (row 27) is a replay on A and S: it sets the reference state, the control of
      every context and the microarchitectural state back to the snapshot, so the program
      executes the snapshotted steps again, visibly in the run; and it rewinds the key and
      nonce bookkeeping, so a key the snapshot had not used may be used again. On B a restore
      is the hardware event `.restore`, which `CryptoHygiene` forbids in every execution; its
      effect on the contexts is not modelled, since every execution containing it already
      breaks that leg. An execution with a restore is therefore never cryptographically
      hygienic, by the replay and by the hygiene ban alike. A fork (clone) duplicates the
      bookkeeping onto a second branch instead, so both branches may use a key and nonce
      again; `CryptoHygiene` forbids the fork event likewise. -/
  (∀ i, x.event i = some .restore → False)) ∧
  (∀ i, x.event i = some .fork → False)

/-- A life-ending event of handle `h`: a free, a quarantine or a revoke of its cell. -/
def Execution.EndsLife (x : Execution) (i : Nat) (h : Handle) : Prop :=
  (∃ c dur shp, x.event i = some (.free c h dur shp)) ∨
  (∃ c shp, x.event i = some (.quarantine c h shp)) ∨
  (∃ c shp, x.event i = some (.revoke c h shp))

/-- Context `c` runs at event `i` in domain `d`, by index, as A: started, not ended, and in the domain. -/
def Execution.RunsIn (x : Execution) (c : Ctx) (d i : Nat) : Prop :=
  x.StartedAt c i ∧
    (∀ e, e < i → (∃ shp, x.event e = some (.endCtx c shp) ∨ ∃ c₀ hs, x.event e = some (.preempt c₀ c hs shp)) →
      ∃ k, e < k ∧ k < i ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∧ x.domainAtIdx c i = d

/-- The cell at `base` stays at event `i` in the domain `d` that `c` leaves there: another running context of the
    domain (by index, as A) holds a handle of the live cell. The cell is the youngest there: what was written before a
    crash is in the durable cell created again since, which keeps it (`KeepsAt`). -/
def Execution.StaysInDomain (x : Execution) (c : Ctx) (d base i : Nat) : Prop :=
  ∃ c' h size, c' ≠ c ∧ x.RunsIn c' d i ∧ h.base = base ∧ x.cellsAt i base = some (size, h.gen, .live) ∧
    ∃ s, s < i ∧ x.Gives c' h s ∧ ∀ l, s < l → l < i → ¬ x.Loses c' h l
/-- The cell at `base` is at event `i` the durable cell of the domain `d`, left in place: created for `d` with the
    extent of the declared durable region, and live while no context at all (started or not, a device neither) holds a
    handle of it, or freed with no creation at its base since the last crash; by index as A. The end of its last holder
    may leave it so (`NoLeak`), as a crash does; only a creation for the same domain keeps its contents (`KeepsAt`). -/
def Execution.LeftDurable (x : Execution) (d base i : Nat) : Prop :=
  ∃ n size gen label kind purpose st, x.Created n base size gen d label kind purpose ∧ n < i ∧
    x.cellsAt i base = some (size, gen, st) ∧ x.durRegion = some (base, size) ∧
    ((st = .live ∧ ∀ c h s, h.base = base → h.gen = gen → s < i → x.Gives c h s → ∃ l, s < l ∧ l < i ∧ x.Loses c h l) ∨
      (st = .freed ∧ ∃ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) ∧ k < i ∧
        ∀ u size' gen' o l kd p, k < u → u < i → ¬ x.Created u base size' gen' o l kd p))
/-- The domain `d` answers at event `i` for the secret context `c` wrote at `w` into the cell at `base`: the domain of
    `c` in the same start; after a crash the owner of the cell that was the youngest there at the last crash, whoever
    wrote, as only the owner reaches a durable cell again (`KeepsAt`). By index, as A's records go (`ownedSecrets`). -/
def Execution.AnswersFor (x : Execution) (c : Ctx) (w base d i : Nat) : Prop :=
  (x.DomainAt c w d ∧ ∀ k, w < k → k < i → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) ∨
  ∃ k n size gen label kind purpose, (x.event k = some .crash ∨ x.event k = some .crashWarm) ∧ w < k ∧ k < i ∧
    (∀ u, k < u → u < i → x.event u ≠ some .crash ∧ x.event u ≠ some .crashWarm) ∧
    x.Created n base size gen d label kind purpose ∧ n < k ∧
    ∀ u size' gen' o l kd p, n < u → u < k → ¬ x.Created u base size' gen' o l kd p
/-- Erasure: when a context switches out of a domain, every write of secret data (label above zero) that domain answers
    for (`AnswersFor`: its own contexts made it in this start, or it owned the cell at the last crash) before the switch
    into a cell that does not stay there with another context (`StaysInDomain`) and is not the durable cell nobody holds
    (`LeftDurable`) has been erased before it: the word was zeroed after the write and happens-before the switch, or by
    a context that still runs in the domain at the switch and carries the erasure when it leaves (erasure of a covering
    cell, a non-keeping creation covering it, or a fault writing zero, counted by execution order as A counts them), or
    a crash lies between and the word is outside the durable region. And, as in A (`SecretsErased`), every word written
    into a secret cell of that domain still reached by the newest covering creation at its base, all covering creations
    since the write keeping contents (a non-covering creation neither erases nor keeps), has been overwritten since or a
    crash came outside the durable region; this part follows execution order. Outside data carries no secret of the
    domain. The same two clauses, at every life-ending event (a free, a quarantine or a revoke) of a cell, for the
    writes through that cell's handle: the word was zeroed before the cell ends, so no trace of a secret outlives its
    cell; before a free also what an outside party wrote. -/
def Erasure (x : Execution) (outside : Ctx → Bool) : Prop :=
  (∀ i c d' shp, x.event i = some (.switchDomain c d' shp) → ∀ d, x.DomainAt c i d →
    ∀ w h e a dur, x.event w = some (.access h e a dur) → e.kind.writes = true → 0 < e.label →
      x.AnswersFor e.ctx w h.base d i → w < i → ¬ x.StaysInDomain c d h.base i →
      ¬ x.LeftDurable d h.base i →
        (∃ z, ((∃ c' h, x.event z = some (.erase c' h) ∧ x.Covers h e.loc ∧ (Hb x z i ∨ z < i ∧ x.RunsIn c' d i)) ∧
            (Hb x w z ∨ (x.TakenOver e.ctx z ∧ w < z))) ∨
          (((∃ c base size gen owner label kind purpose d ly shp, x.event z = some (.alloc c base size gen owner label
              kind purpose d ly shp) ∧ base ≤ e.loc ∧ e.loc < base + size ∧ ¬ x.KeepsAt z) ∨
            x.FreshAt z e.loc ∨
            ∃ v, x.Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i)) ∨
        (x.CrashBetween w i ∧ ∀ b n, x.durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n))) ∧
  (∀ i c d' shp, x.event i = some (.switchDomain c d' shp) → ∀ d, x.DomainAt c i d →
    ∀ w h e a dur, x.event w = some (.access h e a dur) → e.kind.writes = true → outside e.ctx = false → w < i →
      ¬ x.StaysInDomain c d h.base i → ¬ x.LeftDurable d h.base i →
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
        ∀ b n, x.durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n))) ∧
  (∀ i h, x.EndsLife i h → ∀ w hw e a dur, x.event w = some (.access hw e a dur) →
    e.kind.writes = true → 0 < e.label → hw.base = h.base → hw.gen = h.gen → w < i →
      (∃ z, ((∃ c hh, x.event z = some (.erase c hh) ∧ x.Covers hh e.loc) ∧
          (Hb x w z ∨ (x.TakenOver e.ctx z ∧ w < z)) ∧ Hb x z i) ∨
        (((∃ c base size gen owner label kind purpose d ly shp, x.event z = some (.alloc c base size gen owner label
            kind purpose d ly shp) ∧ base ≤ e.loc ∧ e.loc < base + size ∧ ¬ x.KeepsAt z) ∨
          x.FreshAt z e.loc ∨
          ∃ v, x.Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i)) ∨
      (x.CrashBetween w i ∧ ∀ b n, x.durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n))) ∧
  (∀ i h, x.EndsLife i h → ∀ d, ∀ w hw e a dur, x.event w = some (.access hw e a dur) →
    e.kind.writes = true → (outside e.ctx = false ∨ x.Frees i h.base h.gen) → w < i → hw.base = h.base →
    hw.gen = h.gen →
      (∃ n size label kind purpose, x.Created n hw.base size hw.gen d label kind purpose ∧ 0 < label) →
      (∀ u c' size' gen' o' l' k' p' d'' ly' shp, w < u → u < i →
        (x.event u = some (.alloc c' hw.base size' gen' o' l' k' p' d'' ly' shp) ∨
          ∃ content, x.event u = some (.allocFresh c' hw.base size' gen' o' l' k' p' d'' ly' shp content)) →
          e.loc < hw.base + size' → x.KeepsAt u) →
      (∃ u c' size' gen' o' l' k' p' d'' ly' shp, u < i ∧
        (x.event u = some (.alloc c' hw.base size' gen' o' l' k' p' d'' ly' shp) ∨
          ∃ content, x.event u = some (.allocFresh c' hw.base size' gen' o' l' k' p' d'' ly' shp content)) ∧
          e.loc < hw.base + size' ∧ o' = d ∧ 0 < l' ∧
        ∀ u' c'' size'' gen'' o'' l'' k'' p'' d''' ly'' shp', u < u' → u' < i →
          x.event u' ≠ some (.alloc c'' hw.base size'' gen'' o'' l'' k'' p'' d''' ly'' shp') ∧
          ∀ content, x.event u' ≠ some (.allocFresh c'' hw.base size'' gen'' o'' l'' k'' p'' d''' ly'' shp' content)) →
      (∃ z, (x.Zeroes z e.loc ∨ x.FreshAt z e.loc ∨ ∃ v, x.Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i) ∨
      ((∃ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) ∧ w < k ∧ k < i) ∧
        ∀ b n, x.durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n)))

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
