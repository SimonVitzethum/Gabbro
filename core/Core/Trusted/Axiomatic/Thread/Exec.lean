module

public import Core.Trusted.Axiomatic.Thread

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- `v` is what one word of memory holds. Whatever the outside puts into memory is that, and any such number may be. -/
def IsWord (v : Nat) : Prop := v < 2 ^ 64
/-- `x` is an execution of `code` in B on `hw` from entry controls `t0` and start image `img`/`ua0`. Every context
    follows the code from its start control, again after every crash from a `RestartTCtlOk` control (one other than `0`
    only after a spawn since the last crash; a forced-out one only receives answers until the next crash and, forced out
    between two instructions, its last event before, answers aside, ends an instruction with its touch, is a transient
    run, a hardware register change or a crash). Outside parties write words (a confined one only through held writable
    handles or a stale translation, on its cell's pages; without row 13 queued as `devWrite`; a drain lands the newest
    pending device write at its word or, as `drainDevTo`, any one, without row 11 torn with the old word), touch shared
    timing cells, preempt only without row 22 — but the bus side of a device takes the device over at any time, with its
    handles —, reach no key cell through a live translation, and grant/share only to non-device parties. Faults and
    crashes only as `hw` allows; the runtime holds; handoff is canonical. `img` seeds first reads and the crash image,
    `ua0` the timing fold; an outside access records its cell's slot pair, else free. -/
def ExecutionOfFrom (code : Code) (hw : Hw) (outside device : Ctx → Bool) (clearance : Ctx → Nat)
    (dom0 : Ctx → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat) (x : Execution) : Prop :=
  x.img0 = img ∧ x.ua0 = ua0 ∧ x.WellFormed ∧ x.domain0 = dom0 ∧ Runtime x ∧
    (∀ i l v, x.event i = some (.fault l v) → hw.faults = true ∨ hw.stableHw = false) ∧
  (∀ i l v, x.event i = some (.undRead l v) → hw.noUndeclaredAccess = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64) ∧
  (∀ i l v, x.event i = some (.undWrite l v) → (hw.noUndeclaredAccess = false ∨ hw.deviceReadsQuiet = false ∧
    DeviceWord x.event i l) ∧ l < 2 ^ 64 ∧ IsWord v) ∧
  (∀ i c pc r v h npc, x.event i = some (.undSet c pc r v h npc) →
    hw.noUndeclaredAccess = false ∧ outside c = false ∧ v < 2 ^ 64 ∧ npc < 2 ^ 64) ∧
  (∀ i c r v, x.event i = some (.undRegRead c r v) → hw.noUndeclaredAccess = false ∧ v < 2 ^ 64) ∧
  (∀ i vp ps sz, x.event i = some (.aliasPage vp ps sz) → hw.residentPrivate = false ∧ vp ≠ ps ∧
    0 < sz ∧ vp + sz ≤ 2 ^ 64 ∧ ps + sz ≤ 2 ^ 64) ∧
  (∀ i l v, x.event i = some (.copyOut l v) → hw.residentPrivate = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64) ∧
  (∀ i l v, x.event i = some (.physObs l v) → hw.noPhysicalObservation = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64) ∧
  (∀ i c pc nxt, x.event i = some (.physObsCF c pc nxt) → hw.noPhysicalObservation = false ∧ nxt < 2 ^ 64) ∧
  (∀ i, x.event i = some .restore → hw.noRestore = false) ∧
  (∀ i, x.event i = some .fork → hw.noRestore = false) ∧
  (∀ i k v, x.event i = some (.hwFlip k v) → hw.stableHw = false ∨ (k = 18 ∧ hw.imageIntact = false)) ∧
  (∀ i, x.event i = some .crash → hw.crashes = true ∨ hw.stableHw = false) ∧
  (∀ i, x.event i = some .crashWarm → (hw.crashes = true ∨ hw.stableHw = false) ∧ hw.noPartialReset = false) ∧
  (hw.mca = true → x.MultiCopyAtomic outside) ∧
  (∀ i cell w, x.event i = some (.noise cell w) → hw.outsideTouches cell = true ∨
    (∃ d, hw.timingCell d = cell ∧ hw.memPartitioned d = false) ∨
    (∃ d, hw.timingCell d = cell ∧ hw.corePartitioned d = false) ∨ hw.stableHw = false) ∧
  (∀ i l, x.event i = some (.writeBack l) → hw.crashes = true ∨ hw.stableHw = false) ∧
  (∀ i c d, x.event i = some (.clockJump c d) →
    ∃ s tl, hw.clock s (tl ++ [(c, d)]) < hw.clock s tl) ∧
  (∀ i d, x.event i = some (.resetDev d) → hw.noPartialReset = false) ∧
  (∀ i l, x.event i = some (.drainDev l) → hw.dmaCoherent = false ∧
    ∃ w h e, newestDevWriteAt x.event l w i h e) ∧
  (∀ i h e v, x.event i = some (.drainDevTo h e v) → hw.dmaCoherent = false ∧
    (∃ w, pendingDevWriteAt x.event e.loc w i h e) ∧ e.kind = .write ∧ IsWord e.value ∧
    IsWord v ∧ (hw.persistAtomic8 = true → v = e.value) ∧
    (hw.persistAtomic8 = false → Execution.TornOf
      (fun a => (∃ u, visibleUpdate x.durRegion (x.upTo i) e.loc = some u ∧ x.UpdateValue u e.loc a) ∨
        (visibleUpdate x.durRegion (x.upTo i) e.loc = none ∧ a = x.seedVal e.loc) ∨ a = e.value) v)) ∧
  (∀ i h e, x.event i = some (.devWrite h e) → hw.dmaCoherent = false ∧ IsWord e.value) ∧
  (∀ c, ∃ evs, x.EventsOf c evs ∧
    (outside c = false → Thread x code hw c (t0 c) evs ∧
      (c ≠ 0 → ∀ p ∈ evs, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm → ∃ s c₀ d,
        x.event s = some (.spawn c₀ c d) ∧ Hb x s p.1 ∧ ¬ x.CrashBetween s p.1) ∧
      (∀ j c₀ hs shp, x.event j = some (.preempt c₀ c hs shp) → ∀ p ∈ evs, j < p.1 →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨ (∃ k, j < k ∧
          k < p.1 ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∨
        (∃ c' d, p.2 = .clockJump c' d) ∨ p.2 = .resetDev c) ∧
      ∀ j c₀ hs shp, x.event j = some (.preempt c₀ c hs shp) → ∀ p ∈ evs, p.1 < j →
        (∀ q ∈ evs, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨ (∃ cell w, p.2 = .touch c cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨ (∃ pc r v h, p.2 = .glitch c pc r v h) ∨
        (∃ pc r v h npc, p.2 = .glitchPc c pc r v h npc) ∨
        p.2 = .resetDev c ∨ ∃ c' d, p.2 = .clockJump c' d) ∧
    (outside c = true → ∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨ (∃ h e, p.2 = .access h e none 0 ∧
      (e.kind = .write ∨ e.kind = .read) ∧ e.order = .rlx ∧ e.label = 0 ∧ e.part = {} ∧
      (e.base = none ∧ e.exch = none) ∧ (e.kind = .read → ReadValue x e.loc e.rf e.value) ∧
      (e.kind = .write → hw.dmaCoherent = true) ∧ IsWord e.value ∧
        (hw.confined c = true → (x.Holds c h p.1 ∨ x.StaleBefore hw c h p.1) ∧
          (e.kind = .write → h.write = true) ∧
        ((∀ r c' h' shp, r < p.1 → x.event r = some (.revoke c' h' shp) →
            ¬(h'.base = h.base ∧ h'.gen = h.gen)) ∨ x.StaleBefore hw c h p.1 ∨
        (hw.iommuFlushOnRevoke = false ∧
          ∃ r c' h' shp, r < p.1 ∧ x.event r = some (.revoke c' h' shp) ∧ h'.base = h.base ∧
          h'.gen = h.gen ∧
          ∀ f, r < f → f < p.1 → x.event f ≠ some (.flushDev c h.base h.gen))) ∧
        ∃ n c' size o lb k pu du ly shp, (x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∨
          ∃ content, x.event n = some (.allocFresh c' h.base size h.gen o lb k pu du ly shp content)) ∧
          (k = .key → x.StaleBefore hw c h p.1) ∧ OnPages hw h.base size e.loc ∧
          (¬ x.EndedBefore h.base h.gen p.1 →
            h.base ≤ e.loc → e.loc < h.base + size → ly (e.loc - h.base) = none ∨
              ly (e.loc - h.base) = some (e.ty, e.width)))) ∨
      (∃ h e, p.2 = .devWrite h e ∧ e.kind = .write ∧ hw.dmaCoherent = false ∧ e.order = .rlx ∧
        e.label = 0 ∧ e.part = {} ∧ (e.base = none ∧ e.exch = none) ∧
        (hw.confined c = true → (x.Holds c h p.1 ∨ x.StaleBefore hw c h p.1) ∧ h.write = true ∧
        ((∀ r c' h' shp, r < p.1 → x.event r = some (.revoke c' h' shp) →
            ¬(h'.base = h.base ∧ h'.gen = h.gen)) ∨ x.StaleBefore hw c h p.1 ∨
        (hw.iommuFlushOnRevoke = false ∧
          ∃ r c' h' shp, r < p.1 ∧ x.event r = some (.revoke c' h' shp) ∧ h'.base = h.base ∧
          h'.gen = h.gen ∧
          ∀ f, r < f → f < p.1 → x.event f ≠ some (.flushDev c h.base h.gen))) ∧
        ∃ n c' size o lb k pu du ly shp, (x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∨
          ∃ content, x.event n = some (.allocFresh c' h.base size h.gen o lb k pu du ly shp content)) ∧
          (k = .key → x.StaleBefore hw c h p.1) ∧ OnPages hw h.base size e.loc ∧
          (¬ x.EndedBefore h.base h.gen p.1 →
            h.base ≤ e.loc → e.loc < h.base + size → ly (e.loc - h.base) = none ∨
              ly (e.loc - h.base) = some (e.ty, e.width)))) ∨
        p.2 = .crash ∨ p.2 = .crashWarm ∨
      (∃ base size gen owner label kd purpose, (kd = .data ∨ kd = .device) ∧
        p.2 = .alloc c base size gen owner label kd purpose 0 (rawLayout size) label ∧
        (∀ b n, x.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧ hw.OffPool base size ∧
        0 < size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64 ∧
        gen = ((x.cellsAt p.1 base).elim 0 fun c => c.2.1 + 1) ∧ label = clearance c ∧ owner = dom0 c ∧ c < 2 ^ 64) ∨
      (∃ base size gen owner label kd purpose content, (kd = .data ∨ kd = .device) ∧
        p.2 = .allocFresh c base size gen owner label kd purpose 0 (rawLayout size) label content ∧
        hw.zeroesFresh = false ∧ c < 2 ^ 64 ∧ hw.OffPool base size ∧
        (∀ b n, x.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧ (∀ l, IsWord (content l)) ∧
        0 < size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64 ∧
        gen = ((x.cellsAt p.1 base).elim 0 fun c => c.2.1 + 1) ∧ label = clearance c ∧ owner = dom0 c) ∨
      (∃ d h shp, p.2 = .grant c d h none shp ∧ device d = false ∧ shp = clearance c ∧
        x.Holds c h p.1 ∧ x.LiveAt p.1 h.base h.gen ∧ c < 2 ^ 64) ∨
      (∃ d h shp, p.2 = .share c d h shp ∧ device d = false ∧ shp = clearance c ∧
        x.Holds c h p.1 ∧ x.LiveAt p.1 h.base h.gen ∧ c < 2 ^ 64) ∨
      (∃ c' hs shp, p.2 = .preempt c c' hs shp ∧ outside c' = false ∧ x.StartedAt c' p.1 ∧ hs = x.heldList c' p.1 ∧
        ((hw.noSignals = false ∧ shp = joinLabel ((x.heldList c' p.1).foldl
          (fun a h => joinLabel a (x.createdLabelAt h p.1)) 0) (clearance c)) ∨
          (device c' = true ∧ c = busSide c' ∧ shp = 0))) ∨
      (∃ l g, p.2 = .flushDev c l g) ∨ (∃ d, p.2 = .resetDev d))) ∧
  x.handoff = canonicalHandoff x.event
/-- An execution of `code` in B from the canonical entry controls (`ExecutionOfFrom` at `TCtl.init code`)
    with the canonical zero start image. -/
def ExecutionOf (code : Code) (hw : Hw) (outside device : Ctx → Bool) (clearance : Ctx → Nat)
    (dom0 : Ctx → Nat) (x : Execution) : Prop :=
  ExecutionOfFrom code hw outside device clearance dom0 (TCtl.init code) (fun _ => 0) (fun _ => 0) x
end Gabbro.Core.Axiomatic
