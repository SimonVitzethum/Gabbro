module

public import Core.Trusted.Proofs.Ideal.MoveB.Contexts
public import Core.Trusted.Proofs.Ideal.MoveB.Runtime

/-
  An execution of B but for time (`ExecutionButTime`): every clause of `ExecutionOfFrom` that is not about time, over
  contexts that follow their code but for time.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What the hardware or an undeclared party may do under the rows, as in `ExecutionOfFrom`. -/
def Ev.Allowed (hw : Hw) (outside : Ctx → Bool) : Ev → Prop
  | .fault _ _ => hw.faults = true ∨ hw.stableHw = false
  | .undRead l v => hw.noUndeclaredAccess = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64
  | .undWrite l v => l < 2 ^ 64 ∧ v < 2 ^ 64
  | .undRegRead _ _ v => hw.noUndeclaredAccess = false ∧ v < 2 ^ 64
  | .undSet c _ _ v _ npc => hw.noUndeclaredAccess = false ∧ outside c = false ∧ v < 2 ^ 64 ∧ npc < 2 ^ 64
  | .aliasPage vp ps sz => hw.residentPrivate = false ∧ vp ≠ ps ∧ 0 < sz ∧ vp + sz ≤ 2 ^ 64 ∧ ps + sz ≤ 2 ^ 64
  | .copyOut l v => hw.residentPrivate = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64
  | .physObs l v => hw.noPhysicalObservation = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64
  | .physObsCF _ _ nxt => hw.noPhysicalObservation = false ∧ nxt < 2 ^ 64
  | .restore | .fork => hw.noRestore = false
  | .hwFlip k _ => hw.stableHw = false ∨ (k = 18 ∧ hw.imageIntact = false)
  | .crash => hw.crashes = true ∨ hw.stableHw = false
  | .crashWarm => (hw.crashes = true ∨ hw.stableHw = false) ∧ hw.noPartialReset = false
  | .noise cell _ => hw.outsideTouches cell = true ∨ (∃ d, hw.timingCell d = cell ∧ hw.memPartitioned d = false) ∨
      (∃ d, hw.timingCell d = cell ∧ hw.corePartitioned d = false) ∨ hw.stableHw = false
  | .writeBack _ => hw.crashes = true ∨ hw.stableHw = false
  | .resetDev _ => hw.noPartialReset = false
  | .drainDev _ => hw.dmaCoherent = false
  | .devWrite _ e => hw.dmaCoherent = false ∧ IsWord e.value
  | _ => True

/-- What an outside party does, as in `ExecutionOfFrom`. -/
def OutsideAct (x : Execution) (hw : Hw) (outside device : Ctx → Bool) (clearance dom0 : Ctx → Nat) (c : Ctx)
    (p : Nat × Ev) : Prop :=
  (∃ m, p.2 = .recv c m) ∨ (∃ h e, p.2 = .access h e none 0 ∧
      (e.kind = .write ∨ e.kind = .read) ∧ e.order = .rlx ∧ e.label = 0 ∧ e.part = {} ∧
        (e.base = none ∧ e.exch = none) ∧
      (e.kind = .read → ReadValue x e.loc e.rf e.value) ∧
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
      (∃ l g, p.2 = .flushDev c l g) ∨ (∃ d, p.2 = .resetDev d)

/-- What a context of the program does, as in `ExecutionOfFrom` but for time: it follows its code, runs only after its
    start, and does nothing once it is forced out. -/
structure ContextAct (x : Execution) (code : Code) (hw : Hw) (t : TCtl) (c : Ctx) (evs : List (Nat × Ev)) :
    Prop where
  thread : ThreadAny x code hw c t evs
  begun : c ≠ 0 → ∀ p ∈ evs, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm → ∃ s c₀ d,
    x.event s = some (.spawn c₀ c d) ∧ Hb x s p.1 ∧ ¬ x.CrashBetween s p.1
  gone : ∀ j c₀ hs shp, x.event j = some (.preempt c₀ c hs shp) → ∀ p ∈ evs, j < p.1 →
    (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨ (∃ k, j < k ∧
      k < p.1 ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∨
    (∃ c' d, p.2 = .clockJump c' d) ∨ p.2 = .resetDev c
  settled : ∀ j c₀ hs shp, x.event j = some (.preempt c₀ c hs shp) → ∀ p ∈ evs, p.1 < j →
    (∀ q ∈ evs, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
    (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨ (∃ cell w, p.2 = .touch c cell w) ∨
    (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨ (∃ pc r v h, p.2 = .glitch c pc r v h) ∨
    (∃ pc r v h npc, p.2 = .glitchPc c pc r v h npc) ∨
    p.2 = .resetDev c ∨ ∃ c' d, p.2 = .clockJump c' d

/-- An execution of `code` in B but for time: durations, timing cells, transient runs, the numbers clocks show. -/
structure ExecutionButTime (code : Code) (hw : Hw) (outside device : Ctx → Bool) (clearance dom0 : Ctx → Nat)
    (t0 : Ctx → TCtl) (img : Nat → Nat) (x : Execution) : Prop where
  img : x.img0 = img
  wf : x.WellFormed
  dom : x.domain0 = dom0
  runtime : Runtime x
  allowed : ∀ i e, x.event i = some e → e.Allowed hw outside
  written : ∀ i l v, x.event i = some (.undWrite l v) →
    hw.noUndeclaredAccess = false ∨ hw.deviceReadsQuiet = false ∧ DeviceWord x.event i l
  mca : hw.mca = true → x.MultiCopyAtomic outside
  drains : ∀ i l, x.event i = some (.drainDev l) → ∃ w h e, newestDevWriteAt x.event l w i h e
  lands : ∀ i h e v, x.event i = some (.drainDevTo h e v) → hw.dmaCoherent = false ∧
    (∃ w, pendingDevWriteAt x.event e.loc w i h e) ∧ e.kind = .write ∧ e.value < 2 ^ 64 ∧
    v < 2 ^ 64 ∧ (hw.persistAtomic8 = true → v = e.value) ∧
    (hw.persistAtomic8 = false → Execution.TornOf
      (fun a => (∃ u, visibleUpdate x.durRegion (x.upTo i) e.loc = some u ∧ x.UpdateValue u e.loc a) ∨
        (visibleUpdate x.durRegion (x.upTo i) e.loc = none ∧ a = x.seedVal e.loc) ∨ a = e.value) v)
  contexts : ∀ c, ∃ evs, x.EventsOf c evs ∧ (outside c = false → ContextAct x code hw (t0 c) c evs) ∧
    (outside c = true → ∀ p ∈ evs, OutsideAct x hw outside device clearance dom0 c p)
  handoff : x.handoff = canonicalHandoff x.event

/-- Every execution of B is one but for time. -/
theorem ExecutionOfFrom.butTime {code : Code} {hw : Hw} {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat}
    {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} {x : Execution}
    (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) :
    ExecutionButTime code hw outside device clearance dom0 t0 img x := by
  obtain ⟨a1, -, a3, a4, a5, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, c1, c2, c3, -, c5, c6, c7, c8,
    d1, d2⟩ := h
  refine ⟨a1, a3, a4, a5, fun i e he => ?_, fun i l v he => (b3 i l v he).1,
    c1, fun i l h => (c6 i l h).2, c7, fun c => ?_, d2⟩
  · cases e with
    | fault l v => exact b1 _ _ _ he
    | undRead l v => exact b2 _ _ _ he
    | undWrite l v => exact (b3 _ _ _ he).2
    | undSet c pc r v h npc => exact b4 _ _ _ _ _ _ _ he
    | undRegRead c r v => exact b5 _ _ _ _ he
    | aliasPage vp ps sz => exact b6 _ _ _ _ he
    | copyOut l v => exact b7 _ _ _ he
    | physObs l v => exact b8 _ _ _ he
    | physObsCF c pc nxt => exact b9 _ _ _ _ he
    | restore => exact b10 _ he
    | fork => exact b11 _ he
    | hwFlip k v => exact b12 _ _ _ he
    | crash => exact b13 _ he
    | crashWarm => exact b14 _ he
    | noise cell w => exact c2 _ _ _ he
    | writeBack l => exact c3 _ _ he
    | resetDev d => exact c5 _ _ he
    | drainDev l => exact (c6 _ _ he).1
    | devWrite h e => exact c8 _ _ _ he
    | _ => exact True.intro
  · obtain ⟨evs, e1, e2, e3⟩ := d1 c
    exact ⟨evs, e1, fun h => ⟨(e2 h).1.any, (e2 h).2.1, (e2 h).2.2.1, (e2 h).2.2.2⟩, fun h p hp => e3 h p hp⟩

end Gabbro.Core.Axiomatic
