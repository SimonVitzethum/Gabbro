module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Goal.StatementBase

/- The tail of `CodeModel.NonVacuousRest`: the occurrence conjuncts (see `Goal.StatementNonVacuous2`). -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The occurrence conjuncts of `CodeModel.NonVacuousRest`: every remaining event, step and
    transient kind occurs outside the kinds rows 24-31 forbid for accepted texts. -/
def CodeModel.NonVacuousTail (M : CodeModel) : Prop :=
  -- Occurrence of every CEv/Step/Ev kind except glitch and the kinds a row forbids: rows 24–31 (row 28 for the texts
  -- that select it) and, for every text with a device or an outside party, row 13 (the queued device write and its
  -- drains). Their occurrences without the row and their refuters are in `StatementNonVacuous` and below; the
  -- accepted clock read (row 28) has its own conjuncts underneath.
  (∀ e : CEv, (∀ c pc r v cap, e ≠ .glitch c pc r v cap) → (∀ c pc r v cap npc, e ≠ .undSet c pc r v
    cap npc) → (∀ c g v, e ≠ .undRegRead c g v) → (∀ c pc nxt, e ≠ .physObsCF c pc nxt) →
    (∀ snap, e ≠ .restore snap) → (∀ c d, e ≠ .clockJump c d) →
    (∀ c pc r v cap npc, e ≠ .glitchPc c pc r v cap npc) →
    ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s t e', Reaches
    (M.step p h) (M.init p) s ∧ M.step p h s (some e') t ∧ e'.ctorIdx = e.ctorIdx) ∧
  (∀ r : Step, (∀ c pc g v cap, r ≠ .glitch c pc g v cap) → (∀ c v, r ≠ .clockRead c v) →
    (∀ l, r ≠ .undRead l) → (∀ l v, r ≠ .undWrite l v) → (∀ c pc g v cap npc, r ≠ .undReg c pc g v cap
    npc) → (∀ c g v, r ≠ .undRegRead c g v) → (∀ vp ps sz, r ≠ .aliasPage vp ps sz) →
    (∀ c pc nxt, r ≠ .physObsCF c pc nxt) → (∀ l, r ≠ .copyOut l) → (∀ l, r ≠ .physObs l) →
    (∀ snap, r ≠ .restore snap) → (∀ k v, r ≠ .hwFlip k v) → (∀ snap, r ≠ .fork snap) →
    (∀ c pc rr v cap npc, r ≠ .glitchPc c pc rr v cap npc) →
    (∀ c d, r ≠ .clockJump c d) → (∀ d, r ≠ .resetDev d) →
    r ≠ .crashWarm → (∀ c via ev, r ≠ .devWrite c via ev) → (∀ l, r ≠ .drainDev l) →
    (∀ c via ev v, r ≠ .drainDevTo c via ev v) →
    (∀ c base size label kind purpose dur layout exec shape content,
      r ≠ .allocFresh c base size label kind purpose dur layout exec shape content) → ∃ p h,
    M.accepts p ∧ M.rowsHold p h ∧ ∃ s e t r', Reaches (M.step p h) (M.init p) s ∧ M.step p h s e t ∧
    r' ∈ CEv.emit e ∧ r'.ctorIdx = r.ctorIdx) ∧
  (∀ e : Ev, (∀ c pc r v h, e ≠ .glitch c pc r v h) → (∀ c v, e ≠ .clockRead c v) →
    (∀ l v, e ≠ .undRead l v) → (∀ l v, e ≠ .undWrite l v) → (∀ c pc g v h npc, e ≠ .undSet c pc g v h
    npc) → (∀ c g v, e ≠ .undRegRead c g v) → (∀ vp ps sz, e ≠ .aliasPage vp ps sz) →
    (∀ c pc nxt, e ≠ .physObsCF c pc nxt) → (∀ l v, e ≠ .copyOut l v) → (∀ l v, e ≠ .physObs l v) →
    e ≠ .restore → (∀ k v, e ≠ .hwFlip k v) → e ≠ .fork →
    (∀ c pc r v h npc, e ≠ .glitchPc c pc r v h npc) →
    (∀ c d, e ≠ .clockJump c d) → (∀ d, e ≠ .resetDev d) →
    e ≠ .crashWarm → (∀ h e', e ≠ .devWrite h e') → (∀ l, e ≠ .drainDev l) →
    (∀ h e' v, e ≠ .drainDevTo h e' v) →
    (∀ c base size gen owner label kind purpose dur ly shp content,
      e ≠ .allocFresh c base size gen owner label kind purpose dur ly shp content) → ∃ p h, M.accepts p ∧
    M.rowsHold p h ∧ ∃ x i e', M.execsB p h x ∧ x.event i = some e' ∧ e'.ctorIdx = e.ctorIdx) ∧
  -- Accepted clock-read occurrence, on A and on B: an accepted text that reads the clock (so row 28 is forced for it),
  -- branches on it and stores after it, and a run under hardware selecting the row in which the read observes positive
  -- elapsed time: the sum of the wall timeline up to that step. The general conjuncts above exclude clockRead, so a
  -- checker refusing every clock-reading text would satisfy those, but not these.
  (∃ p h s t e c v, M.accepts p ∧ M.rowsHold p h ∧ 28 ∈ rowsOfText p ∧
    (∃ pc pc' r t k q v o ty w a, (M.code p).instr pc = some (.clock r) ∧
      (M.code p).instr (pc + 1) = some (.branch r t) ∧ pc < pc' ∧ (M.code p).instr pc' = some (.store k q v o ty w a)) ∧
    Reaches (M.step p h) (M.init p) s ∧ M.step p h s (some e) t ∧
    Step.clockRead c v ∈ CEv.emit e ∧ 0 < v ∧ v = (s.wallTimeline.map Prod.snd).sum) ∧
  (∃ p h x i c v, M.accepts p ∧ M.rowsHold p h ∧ 28 ∈ rowsOfText p ∧
    (∃ pc pc' r t k q v o ty w a, (M.code p).instr pc = some (.clock r) ∧
      (M.code p).instr (pc + 1) = some (.branch r t) ∧ pc < pc' ∧ (M.code p).instr pc' = some (.store k q v o ty w a)) ∧
    M.execsB p h x ∧ x.event i = some (.clockRead c v) ∧
    0 < v ∧ v = ((x.timelineBefore i).map Prod.snd).sum) ∧
  -- An accepted login (`declare reveal`), on A and B: a secret an answer brought is compared, the text branches on the
  -- result behind a speculation barrier (without one a transient run branches on it before it is told) and asks, and
  -- both results are told.
  (∃ p h pc pc₁ pc₂ r x y g q o, M.accepts p ∧ M.rowsHold p h ∧ 10 ∈ rowsOfText p ∧
    (M.code p).instr pc = some (.ctEq r x y) ∧ (M.code p).instr (pc + 1) = some (.fence o) ∧
    (∀ k, pc < k → k < pc₁ → ∃ o', (M.code p).instr k = some (.fence o')) ∧ pc + 1 < pc₁ ∧ pc₁ < pc₂ ∧
    (M.code p).instr pc₁ = some (.branch r g) ∧ (M.code p).instr pc₂ = some (.ask q) ∧
    (∀ v ≤ 1, ∃ s t e c c' a b d m, Reaches (M.step p h) (M.init p) s ∧ (s.ctl c).pc = pc ∧
      M.step p h s (some e) t ∧ Step.ctEq c a b d (some v) ∈ CEv.emit e ∧ (c', m) ∈ s.ref.received ∧ 0 < m.label ∧
      s.ref.word a.loc = m.payload ∧ 0 < cellLabel s.ref a) ∧
    ∀ v ≤ 1, ∃ z i j w c c' a b d m fb, M.execsB p h z ∧ z.event i = some (.ctEq c a b d (some w) fb (some v)) ∧
      z.event j = some (.recv c' m) ∧ j < i ∧ 0 < m.label ∧ z.UpdateValue w a.base m.payload ∧
      0 < z.createdLabelAt a i) ∧
  (∀ ch : TChoice, ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s t c pc n cell w ch' sc ds,
    Reaches (M.step p h) (M.init p) s ∧ M.step p h s (some (.spec c pc n cell w sc ds)) t ∧ ch' ∈ sc ∧
    ch'.ctorIdx = ch.ctorIdx ∧ TakenWhole n sc) ∧
  (∀ ch : TChoice, ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ x i c pc n cell w ch' sc ds, M.execsB p h x ∧
    x.event i = some (.spec c pc n cell w sc ds) ∧ ch' ∈ sc ∧ ch'.ctorIdx = ch.ctorIdx ∧ TakenWhole n sc) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ WellFormedText p ∧
    ∃ (i : Nat) (k size : Operand) (label kind purpose : Nat) (exec : Bool), (lineForms p)[i]? =
      some (LineForm.atom (.alloc k size label kind purpose exec))) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ WellFormedText p ∧
    ∃ c l, (c, l) ∈ entriesOfText p ∧ addrOfText p l = (placed p).length) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ WellFormedText p ∧
    ∃ pc k size label kind purpose layout exec, (M.code p).instr pc =
      some (.alloc k size label kind purpose layout exec) ∧
      ∃ (i : Nat) (kk ss : Operand), (lineForms p)[i]? = some (LineForm.atom (.alloc kk ss label kind purpose exec))) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ WellFormedText p ∧ (∃ c, deviceCtx p c = true) ∧
    ∃ pc k size label kind purpose layout exec, (M.code p).instr pc =
      some (.alloc k size label kind purpose layout exec) ∧
      ∃ (i : Nat) (kk ss : Operand), (lineForms p)[i]? = some (LineForm.atom (.alloc kk ss label kind purpose exec))) ∧
  (∃ x : Execution, (∀ i j h e a d l w h' e', x.event i = some (.access h e a d) →
    x.event j = some (.drainDev l) → e.loc = l → e'.ctx ≠ e.ctx →
    newestDevWriteAt x.event l w j h' e' → Hb x i j ∨ Hb x j i) ∧
    ∃ i j h e a d l w h' e', x.event i = some (.access h e a d) ∧ x.event j = some (.drainDev l) ∧ e.loc = l ∧
      e'.ctx ≠ e.ctx ∧ newestDevWriteAt x.event l w j h' e') ∧
  (∃ x : Execution, ¬ ∀ i j h e a d l w h' e', x.event i = some (.access h e a d) →
    x.event j = some (.drainDev l) → e.loc = l → e'.ctx ≠ e.ctx →
    newestDevWriteAt x.event l w j h' e' → Hb x i j ∨ Hb x j i) ∧
  (∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) →
    ∃ n c size owner label kind purpose dur ly shp,
      (x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∨ ∃ content, x.event n =
        some (.allocFresh c h.base size h.gen owner label kind purpose dur ly shp content)) ∧ n < i ∧
      h.base ≤ e.loc ∧ ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧
      e.loc - h.base + e.width ≤ size ∧ (e.kind.writes = true → kind ≠ .code)) ∧
    ∃ i h e, x.event i = some (.devWrite h e)) ∧
  (∃ x : Execution, ¬ ∀ i h e, x.event i = some (.devWrite h e) →
    ∃ n c size owner label kind purpose dur ly shp,
      (x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∨ ∃ content, x.event n =
        some (.allocFresh c h.base size h.gen owner label kind purpose dur ly shp content)) ∧ n < i ∧
      h.base ≤ e.loc ∧ ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧
      e.loc - h.base + e.width ≤ size ∧ (e.kind.writes = true → kind ≠ .code)) ∧
  (∃ (size : Nat) (layout : Nat → Option (Nat × Nat)), LayoutOk size layout) ∧
  (∃ (size : Nat) (layout : Nat → Option (Nat × Nat)), ¬ LayoutOk size layout) ∧
  (∃ s : State, memorySafeAt s (.drainDev 0)) ∧
  (∃ s : State, ¬ memorySafeAt s (.drainDev 0)) ∧
  (∃ x : Execution, (∀ i l w h e, x.event i = some (.drainDev l) →
    newestDevWriteAt x.event l w i h e → x.LiveAt w h.base h.gen ∧
    ¬ x.EndedBefore h.base h.gen i ∧
    ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
      (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g)) ∧
    ∃ i l w h e, x.event i = some (.drainDev l) ∧ newestDevWriteAt x.event l w i h e) ∧
  (∃ x : Execution, ¬ ∀ i l w h e, x.event i = some (.drainDev l) →
    newestDevWriteAt x.event l w i h e → x.LiveAt w h.base h.gen ∧
    ¬ x.EndedBefore h.base h.gen i ∧
    ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
      (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g)) ∧
  (∃ x : Execution, (∀ i j l w h' e' h e a d, x.event i = some (.drainDev l) →
    x.event j = some (.access h e a d) → e.loc = l → e'.ctx ≠ e.ctx →
    newestDevWriteAt x.event l w i h' e' → Hb x i j ∨ Hb x j i) ∧
    ∃ i j l w h' e' h e a d, x.event i = some (.drainDev l) ∧ x.event j = some (.access h e a d) ∧ e.loc = l ∧
      e'.ctx ≠ e.ctx ∧ newestDevWriteAt x.event l w i h' e') ∧
  (∃ x : Execution, ¬ ∀ i j l w h' e' h e a d, x.event i = some (.drainDev l) →
    x.event j = some (.access h e a d) → e.loc = l → e'.ctx ≠ e.ctx →
    newestDevWriteAt x.event l w i h' e' → Hb x i j ∨ Hb x j i) ∧
  (∃ x : Execution, (∀ i j h e c h', x.event i = some (.devWrite h e) →
    x.event j = some (.erase c h') → x.StartedAt e.ctx i → ¬ x.TakenOver e.ctx j → h'.base = h.base →
    h'.gen = h.gen → Hb x i j ∨ Hb x j i) ∧
    ∃ i j h e c h', x.event i = some (.devWrite h e) ∧ x.event j = some (.erase c h') ∧ x.StartedAt e.ctx i ∧
      ¬ x.TakenOver e.ctx j ∧ h'.base = h.base ∧ h'.gen = h.gen) ∧
  (∃ x : Execution, ¬ ∀ i j h e c h', x.event i = some (.devWrite h e) →
    x.event j = some (.erase c h') → x.StartedAt e.ctx i → ¬ x.TakenOver e.ctx j → h'.base = h.base →
    h'.gen = h.gen → Hb x i j ∨ Hb x j i) ∧
  (∃ x : Execution, (∀ i j l w h' e' c h, x.event i = some (.drainDev l) →
    x.event j = some (.erase c h) → newestDevWriteAt x.event l w i h' e' →
    x.StartedAt e'.ctx w → ¬ x.TakenOver e'.ctx j → (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧
      h.base ≤ l ∧ l < h.base + size) → Hb x i j ∨ Hb x j i) ∧
    ∃ i j l w h' e' c h, x.event i = some (.drainDev l) ∧ x.event j = some (.erase c h) ∧
      newestDevWriteAt x.event l w i h' e' ∧ x.StartedAt e'.ctx w ∧ ¬ x.TakenOver e'.ctx j ∧
      ∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧ l < h.base + size) ∧
  (∃ x : Execution, ¬ ∀ i j l w h' e' c h, x.event i = some (.drainDev l) →
    x.event j = some (.erase c h) → newestDevWriteAt x.event l w i h' e' →
    x.StartedAt e'.ctx w → ¬ x.TakenOver e'.ctx j → (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧
      h.base ≤ l ∧ l < h.base + size) → Hb x i j ∨ Hb x j i) ∧
  (∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) →
    e.kind = .write ∧ (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
    ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
      h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
      (e.kind.writes = true → kind ≠ .code)) ∧
    ∃ i h e, x.event i = some (.devWrite h e)) ∧
  (∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) → e.kind = .write) ∧ ¬ ∀ i h e,
    x.event i = some (.devWrite h e) → e.kind = .write ∧ (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
    ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
      h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
      (e.kind.writes = true → kind ≠ .code)) ∧
  (∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) → e.kind.writes = true →
    ∀ lb, x.CellLabel i h lb → Flows e.label lb) ∧ ∃ i h e lb, x.event i = some (.devWrite h e) ∧
    e.kind.writes = true ∧ x.CellLabel i h lb ∧ lb ≠ 1 <<< 64) ∧
  (∃ x : Execution, ¬ ∀ i h e, x.event i = some (.devWrite h e) → e.kind.writes = true →
    ∀ lb, x.CellLabel i h lb → Flows e.label lb) ∧
  -- Row 28 (`monotonicClock`) is forced for a text that reads the clock, and row 31 (`zeroesFresh`)
  -- always, each pinned as row 18 pins its row. Rows 29 and 30 are selected by `rowsOfText` itself
  -- (every text, resp. every device/outside text), so their refuters are the hardware choices
  -- without the field in which the row's step occurs (below).
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (∃ pc r, (M.code p).instr pc = some (.clock r)) ∧
    28 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut28 M p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 31 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  -- Rows 28–31 refuters: without the row the attacker step occurs and breaks the leg the row
  -- protects (rows 29–31; row 28 and the S conjuncts of row 30 are occurrence-only, see there).
  -- Row 28: a clock jump of hardware without the row (`ClockForward` over A and B rests on it; S has no clock at all).
  (∃ p h es u c d, ¬ (catalogue 28).holds h ∧
    ReachesBy (M.step p h) (M.init p) es u ∧ (some (.clockJump c d)) ∈ es) ∧
  (∃ p h x i c d, ¬ (catalogue 28).holds h ∧
    M.execsB p h x ∧ x.event i = some (.clockJump c d)) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (v : Nat),
    hw.monotonicClock = false ∧ S.Runs (M.simage p) os hw tr ∧
    tr[i]? = some (st, S.SEv.clockJump v)) ∧
  -- Row 29: a register glitch on hardware whose registers do not fault (`cpuFaults = false`),
  -- which only the mid-run field change admits, followed by the use that breaks the leg. On A the
  -- run is split at the glitch (`pre` still keeps the leg, the whole run does not); on B and S
  -- the breaking event is named by its index after the step's.
  (∃ p h es u c pc r v cap, h.stableHw = false ∧ h.cpuFaults = false ∧
    ReachesBy (M.step p h) (M.init p) es u ∧
    (∃ pre post, es = pre ++ [some (.glitch c pc r v cap)] ++ post ∧
      MemorySafe (M.start p) (emitted CEv.emit pre) ∧
      ¬ MemorySafe (M.start p) (emitted CEv.emit es))) ∧
  (∃ p h x i c pc r v hh, h.stableHw = false ∧ h.cpuFaults = false ∧ M.execsB p h x ∧
    x.event i = some (.glitch c pc r v hh) ∧
    (∃ j h e a d, i < j ∧ x.event j = some (.access h e a d)) ∧ ¬ Typed x) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (k : Nat) (r : S.GReg) (v : Nat),
    hw.stableHw = false ∧ hw.cpuFaults = false ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.glitch k r v) ∧
    (∃ j a, i < j ∧ tr.access (M.simage p) j = some a) ∧
    ¬ S.MemSafe tr (M.simage p)) ∧
  -- Row 30 (partial reset): on A the reset forgets the handles (`MemorySafe`), on B the share
  -- after it breaks `SharesConfined`. On S the leg the reset breaks is `Portable` (a restarted
  -- thread repeats its recorded operation, which no run on hardware with `noPartialReset` can
  -- repeat); that refuter is open, so the S conjunct claims occurrence and a later access only.
  (∃ p h es u d, h.noPartialReset = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    (∃ pre post, es = pre ++ [some (.env (.resetDev d))] ++ post ∧
      MemorySafe (M.start p) (emitted CEv.emit pre) ∧
      ¬ MemorySafe (M.start p) (emitted CEv.emit es))) ∧
  (∃ p h x i d, h.noPartialReset = false ∧ M.execsB p h x ∧ x.event i = some (.resetDev d) ∧
    (∃ j c' d' hh shp, i < j ∧ x.event j = some (.share c' d' hh shp)) ∧
    ¬ SharesConfined x) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (k : Nat),
    hw.noPartialReset = false ∧ S.Runs (M.simage p) os hw tr ∧
    tr[i]? = some (st, S.SEv.resetDev k) ∧
    (∃ j a, i < j ∧ tr.access (M.simage p) j = some a)) ∧
  -- Row 31: an unzeroed fresh allocation whose still-unwritten contents are later used at the
  -- top label (on S, a fresh range holding earlier bytes, against `MemSafe`).
  (∃ p h es u c base size label kind purpose dur layout exec shape content,
    h.zeroesFresh = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    (∃ pre post, emitted CEv.emit es =
      pre ++ [.allocFresh c base size label kind purpose dur layout exec shape content] ++ post ∧
      NoDownFlow (M.decl p).channelLevel (M.start p) pre ∧
        ¬ NoDownFlow (M.decl p).channelLevel (M.start p) (emitted CEv.emit es))) ∧
  (∃ p h x i c base size gen owner label kind purpose dur ly shp content,
    h.zeroesFresh = false ∧ M.execsB p h x ∧
    x.event i = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) ∧
    (∃ j hh e a d, i < j ∧ x.event j = some (.access hh e a d) ∧ e.kind.writes = true) ∧
    ¬ StoresWithinLabel x) ∧
  (∃ p os hw tr, os.zeroesMaps = false ∧ S.Runs (M.simage p) os hw tr ∧
    ¬ S.MemSafe tr (M.simage p)) ∧
  -- Row 30's warm restart: without the row a restart keeps queued device writes and cached
  -- translations alive while dropping every handle (on A the following drain breaks
  -- `MemorySafe`, on B the following device write breaks `CrashScoped`). On S a warm restart
  -- is an environment step (`envSeq` contains it) that hardware with `noPartialReset` cannot
  -- produce, so the run is not `Portable`.
  (∃ p h es u, h.noPartialReset = false ∧ (h.crashes = true ∨ h.stableHw = false) ∧
    ReachesBy (M.step p h) (M.init p) es u ∧
    (∃ pre post, es = pre ++ [some (.env .crashWarm)] ++ post ∧
      MemorySafe (M.start p) (emitted CEv.emit pre) ∧
      ¬ MemorySafe (M.start p) (emitted CEv.emit es))) ∧
  (∃ p h x i, h.noPartialReset = false ∧ (h.crashes = true ∨ h.stableHw = false) ∧
    M.execsB p h x ∧ x.event i = some .crashWarm ∧
    (∃ j hh e, i < j ∧ x.event j = some (.devWrite hh e)) ∧
    ¬ CrashScoped x (M.decl p).outside (durableOfText p)) ∧
  -- The device queue on hardware without row 13, on A and on B: a posted device write is followed
  -- by each of the two kinds of drain.
  (∃ p h es u, h.dmaCoherent = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    (∃ c via ev, some (.env (.devWrite c via ev)) ∈ es) ∧ ∃ l, some (.env (.drainDev l)) ∈ es) ∧
  (∃ p h es u, h.dmaCoherent = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    ∃ c via ev v, some (.env (.devWrite c via ev)) ∈ es ∧
      some (.env (.drainDevTo c via ev v)) ∈ es) ∧
  (∃ p h x i j hh e, h.dmaCoherent = false ∧ M.execsB p h x ∧ i < j ∧
    x.event i = some (.devWrite hh e) ∧ x.event j = some (.drainDev e.loc)) ∧
  (∃ p h x i j hh e v, h.dmaCoherent = false ∧ M.execsB p h x ∧ i < j ∧
    x.event i = some (.devWrite hh e) ∧ x.event j = some (.drainDevTo hh e v)) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState),
    hw.noPartialReset = false ∧ (hw.crashes = true ∨ hw.stableHw = false) ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.crashWarm) ∧
    ¬ S.Portable (M.simage p) os hw) ∧
  -- S memory trap (`SStep.memTrap`, the `#GP`/`#PF` image): an access to a non-canonical or
  -- unmapped address traps and breaks `MemSafe` (which forbids every trap). The trap step is the
  -- breaking step itself; no later step is needed.
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i k : Nat) (st : S.SState)
    (t : S.Thread) (o : S.Mem) (d : S.GReg),
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.trap k) ∧ st.threads k = some t ∧
    (M.simage p).code t.rip = some (.load d o) ∧ S.badAddr st (t.addr o) ∧
    ¬ S.MemSafe tr (M.simage p)) ∧
  -- A signal ending a blocking call (`SStep.intr`): occurrence only — the `-EINTR` answer is a
  -- legitimate answer a leg treats like any other (`STrace.input`), it breaks no leg.
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i k : Nat) (st : S.SState),
    os.signals = true ∧ S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.intr k)) ∧
  -- `-EFAULT`: a call whose read range lies outside every mapped range is answered `-EFAULT`
  -- without stores (`OsOk.faultAnswer`), never with bytes from unmapped memory. Occurrence only.
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i k n a len : Nat) (st : S.SState)
    (args : List Nat),
    S.Runs (M.simage p) os hw tr ∧
    tr[i]? = some (st, S.SEv.call k n args (2 ^ 64 - 14) []) ∧
    (M.simage p).io.reads n args = some (a, len) ∧ S.covered st.mapped a len = false) ∧
  -- S image closure is not vacuous: a code table whose fall-through successor runs past its end
  -- (`S.codeClosed` fails), which `udTrap` then traps. Support only: no leg is claimed broken.
  (∃ p, ¬ M.accepts p ∧ ¬ S.codeClosed (M.simage p).code) ∧
  -- Row 29 (`stableHw`): a firmware flip of a row field mid-run on hardware without the row
  -- breaks `MemorySafe`/`Typed` (A/B) resp. `MemSafe` (S) at the flip step itself.
  (∃ p h es u k v, h.stableHw = false ∧
    ReachesBy (M.step p h) (M.init p) es u ∧
    (∃ pre post, es = pre ++ [some (.env (.hwFlip k v))] ++ post ∧
      MemorySafe (M.start p) (emitted CEv.emit pre) ∧
      ¬ MemorySafe (M.start p) (emitted CEv.emit es))) ∧
  (∃ p h x i k v, h.stableHw = false ∧ M.execsB p h x ∧
    x.event i = some (.hwFlip k v) ∧ ¬ Typed x) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (k v : Nat),
    hw.stableHw = false ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.hwFlip k v) ∧
    ¬ S.MemSafe tr (M.simage p)) ∧
  -- Row 27 (`noRestore`): a fork (clone) of a snapshot on hardware without the row duplicates
  -- the key bookkeeping onto a second branch and breaks the hygiene legs at the fork step.
  (∃ p h es u snap, h.noRestore = false ∧
    ReachesBy (M.step p h) (M.init p) es u ∧
    (∃ pre post, es = pre ++ [some (.env (.fork snap))] ++ post ∧
      CryptoHygienic (M.start p) (emitted CEv.emit pre) ∧
      ¬ CryptoHygienic (M.start p) (emitted CEv.emit es))) ∧
  (∃ p h x i, h.noRestore = false ∧ M.execsB p h x ∧
    x.event i = some .fork ∧ ¬ CryptoHygiene x) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState),
    hw.noRestore = false ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.fork) ∧
    ¬ S.CryptoHygiene tr (M.simage p)) ∧
  -- A glitch that also sets the address (rows 7/29): on hardware whose compute does not fault
  -- (`cpuFaults = false`), admitted only by the mid-run flip, the following access through the
  -- glitched handle breaks `MemorySafe`/`Typed` (A/B) resp. `MemSafe` (S), as a plain glitch's.
  (∃ p h es u c pc r v cap npc, h.stableHw = false ∧ h.cpuFaults = false ∧
    ReachesBy (M.step p h) (M.init p) es u ∧
    (∃ pre post, es = pre ++ [some (.glitchPc c pc r v cap npc)] ++ post ∧
      MemorySafe (M.start p) (emitted CEv.emit pre) ∧
      ¬ MemorySafe (M.start p) (emitted CEv.emit es))) ∧
  (∃ p h x i c pc r v hh npc, h.stableHw = false ∧ h.cpuFaults = false ∧ M.execsB p h x ∧
    x.event i = some (.glitchPc c pc r v hh npc) ∧
    (∃ j h e a d, i < j ∧ x.event j = some (.access h e a d)) ∧ ¬ Typed x) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (k : Nat)
    (r : S.GReg) (v npc : Nat) (fl : S.Flags),
    hw.stableHw = false ∧ hw.cpuFaults = false ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.glitchPc k r v npc fl) ∧
    (∃ j a, i < j ∧ tr.access (M.simage p) j = some a) ∧
    ¬ S.MemSafe tr (M.simage p)) ∧
  -- Row 15's stale-division half: without `divStaleSafe` (and with buffer sampling off and
  -- speculation following the code, so only this gate is open) a `divStale` choice is taken
  -- whole, the sampled register's label is above the observer level `ℓ`, and the touch the
  -- transient step leaves in the shared timing cell depends on the sampled value (it differs
  -- from the touch with the sampled value replaced by `0`): the secrecy leg over A (resp. B)
  -- fails at that hardware. `SecureA`/`Secure` quantify over traces, so the break is stated
  -- as their failure at the hardware of the named step, not as a split of the leg. On B the
  -- acting and sampled controls at the step are the `CtrlFold`s of their contexts to it. The
  -- proof of these two refuters is open work of the concrete model.
  (∃ p h ℓ s t c pc n cell w sc ds c' rr o r a b, h.divStaleSafe = false ∧
    h.bufferSampling = false ∧ h.specFollowsCode = true ∧
    Reaches (M.step p h) (M.init p) s ∧ M.step p h s (some (.spec c pc n cell w sc ds)) t ∧
    (M.code p).instr (s.ctl c).pc = some (.arith o r a b) ∧ (o = .div ∨ o = .mod) ∧
    TChoice.divStale (some c') rr ∈ sc ∧ TakenWhole n sc ∧
    ℓ < ((s.ref.withRegs (M.decl p) s.ctl).regOf c' rr).2 ∧
    h.touch w (.arith o r a b) (touchOf s.ref (s.ctl c) (((s.ctl c).set r
      ((s.ref.withRegs (M.decl p) s.ctl).regOf c' rr).1
      (joinLabel ((s.ref.withRegs (M.decl p) s.ctl).regOf c' rr).2
        (joinLabel (joinLabel ((s.ctl c).lab a) ((s.ctl c).lab b)) (s.ctl c).ctlLab))).next)
      (.arith o r a b)) ≠
    h.touch w (.arith o r a b) (touchOf s.ref (s.ctl c) (((s.ctl c).set r 0
      (joinLabel ((s.ref.withRegs (M.decl p) s.ctl).regOf c' rr).2
        (joinLabel (joinLabel ((s.ctl c).lab a) ((s.ctl c).lab b)) (s.ctl c).ctlLab))).next)
      (.arith o r a b)) ∧
    timeKept p h ∧ ¬ M.SecureA p h ℓ) ∧
  (∃ p h ℓ x i c pc n cell w sc ds c' rr o r a b t t0a evsa t0s ts evss,
    h.divStaleSafe = false ∧ h.bufferSampling = false ∧ h.specFollowsCode = true ∧
    M.execsB p h x ∧ x.event i = some (.spec c pc n cell w sc ds) ∧ pc = t.pc ∧
    (M.code p).instr t.pc = some (.arith o r a b) ∧ (o = .div ∨ o = .mod) ∧
    TChoice.divStale (some c') rr ∈ sc ∧ TakenWhole n sc ∧
    RestartTCtlOk (M.code p) c t0a ∧ CtrlFold x (M.code p) h c t0a evsa t ∧
    (∀ q ∈ evsa, q.1 < i ∧ x.event q.1 = some q.2 ∧ ((q.2.ctx = c ∧ q.2.ofHw = false) ∨
      q.2 = .crash ∨ q.2 = .crashWarm)) ∧
    (∀ j e, x.event j = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨
      e = .crashWarm) → j < i → (j, e) ∈ evsa) ∧
    RestartTCtlOk (M.code p) c' t0s ∧ CtrlFold x (M.code p) h c' t0s evss ts ∧
    (∀ q ∈ evss, q.1 < i ∧ x.event q.1 = some q.2 ∧ ((q.2.ctx = c' ∧ q.2.ofHw = false) ∨
      q.2 = .crash ∨ q.2 = .crashWarm)) ∧
    (∀ j e, x.event j = some e → ((e.ctx = c' ∧ e.ofHw = false) ∨ e = .crash ∨
      e = .crashWarm) → j < i → (j, e) ∈ evss) ∧
    ℓ < ts.lab rr ∧
    h.touch w (.arith o r a b) (t.touchOf x i ((t.put r (ts.reg rr)
      (joinLabel (ts.lab rr) (joinLabel (joinLabel (t.lab a) (t.lab b)) t.ctlLab))).next)
      (.arith o r a b)) ≠
    h.touch w (.arith o r a b) (t.touchOf x i ((t.put r 0
      (joinLabel (ts.lab rr) (joinLabel (joinLabel (t.lab a) (t.lab b)) t.ctlLab))).next)
      (.arith o r a b)) ∧
    timeKept p h ∧ ¬ M.Secure p h ℓ (M.execsB p)) ∧
  (∃ x : Execution, (∀ i h e v w, x.event i = some (.drainDevTo h e v) →
    pendingDevWriteAt x.event e.loc w i h e → x.LiveAt w h.base h.gen ∧
    ¬ x.EndedBefore h.base h.gen i ∧
    ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
      (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g)) ∧
    ∃ i h e v w, x.event i = some (.drainDevTo h e v) ∧ pendingDevWriteAt x.event e.loc w i h e) ∧
  (∃ x : Execution, ¬ ∀ i h e v w, x.event i = some (.drainDevTo h e v) →
    pendingDevWriteAt x.event e.loc w i h e → x.LiveAt w h.base h.gen ∧
    ¬ x.EndedBefore h.base h.gen i ∧
    ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
      (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g)) ∧
  (∃ x : Execution, (∀ i j h e a d h' e' v w, x.event i = some (.access h e a d) →
    x.event j = some (.drainDevTo h' e' v) → e.loc = e'.loc → e'.ctx ≠ e.ctx →
    pendingDevWriteAt x.event e'.loc w j h' e' → Hb x i j ∨ Hb x j i) ∧
    ∃ i j h e a d h' e' v w, x.event i = some (.access h e a d) ∧ x.event j = some (.drainDevTo h' e' v) ∧
      e.loc = e'.loc ∧ e'.ctx ≠ e.ctx ∧ pendingDevWriteAt x.event e'.loc w j h' e') ∧
  (∃ x : Execution, ¬ ∀ i j h e a d h' e' v w, x.event i = some (.access h e a d) →
    x.event j = some (.drainDevTo h' e' v) → e.loc = e'.loc → e'.ctx ≠ e.ctx →
    pendingDevWriteAt x.event e'.loc w j h' e' → Hb x i j ∨ Hb x j i) ∧
  (∃ x : Execution, (∀ i j h' e' v w h e a d, x.event i = some (.drainDevTo h' e' v) →
    x.event j = some (.access h e a d) → e.loc = e'.loc → e'.ctx ≠ e.ctx →
    pendingDevWriteAt x.event e'.loc w i h' e' → Hb x i j ∨ Hb x j i) ∧
    ∃ i j h' e' v w h e a d, x.event i = some (.drainDevTo h' e' v) ∧ x.event j = some (.access h e a d) ∧
      e.loc = e'.loc ∧ e'.ctx ≠ e.ctx ∧ pendingDevWriteAt x.event e'.loc w i h' e') ∧
  (∃ x : Execution, ¬ ∀ i j h' e' v w h e a d, x.event i = some (.drainDevTo h' e' v) →
    x.event j = some (.access h e a d) → e.loc = e'.loc → e'.ctx ≠ e.ctx →
    pendingDevWriteAt x.event e'.loc w i h' e' → Hb x i j ∨ Hb x j i) ∧
  (∃ x : Execution, (∀ i j h' e' v w c h, x.event i = some (.drainDevTo h' e' v) →
    x.event j = some (.erase c h) → pendingDevWriteAt x.event e'.loc w i h' e' →
    x.StartedAt e'.ctx w → ¬ x.TakenOver e'.ctx j → (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧
      h.base ≤ e'.loc ∧ e'.loc < h.base + size) → Hb x i j ∨ Hb x j i) ∧
    ∃ i j h' e' v w c h, x.event i = some (.drainDevTo h' e' v) ∧ x.event j = some (.erase c h) ∧
      pendingDevWriteAt x.event e'.loc w i h' e' ∧ x.StartedAt e'.ctx w ∧ ¬ x.TakenOver e'.ctx j ∧
      ∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ e'.loc ∧ e'.loc < h.base + size) ∧
  (∃ x : Execution, ¬ ∀ i j h' e' v w c h, x.event i = some (.drainDevTo h' e' v) →
    x.event j = some (.erase c h) → pendingDevWriteAt x.event e'.loc w i h' e' →
    x.StartedAt e'.ctx w → ¬ x.TakenOver e'.ctx j → (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧
      h.base ≤ e'.loc ∧ e'.loc < h.base + size) → Hb x i j ∨ Hb x j i) ∧
  -- Erasure at the end of a cell's life: a run that frees a secret cell holding a secret write,
  -- unerased before the free, breaks the leg (on A the prefix before the free keeps it).
  (∃ init run c via d shp pre post, run = pre ++ [.free c via d shp] ++ post ∧
    Erasure (fun _ => false) init pre ∧ ¬ Erasure (fun _ => false) init run) ∧
  (∃ x : Execution, ¬ Erasure x (fun _ => false) ∧
    ∃ w i h e a dur c d shp, x.event w = some (.access h e a dur) ∧ e.kind.writes = true ∧
      0 < e.label ∧ x.event i = some (.free c h d shp) ∧ w < i ∧
      ∀ z, w < z → z < i → ∀ c' hh, x.event z ≠ some (.erase c' hh)) ∧
  -- The B clock prefix leg: an execution satisfying it with a clock read, and one breaking it
  -- (the read at which the prefix sum differs), as for the other execs-form legs.
  (∃ x : Execution, (∀ i c v, x.event i = some (.clockRead c v) → x.domainAtDet c i = 0 →
      v = (((List.range i).filterMap fun j => (x.event j).bind fun e =>
        if x.domainAtDet e.ctx j = x.domainAtDet c i then some (Ev.duration e) else none)).sum) ∧
    ∃ i c v, x.event i = some (.clockRead c v)) ∧
  (∃ x : Execution, ∃ i c v, x.event i = some (.clockRead c v) ∧ x.domainAtDet c i = 0 ∧
    v ≠ (((List.range i).filterMap fun j => (x.event j).bind fun e =>
      if x.domainAtDet e.ctx j = x.domainAtDet c i then some (Ev.duration e) else none)).sum) ∧
  -- Temporal existence of the drains (`Temporal` clauses on `drainDev` / `drainDevTo`): a drain
  -- of a queued write with an occurrence (`xDrainBoth`), and a lone drain of an empty queue
  -- breaking exactly that clause.
  (∃ x : Execution, (∀ i l, x.event i = some (.drainDev l) →
    ∃ w h e, newestDevWriteAt x.event l w i h e) ∧
    ∃ i l, x.event i = some (.drainDev l)) ∧
  (∃ x : Execution, ¬ ∀ i l, x.event i = some (.drainDev l) →
    ∃ w h e, newestDevWriteAt x.event l w i h e) ∧
  (∃ x : Execution, (∀ i h e v, x.event i = some (.drainDevTo h e v) →
    ∃ w, pendingDevWriteAt x.event e.loc w i h e) ∧
    ∃ i h e v, x.event i = some (.drainDevTo h e v)) ∧
  (∃ x : Execution, ¬ ∀ i h e v, x.event i = some (.drainDevTo h e v) →
    ∃ w, pendingDevWriteAt x.event e.loc w i h e) ∧
  -- Row 11 (`persistAtomic`): a text with a durable region S can map is refused with every other forced row present and
  -- without row 8.
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ durableOfText p ≠ none ∧ durableMappableS p ∧ 8 ∉ rowsOfText p ∧
    11 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧
    25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧ 29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧
    ForcedRowsBut11 M p)

end Gabbro.Core.Goal
