module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286States

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The events of the two race traces (NV:286), read step by step: the durable
  region is preserved by every step, ticks, touches, spawns and ends read as
  themselves, and the visible update a load reads is decided on the explicit
  prefix alone. The per-step values chained here give the event lists of the
  traces in `Race286Evs`.
-/

/-- Every step of A preserves the durable region of the state. -/
theorem apply_durRegion (r : Step) (s : State) :
    (r.apply s).durRegion = s.durRegion := by
  cases r <;> rfl

/-- A tick step reads as itself. -/
theorem readStep_tick (s : State) (evs : List Ev) (c : Ctx) (d : Nat) (rd : Bool) :
    AB.readStep s evs (.tick c d rd) = .tick c d rd := rfl

/-- A touch step reads as itself. -/
theorem readStep_touch (s : State) (evs : List Ev) (c : Ctx) (cell w : Nat) :
    AB.readStep s evs (.touch c cell w) = .touch c cell w := rfl

/-- A spawn step reads as itself. -/
theorem readStep_spawn (s : State) (evs : List Ev) (c c' d : Ctx) :
    AB.readStep s evs (.spawn c c' d) = .spawn c c' d := rfl

/-- An end step reads as itself. -/
theorem readStep_endCtx (s : State) (evs : List Ev) (c : Ctx) :
    AB.readStep s evs (.endCtx c) = .endCtx c := rfl

/-- The events of trace A, read concretely. -/
def r286raceRunEvsA : List Ev :=
  [.tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0, .tick 0 1 false, .touch 0 0 0,
    .spawn 0 1 0, .tick 0 1 false, .touch 0 0 0,
    .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0, .tick 1 1 false, .touch 1 0 0,
    .spawn 1 1 0, .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 20, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0,
    .send 1 ⟨0, 0, 1⟩ 0 false none, .tick 1 1 false, .touch 1 0 0,
    .endCtx 1, .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 32, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .send 0 ⟨0, 0, 1⟩ 0 false none, .tick 0 1 false, .touch 0 0 0,
    .endCtx 0, .tick 0 1 false, .touch 0 0 0]

/-- The events of trace B, read concretely. -/
def r286raceRunEvsB : List Ev :=
  [.tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0, .tick 0 1 false, .touch 0 0 0,
    .spawn 0 1 0, .tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .send 0 ⟨0, 0, 1⟩ 0 false none, .tick 0 1 false, .touch 0 0 0,
    .endCtx 0, .tick 0 1 false, .touch 0 0 0,
    .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0, .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0,
    .send 1 ⟨0, 0, 1⟩ 0 false none, .tick 1 1 false, .touch 1 0 0,
    .endCtx 1, .tick 1 1 false, .touch 1 0 0]

theorem r286raceRunEvsA_length : r286raceRunEvsA.length = 44 := rfl

theorem r286raceRunEvsB_length : r286raceRunEvsB.length = 38 := rfl

/-- Before the first load of trace A there is no visible update. -/
theorem vuA1 : visibleUpdate none (r286raceRunEvsA.take 2) 0 = none := rfl

/-- Before the first load of context `1` in trace A there is no visible update. -/
theorem vuA5 : visibleUpdate none (r286raceRunEvsA.take 12) 0 = none := rfl

/-- The load of context `1` in trace A reads the store at index `20`. -/
theorem vuA9 : visibleUpdate none (r286raceRunEvsA.take 23) 0 = some 20 := rfl

/-- The second load of context `0` in trace A reads the store at index `32`. -/
theorem vuA13 : visibleUpdate none (r286raceRunEvsA.take 35) 0 = some 32 := rfl

/-- Before the first load of trace B there is no visible update. -/
theorem vuB1 : visibleUpdate none (r286raceRunEvsB.take 2) 0 = none := rfl

/-- The load of context `0` in trace B reads the store at index `10`. -/
theorem vuB5 : visibleUpdate none (r286raceRunEvsB.take 13) 0 = some 10 := rfl

/-- The loads of context `1` in trace B read the store at index `10`. -/
theorem vuB9 : visibleUpdate none (r286raceRunEvsB.take 24) 0 = some 10 := rfl

/-- The second load of context `1` in trace B reads the store at index `10`. -/
theorem vuB12 : visibleUpdate none (r286raceRunEvsB.take 29) 0 = some 10 := rfl

/-- The spawn of context `1` in trace A reads as `spawn 0 1 0`. -/
theorem readStep_spawnA3 {M : CodeModel} (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceSpawnStep M (r286raceA3 (M := M)) 0) = .spawn 0 1 0 := by
  simp only [AB.readStep, r286raceSpawnStep, r286raceA3_reg0]

/-- The spawn of context `1` by context `1` in trace A reads as `spawn 1 1 0`. -/
theorem readStep_spawnA7 {M : CodeModel} (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceSpawnStep M (r286raceA7 (M := M)) 1) = .spawn 1 1 0 := by
  simp only [AB.readStep, r286raceSpawnStep,
    show (((r286raceA7 (M := M)).ctl 1).atJoin (M.code r286race)).reg 0 = 1 from rfl]

/-- The spawn of context `1` in trace B reads as `spawn 0 1 0`. -/
theorem readStep_spawnB3 {M : CodeModel} (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceSpawnStep M (r286raceB3 (M := M)) 0) = .spawn 0 1 0 := by
  simp only [AB.readStep, r286raceSpawnStep,
    show (((r286raceB3 (M := M)).ctl 0).atJoin (M.code r286race)).reg 0 = 1 from rfl]

/-- The store of context `1` in trace A reads as the relaxed write of `1` at word `0`. -/
theorem readStep_storeA9 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceStoreStep M (r286raceA8 (M := M)) 1) =
      .access ⟨0, 0, false⟩ ⟨1, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1 := by
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceStoreStep, AB.toHandle, Ctl.atJoin, hjoin, Ctl.addr,
    wrapLoc, joinLabel, Ctl.ctlLab, r286raceA8, r286raceA7, r286raceA6, r286raceA5,
    r286raceA4, r286raceA3, r286raceA2, r286raceA1, r286raceA0, r286raceSucc,
    r286raceConstCtl, r286raceLoadCtl, r286raceLoadStep, r286raceSpawnStep, applyOpt,
    Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel,
    CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons,
    List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, noCap,
    Option.bind_none, List.find?_nil, Option.map_none, Option.getD_none, Option.elim_none,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    r286race_entry_all hE, Nat.reduceAdd,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The store of context `0` in trace A reads as the relaxed write of `1` at word `0`. -/
theorem readStep_storeA13 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceStoreStep M (r286raceA12 (M := M)) 0) =
      .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1 := by
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceStoreStep, AB.toHandle, Ctl.atJoin, hjoin, Ctl.addr,
    wrapLoc, joinLabel, Ctl.ctlLab, r286raceA12, r286raceA11, r286raceA10, r286raceA9,
    r286raceA8, r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2,
    r286raceA1, r286raceA0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl,
    r286raceLoadStep, r286raceSpawnStep, r286raceStoreStep, r286raceSendStep, applyOpt,
    Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel,
    CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons,
    List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, noCap,
    Option.bind_none, List.find?_nil, Option.map_none, Option.getD_none, Option.elim_none,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    r286race_entry_all hE, Nat.reduceAdd,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The store of context `0` in trace B reads as the relaxed write of `1` at word `0`. -/
theorem readStep_storeB5 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceStoreStep M (r286raceB4 (M := M)) 0) =
      .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1 := by
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceStoreStep, AB.toHandle, Ctl.atJoin, hjoin, Ctl.addr,
    wrapLoc, joinLabel, Ctl.ctlLab, r286raceB4, r286raceB3, r286raceB2, r286raceB1,
    r286raceB0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl, r286raceLoadStep,
    r286raceSpawnStep, applyOpt, Step.apply, State.charge, Ctl.next, Ctl.set,
    Ctl.branched, upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty,
    ↓reduceIte, List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil,
    Nat.or_zero, Nat.zero_or, noCap, r286race_entry_all hE, Nat.reduceAdd,
    Option.bind_none, List.find?_nil, Option.map_none, Option.getD_none, Option.elim_none,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega,
    show ¬ ((1 : Nat) = 0) by omega, show ¬ ((2 : Nat) = 1) by omega,
    show ¬ ((2 : Nat) = 0) by omega, show ¬ ((1 : Nat) = 2) by omega,
    show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl,
    show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The send of context `1` in trace A reads as the send of `1` on channel `0`. -/
theorem readStep_sendA10 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceSendStep M (r286raceA10 (M := M)) 1) =
      .send 1 ⟨0, 0, 1⟩ 0 false none := by
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceA10, r286raceA9, r286raceA8,
    r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2, r286raceA1,
    r286raceA0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl, r286raceLoadStep,
    r286raceSpawnStep, r286raceStoreStep, applyOpt, Step.apply, State.charge, Ctl.next,
    Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty,
    ↓reduceIte, List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil,
    Nat.or_zero, Nat.zero_or, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, Bool.false_eq_true,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ((none : Option Nat) != some 6) = true by rfl,
    show ((none : Option Nat) != some 7) = true by rfl, List.find?_nil, AccessKind.writes,
    eq_self_iff_true, if_true,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 0) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The send of context `0` in trace A reads as the send of `1` on channel `0`. -/
theorem readStep_sendA14 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceSendStep M (r286raceA14 (M := M)) 0) =
      .send 0 ⟨0, 0, 1⟩ 0 false none := by
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceA14, r286raceA13, r286raceA12,
    r286raceA11, r286raceA10, r286raceA9, r286raceA8, r286raceA7, r286raceA6, r286raceA5,
    r286raceA4, r286raceA3, r286raceA2, r286raceA1, r286raceA0, r286raceSucc,
    r286raceConstCtl, r286raceLoadCtl, r286raceLoadStep, r286raceSpawnStep,
    r286raceStoreStep, applyOpt, Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero,
    Nat.zero_or, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, Bool.false_eq_true,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ((none : Option Nat) != some 6) = true by rfl,
    show ((none : Option Nat) != some 7) = true by rfl, List.find?_nil, AccessKind.writes,
    eq_self_iff_true, if_true,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 0) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The send of context `0` in trace B reads as the send of `1` on channel `0`. -/
theorem readStep_sendB6 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceSendStep M (r286raceB6 (M := M)) 0) =
      .send 0 ⟨0, 0, 1⟩ 0 false none := by
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceB6, r286raceB5, r286raceB4,
    r286raceB3, r286raceB2, r286raceB1, r286raceB0, r286raceSucc, r286raceConstCtl,
    r286raceLoadCtl, r286raceLoadStep, r286raceSpawnStep, r286raceStoreStep, applyOpt,
    Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel,
    CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons,
    List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, noCap,
    Option.map_none, Option.getD_none, Option.elim_none, r286race_entry_all hE,
    Nat.reduceAdd, Bool.false_eq_true,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ((none : Option Nat) != some 6) = true by rfl,
    show ((none : Option Nat) != some 7) = true by rfl,
    show ((none : Option Nat) != some 9) = true by rfl,
    show ((none : Option Nat) != some 10) = true by rfl, List.find?_nil, AccessKind.writes,
    eq_self_iff_true, if_true,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 0) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The send of context `1` in trace B reads as the send of `1` on channel `0`. -/
theorem readStep_sendB12 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceSendStep M (r286raceB12 (M := M)) 1) =
      .send 1 ⟨0, 0, 1⟩ 0 false none := by
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceB12, r286raceB11, r286raceB10,
    r286raceB9, r286raceB8, r286raceB7, r286raceB6, r286raceB5, r286raceB4, r286raceB3,
    r286raceB2, r286raceB1, r286raceB0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl,
    r286raceLoadStep, r286raceSpawnStep, r286raceStoreStep, applyOpt, Step.apply,
    State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init,
    codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons, List.filter_nil,
    List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, noCap, Option.map_none,
    Option.getD_none, Option.elim_none, r286race_entry_all hE, Nat.reduceAdd,
    Bool.false_eq_true,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ((none : Option Nat) != some 6) = true by rfl,
    show ((none : Option Nat) != some 7) = true by rfl,
    show ((none : Option Nat) != some 9) = true by rfl,
    show ((none : Option Nat) != some 10) = true by rfl, List.find?_nil, AccessKind.writes,
    eq_self_iff_true, if_true,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 0) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The first load of trace A reads word `0` from no visible update. -/
theorem readStep_loadA1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0])
      (r286raceLoadStep M (r286raceA1 (M := M)) 0) =
      .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1 := by
  show AB.readStep s (r286raceRunEvsA.take 2) (r286raceLoadStep M (r286raceA1 (M := M)) 0) = _
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuA1,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceA1, r286raceA0,
    r286raceSucc, r286raceConstCtl, applyOpt, Step.apply, State.charge, Ctl.next, Ctl.set,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero,
    Nat.zero_or, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq, AccessKind.writes, readsFrom,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The load of context `1` in trace A reads word `0` from no visible update. -/
theorem readStep_loadA5 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.spawn 0 1 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 1 1 false] ++
        [.touch 1 0 0])
      (r286raceLoadStep M (r286raceA5 (M := M)) 1) =
      .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1 := by
  show AB.readStep s (r286raceRunEvsA.take 12) (r286raceLoadStep M (r286raceA5 (M := M)) 1) = _
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuA5,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceA5, r286raceA4,
    r286raceA3, r286raceA2, r286raceA1, r286raceA0, r286raceSucc, r286raceConstCtl,
    r286raceLoadCtl, r286raceSpawnStep, applyOpt, Step.apply, State.charge, Ctl.next,
    Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty,
    ↓reduceIte, List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil,
    Nat.or_zero, Nat.zero_or, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq, AccessKind.writes, readsFrom,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The load of context `1` in trace A reads `1` from the store at index `20`. -/
theorem readStep_loadA9 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.spawn 0 1 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 1 1 false] ++
        [.touch 1 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 1 1 false] ++ [.touch 1 0 0] ++ [.tick 1 1 false] ++ [.touch 1 0 0] ++
        [.spawn 1 1 0] ++ [.tick 1 1 false] ++ [.touch 1 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨1, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1] ++
        [.tick 1 1 false] ++ [.touch 1 0 0])
      (r286raceLoadStep M (r286raceA9 (M := M)) 1) =
      .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 20, 8, 0, 0⟩ none 1 := by
  show AB.readStep s (r286raceRunEvsA.take 23) (r286raceLoadStep M (r286raceA9 (M := M)) 1) = _
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuA9,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceA9, r286raceA8,
    r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2, r286raceA1,
    r286raceA0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl, r286raceSpawnStep,
    r286raceStoreStep, applyOpt, Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero,
    Nat.zero_or, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq, AccessKind.writes, readsFrom,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The second load of context `0` in trace A reads `1` from the store at index `32`. -/
theorem readStep_loadA13 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.spawn 0 1 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 1 1 false] ++
        [.touch 1 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 1 1 false] ++ [.touch 1 0 0] ++ [.tick 1 1 false] ++ [.touch 1 0 0] ++
        [.spawn 1 1 0] ++ [.tick 1 1 false] ++ [.touch 1 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨1, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1] ++
        [.tick 1 1 false] ++ [.touch 1 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 20, 8, 0, 0⟩ none 1] ++
        [.tick 1 1 false] ++ [.touch 1 0 0] ++ [.send 1 ⟨0, 0, 1⟩ 0 false none] ++
        [.tick 1 1 false] ++ [.touch 1 0 0] ++ [.endCtx 1] ++ [.tick 1 1 false] ++
        [.touch 1 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0])
      (r286raceLoadStep M (r286raceA13 (M := M)) 0) =
      .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 32, 8, 0, 0⟩ none 1 := by
  show AB.readStep s (r286raceRunEvsA.take 35) (r286raceLoadStep M (r286raceA13 (M := M)) 0) = _
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuA13,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceA13, r286raceA12,
    r286raceA11, r286raceA10, r286raceA9, r286raceA8, r286raceA7, r286raceA6, r286raceA5,
    r286raceA4, r286raceA3, r286raceA2, r286raceA1, r286raceA0, r286raceSucc,
    r286raceConstCtl, r286raceLoadCtl, r286raceSpawnStep, r286raceStoreStep,
    r286raceSendStep, applyOpt, Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero,
    Nat.zero_or, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq, AccessKind.writes, readsFrom,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The first load of trace B reads word `0` from no visible update. -/
theorem readStep_loadB1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0])
      (r286raceLoadStep M (r286raceB1 (M := M)) 0) =
      .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1 := by
  show AB.readStep s (r286raceRunEvsB.take 2) (r286raceLoadStep M (r286raceB1 (M := M)) 0) = _
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuB1,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceB1, r286raceB0,
    r286raceSucc, r286raceConstCtl, applyOpt, Step.apply, State.charge, Ctl.next, Ctl.set,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero,
    Nat.zero_or, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq, AccessKind.writes, readsFrom,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The second load of context `0` in trace B reads `1` from the store at index `10`. -/
theorem readStep_loadB5 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.spawn 0 1 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0])
      (r286raceLoadStep M (r286raceB5 (M := M)) 0) =
      .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1 := by
  show AB.readStep s (r286raceRunEvsB.take 13) (r286raceLoadStep M (r286raceB5 (M := M)) 0) = _
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuB5,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceB5, r286raceB4,
    r286raceB3, r286raceB2, r286raceB1, r286raceB0, r286raceSucc, r286raceConstCtl,
    r286raceLoadCtl, r286raceSpawnStep, r286raceStoreStep, applyOpt, Step.apply,
    State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init,
    codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons, List.filter_nil,
    List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, noCap, Option.map_none,
    Option.getD_none, Option.elim_none, r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq,
    AccessKind.writes, readsFrom, show ((none : Option Nat) != some 4) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The load of context `1` in trace B reads `1` from the store at index `10`. -/
theorem readStep_loadB9 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.spawn 0 1 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.send 0 ⟨0, 0, 1⟩ 0 false none] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.endCtx 0] ++ [.tick 0 1 false] ++
        [.touch 0 0 0] ++ [.tick 1 1 false] ++ [.touch 1 0 0])
      (r286raceLoadStep M (r286raceB9 (M := M)) 1) =
      .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1 := by
  show AB.readStep s (r286raceRunEvsB.take 24) (r286raceLoadStep M (r286raceB9 (M := M)) 1) = _
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuB9,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceB9, r286raceB8,
    r286raceB7, r286raceB6, r286raceB5, r286raceB4, r286raceB3, r286raceB2, r286raceB1,
    r286raceB0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl, r286raceSpawnStep,
    r286raceStoreStep, r286raceSendStep, applyOpt, Step.apply, State.charge, Ctl.next,
    Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty,
    ↓reduceIte, List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil,
    Nat.or_zero, Nat.zero_or, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq, AccessKind.writes, readsFrom,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- The second load of context `1` in trace B reads `1` from the store at index `10`. -/
theorem readStep_loadB11 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.spawn 0 1 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.send 0 ⟨0, 0, 1⟩ 0 false none] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.endCtx 0] ++ [.tick 0 1 false] ++
        [.touch 0 0 0] ++ [.tick 1 1 false] ++ [.touch 1 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1] ++
        [.tick 1 1 false] ++ [.touch 1 0 0] ++ [.tick 1 1 false] ++ [.touch 1 0 0])
      (r286raceLoadStep M (r286raceB11 (M := M)) 1) =
      .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1 := by
  show AB.readStep s (r286raceRunEvsB.take 29) (r286raceLoadStep M (r286raceB11 (M := M)) 1) = _
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuB12,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceB11, r286raceB10,
    r286raceB9, r286raceB8, r286raceB7, r286raceB6, r286raceB5, r286raceB4, r286raceB3,
    r286raceB2, r286raceB1, r286raceB0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl,
    r286raceSpawnStep, r286raceStoreStep, r286raceSendStep, applyOpt, Step.apply,
    State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init,
    codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons, List.filter_nil,
    List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, noCap, Option.map_none,
    Option.getD_none, Option.elim_none, r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq,
    AccessKind.writes, readsFrom, show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl]

/-- Trace A as an execution. -/
noncomputable def r286raceRunXA {M : CodeModel} : Execution :=
  Execution.ofList r286raceRunEvsA (M.initDom r286race) (durableOfText r286race)

/-- Trace B as an execution. -/
noncomputable def r286raceRunXB {M : CodeModel} : Execution :=
  Execution.ofList r286raceRunEvsB (M.initDom r286race) (durableOfText r286race)

end Gabbro.Core.Goal.M1.RefNamed
