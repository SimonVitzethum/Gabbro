module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286EvsStep

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The store, send and load steps of the two race traces (NV:286) whose access label
  is positive, read step by step in two phases: first the access arms by their
  own equations, then the remaining computation. Split out of `Race286EvsStep` for size.
-/

/-- The store of context `0` in trace A reads as the relaxed write of `1` at word `0`. -/
theorem readStep_storeA13 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceStoreStep M (r286raceA12 (M := M)) 0) =
      .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 1 <<< 64⟩ none 1 := by
  have hjoin := r286race_joinAt_none hE
    simp only [AB.readStep, r286raceStoreStep, AB.toHandle, Ctl.atJoin, hjoin, Ctl.addr,
    wrapLoc, joinLabel, Ctl.ctlLab, r286raceA12, r286raceA11, r286raceA10, r286raceA9,
    r286raceA8, r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2,
    r286raceA1, r286raceA0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl,
    r286raceLoadStep, r286raceSpawnStep, r286raceStoreStep, r286raceSendStep, applyOpt,
    apply_access_nonpos, apply_access_pos, State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel,
    CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons,
    List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap,
    Option.bind_none, List.find?_nil, Option.map_none, Option.getD_none, Option.elim_none,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    r286race_entry_all hE, Nat.reduceAdd,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]
  simp only [AB.readStep, r286raceStoreStep, AB.toHandle, Ctl.atJoin, hjoin, Ctl.addr,
    wrapLoc, joinLabel, Ctl.ctlLab, r286raceA12, r286raceA11, r286raceA10, r286raceA9,
    r286raceA8, r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2,
    r286raceA1, r286raceA0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl,
    r286raceLoadStep, r286raceSpawnStep, r286raceStoreStep, r286raceSendStep, applyOpt,
    apply_access_nonpos, apply_access_pos, Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel,
    CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons,
    List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap,
    Option.bind_none, List.find?_nil, Option.map_none, Option.getD_none, Option.elim_none,
    show ((none : Option Nat) != some 4) = true by rfl,
    show ((none : Option Nat) != some 5) = true by rfl,
    r286race_entry_all hE, Nat.reduceAdd,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]

/-- The store of context `0` in trace B reads as the relaxed write of `1` at word `0`. -/
theorem readStep_storeB5 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceStoreStep M (r286raceB4 (M := M)) 0) =
      .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 1 <<< 64⟩ none 1 := by
  have hjoin := r286race_joinAt_none hE
  simp only [AB.readStep, r286raceStoreStep, AB.toHandle, Ctl.atJoin, hjoin, Ctl.addr,
    wrapLoc, joinLabel, Ctl.ctlLab, r286raceB4, r286raceB3, r286raceB2, r286raceB1,
    r286raceB0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl, r286raceLoadStep,
    r286raceSpawnStep, applyOpt, apply_access_nonpos, apply_access_pos, Step.apply, State.charge, Ctl.next, Ctl.set,
    Ctl.branched, upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty,
    ↓reduceIte, List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil,
    Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, r286race_entry_all hE, Nat.reduceAdd,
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
      .send 1 ⟨0, 1 <<< 64, 1⟩ 0 false none := by
  have hjoin := r286race_joinAt_none hE
    simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceA10, r286raceA9, r286raceA8,
    r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2, r286raceA1,
    r286raceA0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl, r286raceLoadStep,
    r286raceSpawnStep, r286raceStoreStep, applyOpt, apply_access_nonpos, apply_access_pos, State.charge, Ctl.next,
    Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty,
    ↓reduceIte, List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil,
    Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none, Option.getD_none, Option.elim_none,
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
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]
  simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceA10, r286raceA9, r286raceA8,
    r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2, r286raceA1,
    r286raceA0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl, r286raceLoadStep,
    r286raceSpawnStep, r286raceStoreStep, applyOpt, apply_access_nonpos, apply_access_pos, Step.apply, State.charge, Ctl.next,
    Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty,
    ↓reduceIte, List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil,
    Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none, Option.getD_none, Option.elim_none,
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
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]

/-- The send of context `0` in trace A reads as the send of `1` on channel `0`. -/
theorem readStep_sendA14 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceSendStep M (r286raceA14 (M := M)) 0) =
      .send 0 ⟨0, 1 <<< 64, 1⟩ 0 false none := by
  have hjoin := r286race_joinAt_none hE
    simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceA14, r286raceA13, r286raceA12,
    r286raceA11, r286raceA10, r286raceA9, r286raceA8, r286raceA7, r286raceA6, r286raceA5,
    r286raceA4, r286raceA3, r286raceA2, r286raceA1, r286raceA0, r286raceSucc,
    r286raceConstCtl, r286raceLoadCtl, r286raceLoadStep, r286raceSpawnStep,
    r286raceStoreStep, applyOpt, apply_access_nonpos, apply_access_pos, State.charge, Ctl.next, Ctl.set, Ctl.branched,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none, Option.getD_none, Option.elim_none,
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
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]
  simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceA14, r286raceA13, r286raceA12,
    r286raceA11, r286raceA10, r286raceA9, r286raceA8, r286raceA7, r286raceA6, r286raceA5,
    r286raceA4, r286raceA3, r286raceA2, r286raceA1, r286raceA0, r286raceSucc,
    r286raceConstCtl, r286raceLoadCtl, r286raceLoadStep, r286raceSpawnStep,
    r286raceStoreStep, applyOpt, apply_access_nonpos, apply_access_pos, Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none, Option.getD_none, Option.elim_none,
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
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]

/-- The send of context `0` in trace B reads as the send of `1` on channel `0`. -/
theorem readStep_sendB6 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceSendStep M (r286raceB6 (M := M)) 0) =
      .send 0 ⟨0, 1 <<< 64, 1⟩ 0 false none := by
  have hjoin := r286race_joinAt_none hE
    simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceB6, r286raceB5, r286raceB4,
    r286raceB3, r286raceB2, r286raceB1, r286raceB0, r286raceSucc, r286raceConstCtl,
    r286raceLoadCtl, r286raceLoadStep, r286raceSpawnStep, r286raceStoreStep, applyOpt,
    apply_access_nonpos, apply_access_pos, State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel,
    CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons,
    List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap,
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
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]
  simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceB6, r286raceB5, r286raceB4,
    r286raceB3, r286raceB2, r286raceB1, r286raceB0, r286raceSucc, r286raceConstCtl,
    r286raceLoadCtl, r286raceLoadStep, r286raceSpawnStep, r286raceStoreStep, applyOpt,
    apply_access_nonpos, apply_access_pos, Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel,
    CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons,
    List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap,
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
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]

/-- The send of context `1` in trace B reads as the send of `1` on channel `0`. -/
theorem readStep_sendB12 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (evs : List Ev) :
    AB.readStep s evs (r286raceSendStep M (r286raceB12 (M := M)) 1) =
      .send 1 ⟨0, 1 <<< 64, 1⟩ 0 false none := by
  have hjoin := r286race_joinAt_none hE
    simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceB12, r286raceB11, r286raceB10,
    r286raceB9, r286raceB8, r286raceB7, r286raceB6, r286raceB5, r286raceB4, r286raceB3,
    r286raceB2, r286raceB1, r286raceB0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl,
    r286raceLoadStep, r286raceSpawnStep, r286raceStoreStep, applyOpt, apply_access_nonpos, apply_access_pos, Step.apply,
    State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init,
    codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons, List.filter_nil,
    List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none,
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
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]
  simp only [AB.readStep, r286raceSendStep, AB.toMessage, Option.bind_none, Bool.false_and,
    Ctl.addr, wrapLoc,
    Ctl.atJoin, hjoin, joinLabel, Ctl.ctlLab, r286raceB12, r286raceB11, r286raceB10,
    r286raceB9, r286raceB8, r286raceB7, r286raceB6, r286raceB5, r286raceB4, r286raceB3,
    r286raceB2, r286raceB1, r286raceB0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl,
    r286raceLoadStep, r286raceSpawnStep, r286raceStoreStep, applyOpt, apply_access_nonpos, apply_access_pos, Step.apply,
    State.charge, Ctl.next, Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init,
    codeInit, Ctl.init, State.empty, ↓reduceIte, List.filter_cons, List.filter_nil,
    List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none,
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
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]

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
    r286raceSucc, r286raceConstCtl, applyOpt, apply_access_nonpos, apply_access_pos, Step.apply, State.charge, Ctl.next, Ctl.set,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none, Option.getD_none, Option.elim_none,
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
    r286raceLoadCtl, r286raceSpawnStep, applyOpt, apply_access_nonpos, apply_access_pos, Step.apply, State.charge, Ctl.next,
    Ctl.set, Ctl.branched, upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty,
    ↓reduceIte, List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil,
    Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none, Option.getD_none, Option.elim_none,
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
        [.access ⟨0, 0, false⟩ ⟨1, .write, 0, .rlx, 1, none, 8, 0, 1 <<< 64⟩ none 1] ++
        [.tick 1 1 false] ++ [.touch 1 0 0])
      (r286raceLoadStep M (r286raceA9 (M := M)) 1) =
      .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 20, 8, 0, 0⟩ none 1 := by
  show AB.readStep s (r286raceRunEvsA.take 23) (r286raceLoadStep M (r286raceA9 (M := M)) 1) = _
  have hjoin := r286race_joinAt_none hE
    simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuA9,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceA9, r286raceA8,
    r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2, r286raceA1,
    r286raceA0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl, r286raceSpawnStep,
    r286raceStoreStep, applyOpt, apply_access_nonpos, apply_access_pos, State.charge, Ctl.next, Ctl.set, Ctl.branched,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq, AccessKind.writes, readsFrom,
    show ((none : Option Nat) != some 4) = true by rfl,
    List.find?_nil,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuA9,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceA9, r286raceA8,
    r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2, r286raceA1,
    r286raceA0, r286raceSucc, r286raceConstCtl, r286raceLoadCtl, r286raceSpawnStep,
    r286raceStoreStep, applyOpt, apply_access_nonpos, apply_access_pos, Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq, AccessKind.writes, readsFrom,
    show ((none : Option Nat) != some 4) = true by rfl,
    List.find?_nil,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]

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
        [.access ⟨0, 0, false⟩ ⟨1, .write, 0, .rlx, 1, none, 8, 0, 1 <<< 64⟩ none 1] ++
        [.tick 1 1 false] ++ [.touch 1 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 20, 8, 0, 0⟩ none 1] ++
        [.tick 1 1 false] ++ [.touch 1 0 0] ++ [.send 1 ⟨0, 1 <<< 64, 1⟩ 0 false none] ++
        [.tick 1 1 false] ++ [.touch 1 0 0] ++ [.endCtx 1] ++ [.tick 1 1 false] ++
        [.touch 1 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 1 <<< 64⟩ none 1] ++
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
    r286raceSendStep, applyOpt, apply_access_nonpos, apply_access_pos, State.charge, Ctl.next, Ctl.set, Ctl.branched,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq, AccessKind.writes, readsFrom,
    show ((none : Option Nat) != some 4) = true by rfl,
    List.find?_nil,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, Option.bind_none, hs, vuA13,
    Ctl.atJoin, hjoin, Ctl.addr, wrapLoc, joinLabel, Ctl.ctlLab, r286raceA13, r286raceA12,
    r286raceA11, r286raceA10, r286raceA9, r286raceA8, r286raceA7, r286raceA6, r286raceA5,
    r286raceA4, r286raceA3, r286raceA2, r286raceA1, r286raceA0, r286raceSucc,
    r286raceConstCtl, r286raceLoadCtl, r286raceSpawnStep, r286raceStoreStep,
    r286raceSendStep, applyOpt, apply_access_nonpos, apply_access_pos, Step.apply, State.charge, Ctl.next, Ctl.set, Ctl.branched,
    upd, cellLabel, CodeModel.init, codeInit, Ctl.init, State.empty, ↓reduceIte,
    List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil, Nat.or_zero, Nat.zero_or, Nat.or_self, noCap, Option.map_none, Option.getD_none, Option.elim_none,
    r286race_entry_all hE, Nat.reduceAdd, reduceCtorEq, AccessKind.writes, readsFrom,
    show ((none : Option Nat) != some 4) = true by rfl,
    List.find?_nil,
    show ((none : Option Nat) != some 5) = true by rfl,
    show ¬ ((0 : Nat) = 1) by omega, show ¬ ((1 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((1 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 2) by omega,
    show ((1 : Nat) % 2 ^ 64 = 1) by rfl, show ((0 : Nat) % 2 ^ 64 = 0) by rfl,
    zero_lt_one_shiftLeft_eq_true, zero_lt_zero_eq_false, not_false_eq_true]

end Gabbro.Core.Goal.M1.RefNamed
