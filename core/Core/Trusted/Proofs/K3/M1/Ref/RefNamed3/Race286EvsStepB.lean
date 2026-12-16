module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286EvsStep

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The load readings of trace B (NV:286), continued from `Race286EvsStep`:
  each load reads its explicit prefix and the visible update there.
-/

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
    List.find?_nil,
    show ((none : Option Nat) != some 5) = true by rfl,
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
    List.find?_nil,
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
    List.find?_nil,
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
