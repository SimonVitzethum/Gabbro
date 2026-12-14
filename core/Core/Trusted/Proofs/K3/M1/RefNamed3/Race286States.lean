module

public import Core.Trusted.Proofs.K3.M1.RefNamed3.Race286Steps

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The two runs of the race text `r286race` (NV:286) over A, as successor chains.
  Trace A: context `0` loads `0`, branches fall-through and spawns context `1`; context
  `1` runs the fall-through (stores `1`, loads `1`, sends, stops); context `0` then
  stores, loads, sends and stops. Trace B: context `0` runs to its stop first; context
  `1` then loads `1`, branches taken, loads again, sends and stops.
-/

/-- Trace A, state `0`: the initial state. -/
noncomputable def r286raceA0 {M : CodeModel} : CSys := M.init r286race

/-- Trace A, after the constant of context `0`. -/
noncomputable def r286raceA1 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA0 (M := M)) 0 none (r286raceConstCtl M (r286raceA0 (M := M)) 0)

/-- Trace A, after the first load of context `0`. -/
noncomputable def r286raceA2 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA1 (M := M)) 0 (some (r286raceLoadStep M (r286raceA1 (M := M)) 0))
    (r286raceLoadCtl M (r286raceA1 (M := M)) 0)

/-- Trace A, after the fall-through branch of context `0`. -/
noncomputable def r286raceA3 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA2 (M := M)) 0 none
    ((((r286raceA2 (M := M)).ctl 0).atJoin (M.code r286race)).branched 1
      ((((r286raceA2 (M := M)).ctl 0).atJoin (M.code r286race)).pc + 1))

/-- Trace A, after the spawn of context `1` by context `0`. -/
noncomputable def r286raceA4 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA3 (M := M)) 0 (some (r286raceSpawnStep M (r286raceA3 (M := M)) 0))
    ((((r286raceA3 (M := M)).ctl 0).atJoin (M.code r286race)).next)

/-- Trace A, after the constant of context `1`. -/
noncomputable def r286raceA5 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA4 (M := M)) 1 none (r286raceConstCtl M (r286raceA4 (M := M)) 1)

/-- Trace A, after the first load of context `1`. -/
noncomputable def r286raceA6 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA5 (M := M)) 1 (some (r286raceLoadStep M (r286raceA5 (M := M)) 1))
    (r286raceLoadCtl M (r286raceA5 (M := M)) 1)

/-- Trace A, after the fall-through branch of context `1`. -/
noncomputable def r286raceA7 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA6 (M := M)) 1 none
    ((((r286raceA6 (M := M)).ctl 1).atJoin (M.code r286race)).branched 1
      ((((r286raceA6 (M := M)).ctl 1).atJoin (M.code r286race)).pc + 1))

/-- Trace A, after the store of context `1`. -/
noncomputable def r286raceA8 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA7 (M := M)) 1 (some (r286raceStoreStep M (r286raceA7 (M := M)) 1))
    ((((r286raceA7 (M := M)).ctl 1).atJoin (M.code r286race)).next)

/-- Trace A, after the spawn of context `1` by context `1`. -/
noncomputable def r286raceA9 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA8 (M := M)) 1 (some (r286raceSpawnStep M (r286raceA8 (M := M)) 1))
    ((((r286raceA8 (M := M)).ctl 1).atJoin (M.code r286race)).next)

/-- Trace A, after the second load of context `1`. -/
noncomputable def r286raceA10 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA9 (M := M)) 1 (some (r286raceLoadStep M (r286raceA9 (M := M)) 1))
    (r286raceLoadCtl M (r286raceA9 (M := M)) 1)

/-- Trace A, after the send of context `1`. -/
noncomputable def r286raceA11 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA10 (M := M)) 1 (some (r286raceSendStep M (r286raceA10 (M := M)) 1))
    ((((r286raceA10 (M := M)).ctl 1).atJoin (M.code r286race)).next)

/-- Trace A, after the stop of context `1`. -/
noncomputable def r286raceA12 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA11 (M := M)) 1 (some (.endCtx 1))
    (((r286raceA11 (M := M)).ctl 1).atJoin (M.code r286race))

/-- Trace A, after the store of context `0`. -/
noncomputable def r286raceA13 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA12 (M := M)) 0 (some (r286raceStoreStep M (r286raceA12 (M := M)) 0))
    ((((r286raceA12 (M := M)).ctl 0).atJoin (M.code r286race)).next)

/-- Trace A, after the second load of context `0`. -/
noncomputable def r286raceA14 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA13 (M := M)) 0 (some (r286raceLoadStep M (r286raceA13 (M := M)) 0))
    (r286raceLoadCtl M (r286raceA13 (M := M)) 0)

/-- Trace A, after the send of context `0`. -/
noncomputable def r286raceA15 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA14 (M := M)) 0 (some (r286raceSendStep M (r286raceA14 (M := M)) 0))
    ((((r286raceA14 (M := M)).ctl 0).atJoin (M.code r286race)).next)

/-- Trace A, after the stop of context `0`. -/
noncomputable def r286raceA16 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA15 (M := M)) 0 (some (.endCtx 0))
    (((r286raceA15 (M := M)).ctl 0).atJoin (M.code r286race))

/-- Trace A labels: the sixteen `act` labels of its steps. -/
noncomputable def r286raceLabelsA {M : CodeModel} : List (Option CEv) :=
  [some (.act 0 none false 1 0 0 false),
    some (.act 0 (some (r286raceLoadStep M (r286raceA1 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 none false 1 0 0 false),
    some (.act 0 (some (r286raceSpawnStep M (r286raceA3 (M := M)) 0)) true 1 0 0 false),
    some (.act 1 none false 1 0 0 false),
    some (.act 1 (some (r286raceLoadStep M (r286raceA5 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 none false 1 0 0 false),
    some (.act 1 (some (r286raceStoreStep M (r286raceA7 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (r286raceSpawnStep M (r286raceA8 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (r286raceLoadStep M (r286raceA9 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (r286raceSendStep M (r286raceA10 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (.endCtx 1)) true 1 0 0 false),
    some (.act 0 (some (r286raceStoreStep M (r286raceA12 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (r286raceLoadStep M (r286raceA13 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (r286raceSendStep M (r286raceA14 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (.endCtx 0)) true 1 0 0 false)]

/-- Trace B, state `0`: the initial state. -/
noncomputable def r286raceB0 {M : CodeModel} : CSys := M.init r286race

/-- Trace B, after the constant of context `0`. -/
noncomputable def r286raceB1 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB0 (M := M)) 0 none (r286raceConstCtl M (r286raceB0 (M := M)) 0)

/-- Trace B, after the first load of context `0`. -/
noncomputable def r286raceB2 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB1 (M := M)) 0 (some (r286raceLoadStep M (r286raceB1 (M := M)) 0))
    (r286raceLoadCtl M (r286raceB1 (M := M)) 0)

/-- Trace B, after the fall-through branch of context `0`. -/
noncomputable def r286raceB3 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB2 (M := M)) 0 none
    ((((r286raceB2 (M := M)).ctl 0).atJoin (M.code r286race)).branched 1
      ((((r286raceB2 (M := M)).ctl 0).atJoin (M.code r286race)).pc + 1))

/-- Trace B, after the store of context `0`. -/
noncomputable def r286raceB4 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB3 (M := M)) 0 (some (r286raceStoreStep M (r286raceB3 (M := M)) 0))
    ((((r286raceB3 (M := M)).ctl 0).atJoin (M.code r286race)).next)

/-- Trace B, after the spawn of context `1` by context `0`. -/
noncomputable def r286raceB5 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB4 (M := M)) 0 (some (r286raceSpawnStep M (r286raceB4 (M := M)) 0))
    ((((r286raceB4 (M := M)).ctl 0).atJoin (M.code r286race)).next)

/-- Trace B, after the second load of context `0`. -/
noncomputable def r286raceB6 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB5 (M := M)) 0 (some (r286raceLoadStep M (r286raceB5 (M := M)) 0))
    (r286raceLoadCtl M (r286raceB5 (M := M)) 0)

/-- Trace B, after the send of context `0`. -/
noncomputable def r286raceB7 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB6 (M := M)) 0 (some (r286raceSendStep M (r286raceB6 (M := M)) 0))
    ((((r286raceB6 (M := M)).ctl 0).atJoin (M.code r286race)).next)

/-- Trace B, after the stop of context `0`. -/
noncomputable def r286raceB8 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB7 (M := M)) 0 (some (.endCtx 0))
    (((r286raceB7 (M := M)).ctl 0).atJoin (M.code r286race))

/-- Trace B, after the constant of context `1`. -/
noncomputable def r286raceB9 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB8 (M := M)) 1 none (r286raceConstCtl M (r286raceB8 (M := M)) 1)

/-- Trace B, after the first load of context `1`. -/
noncomputable def r286raceB10 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB9 (M := M)) 1 (some (r286raceLoadStep M (r286raceB9 (M := M)) 1))
    (r286raceLoadCtl M (r286raceB9 (M := M)) 1)

/-- Trace B, after the taken branch of context `1`. -/
noncomputable def r286raceB11 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB10 (M := M)) 1 none
    ((((r286raceB10 (M := M)).ctl 1).atJoin (M.code r286race)).branched 1 9)

/-- Trace B, after the second load of context `1`. -/
noncomputable def r286raceB12 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB11 (M := M)) 1 (some (r286raceLoadStep M (r286raceB11 (M := M)) 1))
    (r286raceLoadCtl M (r286raceB11 (M := M)) 1)

/-- Trace B, after the send of context `1`. -/
noncomputable def r286raceB13 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB12 (M := M)) 1 (some (r286raceSendStep M (r286raceB12 (M := M)) 1))
    ((((r286raceB12 (M := M)).ctl 1).atJoin (M.code r286race)).next)

/-- Trace B, after the stop of context `1`. -/
noncomputable def r286raceB14 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB13 (M := M)) 1 (some (.endCtx 1))
    (((r286raceB13 (M := M)).ctl 1).atJoin (M.code r286race))

/-- Trace B labels: the fourteen `act` labels of its steps. -/
noncomputable def r286raceLabelsB {M : CodeModel} : List (Option CEv) :=
  [some (.act 0 none false 1 0 0 false),
    some (.act 0 (some (r286raceLoadStep M (r286raceB1 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 none false 1 0 0 false),
    some (.act 0 (some (r286raceStoreStep M (r286raceB3 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (r286raceSpawnStep M (r286raceB4 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (r286raceLoadStep M (r286raceB5 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (r286raceSendStep M (r286raceB6 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (.endCtx 0)) true 1 0 0 false),
    some (.act 1 none false 1 0 0 false),
    some (.act 1 (some (r286raceLoadStep M (r286raceB9 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 none false 1 0 0 false),
    some (.act 1 (some (r286raceLoadStep M (r286raceB11 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (r286raceSendStep M (r286raceB12 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (.endCtx 1)) true 1 0 0 false)]

/-- Probe: the first load of trace A branches on `0`. -/
theorem r286raceA2_reg1 {M : CodeModel} :
    (((r286raceA2 (M := M)).ctl 0).atJoin (M.code r286race)).reg 1 = 0 := by rfl

/-- Probe: the taken load of trace B branches on `1`. -/
theorem r286raceB10_reg1 {M : CodeModel} :
    (((r286raceB10 (M := M)).ctl 1).atJoin (M.code r286race)).reg 1 = 1 := by rfl

/-- Probe: context `1` is started in trace A after its spawn. -/
theorem r286raceA5_started1 {M : CodeModel} :
    (r286raceA5 (M := M)).ref.started 1 = true := by
  simp only [r286raceA5, r286raceA4, r286raceA3, r286raceA2, r286raceA1, r286raceA0,
    r286raceSucc, r286raceSpawnStep, r286raceConstCtl, r286raceLoadCtl, r286raceLoadStep,
    applyOpt,
    Step.apply, State.charge, Ctl.atJoin, Ctl.next, Ctl.set, Ctl.branched, upd,
    ↓reduceIte, CodeModel.init, codeInit, Ctl.init, State.empty, joinLabel, cellLabel,
    show ¬ ((0 : Nat) = 1) by omega, show ((1 : Nat) % 2 ^ 64 = 1) by rfl]

/-- Probe: the address of the first load of trace A is `0`. -/
theorem r286raceA1_addr {M : CodeModel} :
    (((r286raceA1 (M := M)).ctl 0).atJoin (M.code r286race)).addr 0 2 = 0 := by rfl

/-- Probe: word `0` before any store of trace A is `0`. -/
theorem r286raceA1_word0 {M : CodeModel} :
    (r286raceA1 (M := M)).ref.word 0 = 0 := by rfl

end Gabbro.Core.Goal.M1.RefNamed
