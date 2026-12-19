module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286Steps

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

/-- Trace A, after the spawn of context `1` by context `1`. -/
noncomputable def r286raceA8 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA7 (M := M)) 1 (some (r286raceSpawnStep M (r286raceA7 (M := M)) 1))
    ((((r286raceA7 (M := M)).ctl 1).atJoin (M.code r286race)).next)

/-- Trace A, after the store of context `1`. -/
noncomputable def r286raceA9 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceA8 (M := M)) 1 (some (r286raceStoreStep M (r286raceA8 (M := M)) 1))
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
  r286raceSucc (r286raceA11 (M := M)) 1 (some (.endCtx 1 (((r286raceA11 (M := M)).ctl 1).atJoin (M.code r286race)).ctlLab))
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
  r286raceSucc (r286raceA15 (M := M)) 0 (some (.endCtx 0 (((r286raceA15 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab))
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
    some (.act 1 (some (r286raceSpawnStep M (r286raceA7 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (r286raceStoreStep M (r286raceA8 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (r286raceLoadStep M (r286raceA9 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (r286raceSendStep M (r286raceA10 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (.endCtx 1 (((r286raceA11 (M := M)).ctl 1).atJoin (M.code r286race)).ctlLab)) true 1 0 0 false),
    some (.act 0 (some (r286raceStoreStep M (r286raceA12 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (r286raceLoadStep M (r286raceA13 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (r286raceSendStep M (r286raceA14 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (.endCtx 0 (((r286raceA15 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab)) true 1 0 0 false)]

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

/-- Trace B, after the spawn of context `1` by context `0`. -/
noncomputable def r286raceB4 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB3 (M := M)) 0 (some (r286raceSpawnStep M (r286raceB3 (M := M)) 0))
    ((((r286raceB3 (M := M)).ctl 0).atJoin (M.code r286race)).next)

/-- Trace B, after the store of context `0`. -/
noncomputable def r286raceB5 {M : CodeModel} : CSys :=
  r286raceSucc (r286raceB4 (M := M)) 0 (some (r286raceStoreStep M (r286raceB4 (M := M)) 0))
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
  r286raceSucc (r286raceB7 (M := M)) 0 (some (.endCtx 0 (((r286raceB7 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab))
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
  r286raceSucc (r286raceB13 (M := M)) 1 (some (.endCtx 1 (((r286raceB13 (M := M)).ctl 1).atJoin (M.code r286race)).ctlLab))
    (((r286raceB13 (M := M)).ctl 1).atJoin (M.code r286race))

/-- Trace B labels: the fourteen `act` labels of its steps. -/
noncomputable def r286raceLabelsB {M : CodeModel} : List (Option CEv) :=
  [some (.act 0 none false 1 0 0 false),
    some (.act 0 (some (r286raceLoadStep M (r286raceB1 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 none false 1 0 0 false),
    some (.act 0 (some (r286raceSpawnStep M (r286raceB3 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (r286raceStoreStep M (r286raceB4 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (r286raceLoadStep M (r286raceB5 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (r286raceSendStep M (r286raceB6 (M := M)) 0)) true 1 0 0 false),
    some (.act 0 (some (.endCtx 0 (((r286raceB7 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab)) true 1 0 0 false),
    some (.act 1 none false 1 0 0 false),
    some (.act 1 (some (r286raceLoadStep M (r286raceB9 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 none false 1 0 0 false),
    some (.act 1 (some (r286raceLoadStep M (r286raceB11 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (r286raceSendStep M (r286raceB12 (M := M)) 1)) true 1 0 0 false),
    some (.act 1 (some (.endCtx 1 (((r286raceB13 (M := M)).ctl 1).atJoin (M.code r286race)).ctlLab)) true 1 0 0 false)]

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

/-- Probe: successors preserve started through the tick. -/
theorem r286raceSucc_started {u : CSys} {c c' : Ctx} {r : Option Step} {l : Ctl} :
    (r286raceSucc u c r l).ref.started c' = (applyOpt u.ref r).started c' := rfl

/-- Probe: successors preserve ended through the tick. -/
theorem r286raceSucc_ended {u : CSys} {c c' : Ctx} {r : Option Step} {l : Ctl} :
    (r286raceSucc u c r l).ref.ended c' = (applyOpt u.ref r).ended c' := rfl

/-- Probe: an access step preserves started. -/
theorem r286raceApply_started_access {s : State} {c c' : Ctx} {via : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} :
    (Step.apply s (.access c via ev a d)).started c' = s.started c' := rfl

/-- Probe: a send step preserves ended. -/
theorem r286raceApply_ended_send {s : State} {c c' : Ctx} {m : Msg} {ch : Nat}
    {rel : Bool} {a : Option Msg} :
    (Step.apply s (.send c m ch rel a)).ended c' = s.ended c' := rfl

/-- Probe: the spawn step updates started. -/
theorem r286raceApply_started_spawn {s : State} {c c' d : Ctx} {dom : Nat} :
    (Step.apply s (.spawn c c' dom)).started = upd s.started c' true := rfl

/-- Probe: the end step updates ended. -/
theorem r286raceApply_ended_end {s : State} {c c' : Ctx} :
    (Step.apply s (.endCtx c shp)).ended = upd s.ended c true := rfl

/-- Probe: register `0` of context `0` in trace A at its spawn is `1`. -/
theorem r286raceA3_reg0 {M : CodeModel} :
    (((r286raceA3 (M := M)).ctl 0).atJoin (M.code r286race)).reg 0 = 1 := by rfl

/-- A send step preserves started. -/
theorem r286raceApply_started_send {s : State} {c c' : Ctx} {m : Msg} {ch : Nat}
    {rel : Bool} {a : Option Msg} :
    (Step.apply s (.send c m ch rel a)).started c' = s.started c' := rfl

/-- An access step preserves ended. -/
theorem r286raceApply_ended_access {s : State} {c c' : Ctx} {via : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} :
    (Step.apply s (.access c via ev a d)).ended c' = s.ended c' := rfl

/-- A spawn step preserves ended. -/
theorem r286raceApply_ended_spawn {s : State} {c c' d : Ctx} {dom : Nat} :
    (Step.apply s (.spawn c c' dom)).ended c' = s.ended c' := rfl

/-- The end step preserves started. -/
theorem r286raceApply_started_end {s : State} {c c' : Ctx} :
    (Step.apply s (.endCtx c shp)).started c' = s.started c' := rfl

/-- Every context starts at address `1` in the initial state. -/
theorem r286race_init_pc {M : CodeModel} (hE : M.elaborate = elaborateText) (c : Ctx) :
    ((M.init r286race).ctl c).pc = 1 := by
  show (Ctl.init (M.code r286race) c).pc = 1
  simp only [Ctl.init, r286race_entry_all hE]

/-- Trace A, program counters of context `0`. -/
theorem r286raceA0_pc {M : CodeModel} (hE : M.elaborate = elaborateText) (c : Ctx) :
    ((r286raceA0 (M := M)).ctl c).pc = 1 :=
  r286race_init_pc hE c

theorem r286raceA1_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA1 (M := M)).ctl 0).pc = 2 := by
  simp only [r286raceA1, r286raceA0, r286raceSucc, upd, ↓reduceIte, r286raceConstCtl,
    Ctl.next, Ctl.set, Ctl.atJoin, r286race_init_pc hE]

theorem r286raceA2_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA2 (M := M)).ctl 0).pc = 3 := by
  simp only [r286raceA2, r286raceSucc, upd, ↓reduceIte, r286raceLoadCtl, Ctl.next, Ctl.set,
    Ctl.atJoin, r286raceA1_pc0 hE]

theorem r286raceA3_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA3 (M := M)).ctl 0).pc = 4 := by
  simp only [r286raceA3, r286raceSucc, upd, ↓reduceIte, Ctl.branched, Ctl.atJoin,
    r286raceA2_pc0 hE]

theorem r286raceA4_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA4 (M := M)).ctl 0).pc = 5 := by
  simp only [r286raceA4, r286raceSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r286raceA3_pc0 hE]

theorem r286raceA4_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA4 (M := M)).ctl 1).pc = 1 := by
  simp only [r286raceA4, r286raceA3, r286raceA2, r286raceA1, r286raceA0, r286raceSucc, upd,
    ↓reduceIte, r286raceConstCtl, r286raceLoadCtl, Ctl.next, Ctl.set, Ctl.atJoin,
    Ctl.branched, r286race_init_pc hE, show ¬ ((1 : Nat) = 0) by omega]

theorem r286raceA5_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA5 (M := M)).ctl 1).pc = 2 := by
  simp only [r286raceA5, r286raceSucc, upd, ↓reduceIte, r286raceConstCtl, Ctl.next, Ctl.set,
    Ctl.atJoin, r286raceA4_pc1 hE]

theorem r286raceA6_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA6 (M := M)).ctl 1).pc = 3 := by
  simp only [r286raceA6, r286raceSucc, upd, ↓reduceIte, r286raceLoadCtl, Ctl.next, Ctl.set,
    Ctl.atJoin, r286raceA5_pc1 hE]

theorem r286raceA7_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA7 (M := M)).ctl 1).pc = 4 := by
  simp only [r286raceA7, r286raceSucc, upd, ↓reduceIte, Ctl.branched, Ctl.atJoin,
    r286raceA6_pc1 hE]

theorem r286raceA8_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA8 (M := M)).ctl 1).pc = 5 := by
  simp only [r286raceA8, r286raceSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r286raceA7_pc1 hE]

theorem r286raceA9_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA9 (M := M)).ctl 1).pc = 6 := by
  simp only [r286raceA9, r286raceSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r286raceA8_pc1 hE]

theorem r286raceA10_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA10 (M := M)).ctl 1).pc = 7 := by
  simp only [r286raceA10, r286raceSucc, upd, ↓reduceIte, r286raceLoadCtl, Ctl.next, Ctl.set,
    Ctl.atJoin, r286raceA9_pc1 hE]

theorem r286raceA11_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA11 (M := M)).ctl 1).pc = 8 := by
  simp only [r286raceA11, r286raceSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r286raceA10_pc1 hE]

theorem r286raceA12_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA12 (M := M)).ctl 0).pc = 5 := by
  simp only [r286raceA12, r286raceA11, r286raceA10, r286raceA9, r286raceA8, r286raceA7,
    r286raceA6, r286raceA5, r286raceSucc, upd, ↓reduceIte, r286raceA4_pc0 hE,
    show ¬ ((0 : Nat) = 1) by omega]

theorem r286raceA13_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA13 (M := M)).ctl 0).pc = 6 := by
  simp only [r286raceA13, r286raceSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r286raceA12_pc0 hE]

theorem r286raceA14_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA14 (M := M)).ctl 0).pc = 7 := by
  simp only [r286raceA14, r286raceSucc, upd, ↓reduceIte, r286raceLoadCtl, Ctl.next, Ctl.set,
    Ctl.atJoin, r286raceA13_pc0 hE]

theorem r286raceA15_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceA15 (M := M)).ctl 0).pc = 8 := by
  simp only [r286raceA15, r286raceSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r286raceA14_pc0 hE]

/-- Trace B, program counters. -/
theorem r286raceB0_pc {M : CodeModel} (hE : M.elaborate = elaborateText) (c : Ctx) :
    ((r286raceB0 (M := M)).ctl c).pc = 1 :=
  r286race_init_pc hE c

theorem r286raceB1_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB1 (M := M)).ctl 0).pc = 2 := by
  simp only [r286raceB1, r286raceB0, r286raceSucc, upd, ↓reduceIte, r286raceConstCtl,
    Ctl.next, Ctl.set, Ctl.atJoin, r286race_init_pc hE]

theorem r286raceB2_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB2 (M := M)).ctl 0).pc = 3 := by
  simp only [r286raceB2, r286raceSucc, upd, ↓reduceIte, r286raceLoadCtl, Ctl.next, Ctl.set,
    Ctl.atJoin, r286raceB1_pc0 hE]

theorem r286raceB3_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB3 (M := M)).ctl 0).pc = 4 := by
  simp only [r286raceB3, r286raceSucc, upd, ↓reduceIte, Ctl.branched, Ctl.atJoin,
    r286raceB2_pc0 hE]

theorem r286raceB4_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB4 (M := M)).ctl 0).pc = 5 := by
  simp only [r286raceB4, r286raceSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r286raceB3_pc0 hE]

theorem r286raceB5_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB5 (M := M)).ctl 0).pc = 6 := by
  simp only [r286raceB5, r286raceSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r286raceB4_pc0 hE]

theorem r286raceB6_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB6 (M := M)).ctl 0).pc = 7 := by
  simp only [r286raceB6, r286raceSucc, upd, ↓reduceIte, r286raceLoadCtl, Ctl.next, Ctl.set,
    Ctl.atJoin, r286raceB5_pc0 hE]

theorem r286raceB7_pc0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB7 (M := M)).ctl 0).pc = 8 := by
  simp only [r286raceB7, r286raceSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r286raceB6_pc0 hE]

theorem r286raceB8_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB8 (M := M)).ctl 1).pc = 1 := by
  simp only [r286raceB8, r286raceB7, r286raceB6, r286raceB5, r286raceB4, r286raceB3,
    r286raceB2, r286raceB1, r286raceB0, r286raceSucc, upd, ↓reduceIte, r286raceConstCtl,
    r286raceLoadCtl, Ctl.next, Ctl.set, Ctl.atJoin, Ctl.branched, r286race_init_pc hE,
    show ¬ ((1 : Nat) = 0) by omega]

theorem r286raceB9_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB9 (M := M)).ctl 1).pc = 2 := by
  simp only [r286raceB9, r286raceSucc, upd, ↓reduceIte, r286raceConstCtl, Ctl.next, Ctl.set,
    Ctl.atJoin, r286raceB8_pc1 hE]

theorem r286raceB10_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB10 (M := M)).ctl 1).pc = 3 := by
  simp only [r286raceB10, r286raceSucc, upd, ↓reduceIte, r286raceLoadCtl, Ctl.next, Ctl.set,
    Ctl.atJoin, r286raceB9_pc1 hE]

theorem r286raceB11_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB11 (M := M)).ctl 1).pc = 9 := by
  simp only [r286raceB11, r286raceSucc, upd, ↓reduceIte, Ctl.branched, Ctl.atJoin]

theorem r286raceB12_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB12 (M := M)).ctl 1).pc = 10 := by
  simp only [r286raceB12, r286raceSucc, upd, ↓reduceIte, r286raceLoadCtl, Ctl.next, Ctl.set,
    Ctl.atJoin, r286raceB11_pc1 hE]

theorem r286raceB13_pc1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286raceB13 (M := M)).ctl 1).pc = 11 := by
  simp only [r286raceB13, r286raceSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r286raceB12_pc1 hE]

/-- Register `1` at the branches of traces A and B that fall through is `0`. -/
theorem r286raceA6_reg1 {M : CodeModel} :
    (((r286raceA6 (M := M)).ctl 1).atJoin (M.code r286race)).reg 1 = 0 := by rfl

theorem r286raceB2_reg1 {M : CodeModel} :
    (((r286raceB2 (M := M)).ctl 0).atJoin (M.code r286race)).reg 1 = 0 := by rfl

/-- Probe: context `0` is started and not ended late in trace A. -/
theorem r286raceA12_started0 {M : CodeModel} :
    (r286raceA12 (M := M)).ref.started 0 = true := by rfl

/-- Probe: context `0` is not ended late in trace A. -/
theorem r286raceA12_ended0 {M : CodeModel} :
    (r286raceA12 (M := M)).ref.ended 0 = false := by rfl

/-- Probe: context `1` is started at its store in trace A. -/
theorem r286raceA7_started1 {M : CodeModel} :
    (r286raceA7 (M := M)).ref.started 1 = true := by rfl


end Gabbro.Core.Goal.M1.RefNamed
