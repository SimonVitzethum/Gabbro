module

public import Core.Sicherheit.Base.Impl.System.Group.Common
public import Core.Sicherheit.Base.External

/-
  Lanes, group barriers and special cells (matrix, ray tracing, grid, group, lane) are accelerator
  constructs (Inventory.LowLevel.L19, mma/ray/texture cells). `Ref` has no accelerator step: the
  report to the lead names the missing `Ref` extension (a lane/barrier/special-cell step). The model
  records their effects in `Shared.devices`, a field outside the `Ref` projection, so a success step
  stutters in `Ref`. The error side is the no-live-context error, also without a `Ref` step.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

/-- The inventory index of a special cell. -/
def specialCellIndex : BSpecialCell → Nat
  | .matrix => 0
  | .rayTracing => 1
  | .grid => 2
  | .group => 3
  | .lane => 4

/-- Success changes only `Shared.devices`, at one index. -/
def devicesFrameP (idx : Nat) (s t : BaseSystem) : Prop :=
  t.contexts = s.contexts ∧ t.domain = s.domain ∧ t.status = s.status ∧
  ({ t.shared with devices := s.shared.devices } = s.shared) ∧
  ∀ d, d ≠ idx → t.shared.devices d = s.shared.devices d

theorem devicesFrameP_after (idx value : Nat) (s : BaseSystem) :
    devicesFrameP idx s ({ s with shared := { s.shared with
      devices := Ref.upd s.shared.devices idx value } }) := by
  unfold devicesFrameP
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · cases s with
    | mk contexts domain status shared =>
      cases shared
      rfl
  · intro d hd
    simp only [Ref.upd, if_neg hd]

theorem devicesFrameP_toRef (idx value : Nat) (s : BaseSystem) :
    ({ s with shared := { s.shared with
      devices := Ref.upd s.shared.devices idx value } } : BaseSystem).toRef = s.toRef := by
  unfold BaseSystem.toRef
  rfl

/- A lane operation. -/

/-- A lane is entered only by a live context. -/
def laneOk (c : Ref.Ctx) (_lane : Nat) (s : BaseSystem) : Prop := s.contexts c ≠ none

/-- Entering a lane increments its device counter. -/
def laneAfter (lane : Nat) (s : BaseSystem) : BaseSystem :=
  { s with shared := { s.shared with
      devices := Ref.upd s.shared.devices lane (s.shared.devices lane + 1) } }

/-- The `lane` rule. -/
def laneRule : GroupRule := fun s e t =>
  ∃ c lane, invisibleRule (laneOk c lane) (laneAfter lane) .accessWithoutHandle s e t

/-- Set only the `lane` field. -/
def laneRules (r : GroupRules) : GroupRules := { r with lane := laneRule }

/-- Obligations for `lane`. -/
def LaneAussage : Prop :=
  (∀ s e t, laneRule s e t →
      ∃ c lane, (laneOk c lane s ∧ e = none ∧ t = laneAfter lane s) ∨
                (¬ laneOk c lane s ∧ e = some (.error .accessWithoutHandle) ∧ t = s)) ∧
  (∀ s t, laneRule s (some (.error .accessWithoutHandle)) t ↔
      t = s ∧ ∃ c lane, ¬ laneOk c lane s) ∧
  (∀ s e t, laneRule s e t → BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) ∧
  (∀ s t, laneRule s none t → ∃ lane, devicesFrameP lane s t)

theorem lane : LaneAussage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s e t h
    rcases h with ⟨c, lane, h⟩
    exact ⟨c, lane, h⟩
  · intro s t
    constructor
    · intro h
      rcases h with ⟨c, lane, h⟩
      have h' := (invisibleRule_error_iff (laneOk c lane) (laneAfter lane)
        .accessWithoutHandle s t).1 h
      exact ⟨h'.1, ⟨c, lane, h'.2⟩⟩
    · intro h
      rcases h.2 with ⟨c, lane, hnot⟩
      exact ⟨c, lane, (invisibleRule_error_iff (laneOk c lane) (laneAfter lane)
        .accessWithoutHandle s t).2 ⟨h.1, hnot⟩⟩
  · intro s e t h
    rcases h with ⟨c, lane, h⟩
    exact invisibleRule_toRef (laneOk c lane) (laneAfter lane) .accessWithoutHandle
      (fun s => devicesFrameP_toRef lane (s.shared.devices lane + 1) s) s t e h
  · intro s t h
    rcases h with ⟨c, lane, h⟩
    rcases h with h | h
    · rw [h.2.2]
      exact ⟨lane, devicesFrameP_after lane (s.shared.devices lane + 1) s⟩
    · cases h.2.1

/- A group barrier. -/

/-- A barrier is entered only by a live context. -/
def barrierOk (c : Ref.Ctx) (_group : Nat) (s : BaseSystem) : Prop := s.contexts c ≠ none

/-- A barrier resets the group's device counter. -/
def barrierAfter (group : Nat) (s : BaseSystem) : BaseSystem :=
  { s with shared := { s.shared with devices := Ref.upd s.shared.devices group 0 } }

/-- The `barrier` rule. -/
def barrierRule : GroupRule := fun s e t =>
  ∃ c group, invisibleRule (barrierOk c group) (barrierAfter group) .accessWithoutHandle s e t

/-- Set only the `barrier` field. -/
def barrierRules (r : GroupRules) : GroupRules := { r with barrier := barrierRule }

/-- Obligations for `barrier`. -/
def BarrierAussage : Prop :=
  (∀ s e t, barrierRule s e t →
      ∃ c group, (barrierOk c group s ∧ e = none ∧ t = barrierAfter group s) ∨
                 (¬ barrierOk c group s ∧ e = some (.error .accessWithoutHandle) ∧ t = s)) ∧
  (∀ s t, barrierRule s (some (.error .accessWithoutHandle)) t ↔
      t = s ∧ ∃ c group, ¬ barrierOk c group s) ∧
  (∀ s e t, barrierRule s e t → BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) ∧
  (∀ s t, barrierRule s none t → ∃ group, devicesFrameP group s t)

theorem barrier : BarrierAussage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s e t h
    rcases h with ⟨c, group, h⟩
    exact ⟨c, group, h⟩
  · intro s t
    constructor
    · intro h
      rcases h with ⟨c, group, h⟩
      have h' := (invisibleRule_error_iff (barrierOk c group) (barrierAfter group)
        .accessWithoutHandle s t).1 h
      exact ⟨h'.1, ⟨c, group, h'.2⟩⟩
    · intro h
      rcases h.2 with ⟨c, group, hnot⟩
      exact ⟨c, group, (invisibleRule_error_iff (barrierOk c group) (barrierAfter group)
        .accessWithoutHandle s t).2 ⟨h.1, hnot⟩⟩
  · intro s e t h
    rcases h with ⟨c, group, h⟩
    exact invisibleRule_toRef (barrierOk c group) (barrierAfter group) .accessWithoutHandle
      (fun s => devicesFrameP_toRef group 0 s) s t e h
  · intro s t h
    rcases h with ⟨c, group, h⟩
    rcases h with h | h
    · rw [h.2.2]
      exact ⟨group, devicesFrameP_after group 0 s⟩
    · cases h.2.1

/- A special cell. -/

/-- A special cell is used only by a live context. -/
def specialCellOk (c : Ref.Ctx) (_cell : BSpecialCell) (s : BaseSystem) : Prop :=
  s.contexts c ≠ none

/-- Using a special cell increments its device counter. -/
def specialCellAfter (cell : BSpecialCell) (s : BaseSystem) : BaseSystem :=
  { s with shared := { s.shared with
      devices := Ref.upd s.shared.devices (specialCellIndex cell)
        (s.shared.devices (specialCellIndex cell) + 1) } }

/-- The `specialCell` rule. -/
def specialCellRule : GroupRule := fun s e t =>
  ∃ c cell, invisibleRule (specialCellOk c cell) (specialCellAfter cell)
    .accessWithoutHandle s e t

/-- Set only the `specialCell` field. -/
def specialCellRules (r : GroupRules) : GroupRules :=
  { r with specialCell := specialCellRule }

/-- Obligations for `specialCell`. -/
def SpecialCellAussage : Prop :=
  (∀ s e t, specialCellRule s e t →
      ∃ c cell, (specialCellOk c cell s ∧ e = none ∧ t = specialCellAfter cell s) ∨
                (¬ specialCellOk c cell s ∧ e = some (.error .accessWithoutHandle) ∧ t = s)) ∧
  (∀ s t, specialCellRule s (some (.error .accessWithoutHandle)) t ↔
      t = s ∧ ∃ c cell, ¬ specialCellOk c cell s) ∧
  (∀ s e t, specialCellRule s e t → BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) ∧
  (∀ s t, specialCellRule s none t → ∃ cell, devicesFrameP (specialCellIndex cell) s t)

theorem specialCell : SpecialCellAussage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s e t h
    rcases h with ⟨c, cell, h⟩
    exact ⟨c, cell, h⟩
  · intro s t
    constructor
    · intro h
      rcases h with ⟨c, cell, h⟩
      have h' := (invisibleRule_error_iff (specialCellOk c cell) (specialCellAfter cell)
        .accessWithoutHandle s t).1 h
      exact ⟨h'.1, ⟨c, cell, h'.2⟩⟩
    · intro h
      rcases h.2 with ⟨c, cell, hnot⟩
      exact ⟨c, cell, (invisibleRule_error_iff (specialCellOk c cell) (specialCellAfter cell)
        .accessWithoutHandle s t).2 ⟨h.1, hnot⟩⟩
  · intro s e t h
    rcases h with ⟨c, cell, h⟩
    exact invisibleRule_toRef (specialCellOk c cell) (specialCellAfter cell) .accessWithoutHandle
      (fun s => devicesFrameP_toRef (specialCellIndex cell)
        (s.shared.devices (specialCellIndex cell) + 1) s) s t e h
  · intro s t h
    rcases h with ⟨c, cell, h⟩
    rcases h with h | h
    · rw [h.2.2]
      exact ⟨cell, devicesFrameP_after (specialCellIndex cell)
        (s.shared.devices (specialCellIndex cell) + 1) s⟩
    · cases h.2.1

end Gabbro.Core.Base.Impl.Group
