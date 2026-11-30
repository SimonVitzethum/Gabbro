module

public import Core.Sicherheit.Base.Impl.System.Group.Common
public import Core.Sicherheit.Base.Impl.System.Group.CommonRef
public import Core.Sicherheit.Base.External
public import Core.Sicherheit.Ref.Properties2
public import Core.Sicherheit.Base.Impl.Satisfiable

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

/-- A barrier is passed only by the last member of its group: the acting context is a member and every
    other member has already arrived. -/
def barrierOk (c : Ref.Ctx) (group : Nat) (s : BaseSystem) : Prop :=
  s.contexts c ≠ none ∧ c ∈ s.shared.groupMembers group ∧
    ∀ c' ∈ s.shared.groupMembers group, c' ≠ c → c' ∈ s.shared.barriersReached group

/-- The reference step of a barrier. -/
def barrierStep (c : Ref.Ctx) (group : Nat) : Ref.Step := Ref.Step.barrier c group

/-- The barrier rule: a real `Ref.Step.barrier` or the no-live-context error. -/
def barrierRule : GroupRule := fun s e t =>
  ∃ c group, ruleFrom (fun u => barrierOk c group u) (some (barrierStep c group))
    (fun u => applyStep u (barrierStep c group)) ErrorKind.accessWithoutHandle s e t

/-- Set only the `barrier` field. -/
def barrierRules (r : GroupRules) : GroupRules := { r with barrier := barrierRule }

/-- The barrier premise is exactly the reference barrier-completion guarantee. -/
theorem barrier_complete (s : BaseSystem) (c group : Nat) (h : barrierOk c group s) :
    Ref.barrierCompleteAt s.toRef (barrierStep c group) := by
  rcases h with ⟨_, hmem, hrest⟩
  simp only [barrierStep, Ref.barrierCompleteAt, BaseSystem.toRef]
  exact ⟨hmem, hrest⟩

/-- A successful barrier projects onto its `Ref` application, satisfies `Ref.barrierCompleteAt` and
    the common trace guarantees; an error changes nothing. -/
def BarrierAussage : Prop :=
  ∀ s e t, barrierRule s e t →
    (∃ c group, barrierOk c group s ∧
      e = some (.ref (barrierStep c group)) ∧
      t.toRef = Ref.Step.apply s.toRef (barrierStep c group) ∧
      Ref.barrierCompleteAt s.toRef (barrierStep c group) ∧
      RefGuarantees s.toRef (barrierStep c group)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem barrier : BarrierAussage := by
  intro s e t hr
  rcases hr with ⟨c, group, hs | hs⟩
  · rcases hs with ⟨hok, he, ht⟩
    left
    refine ⟨c, group, hok, ?_, ?_, barrier_complete s c group hok, ?_⟩
    · simpa only [Option.map_some] using he
    · rw [ht]
      exact applyStep_toRef s (barrierStep c group)
    · simp only [barrierStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
        Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt, and_self]
  · exact Or.inr ⟨ErrorKind.accessWithoutHandle, hs.2.1, hs.2.2⟩

/-- The barrier premise is jointly satisfiable: a live lone member of its group has arrived. -/
theorem barrier_erfuellbar : ∃ (s : BaseSystem) (c group : Nat), barrierOk c group s := by
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := { (Shared.empty (fun c => c)) with groupMembers := fun _ => [0] } }
  refine ⟨s, 0, 3, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change (if (0 : Nat) = 0 then some c0 else none) ≠ none
    rw [if_pos rfl]
    exact Option.some_ne_none c0
  · simp only [s, BaseSystem.toRef, List.mem_singleton]
  · intro c' hc' hne
    simp only [s, List.mem_singleton] at hc'
    subst c'
    exact (hne rfl).elim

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
