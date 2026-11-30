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

/-- A lane is entered only by an active context. -/
def laneOk (c : Ref.Ctx) (_lane : Nat) (s : BaseSystem) : Prop :=
  Active s c ∧ s.shared.status c = Ref.Status.running

/-- The location-free reference event used for a lane use. -/
def laneStep (c : Ref.Ctx) (lane : Nat) : Ref.Step := Ref.Step.fence c .sc

/-- The lane rule: a real reference accelerator step or the no-live-context error. -/
def laneRule : GroupRule := fun s e t =>
  ∃ c lane, ruleFrom (fun u => laneOk c lane u) (some (laneStep c lane))
    (fun u => applyStep u (laneStep c lane)) ErrorKind.accessWithoutHandle s e t

def laneRules (r : GroupRules) : GroupRules := { r with lane := laneRule }

/-- A successful lane step projects onto its reference application and satisfies `activeOnlyAt`;
    an error leaves the state unchanged. -/
def LaneAussage : Prop :=
  ∀ s e t, laneRule s e t →
    (∃ c lane, laneOk c lane s ∧ e = some (.ref (laneStep c lane)) ∧
      t.toRef = Ref.Step.apply s.toRef (laneStep c lane) ∧
      Ref.activeOnlyAt s.toRef (laneStep c lane) ∧
      RefGuarantees s.toRef (laneStep c lane)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem lane : LaneAussage := by
  intro s e t hr
  rcases hr with ⟨c, lane, hs | hs⟩
  · left
    refine ⟨c, lane, hs.1, ?_, ?_, ?_, ?_⟩
    · simpa only [Option.map_some] using hs.2.1
    · rw [hs.2.2]
      exact applyStep_toRef s (laneStep c lane)
    · rcases hs.1 with ⟨_, hstatus⟩
      simpa only [laneStep, Ref.activeOnlyAt, Ref.Step.ctx, BaseSystem.toRef] using hstatus
    · simp only [laneStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
        Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt, and_self]
  · exact Or.inr ⟨ErrorKind.accessWithoutHandle, hs.2.1, hs.2.2⟩

/-- The lane premise is satisfiable at a live running context. -/
theorem lane_erfuellbar : ∃ (s : BaseSystem) (c lane : Nat), laneOk c lane s := by
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := Shared.empty (fun c => c) }
  refine ⟨s, 0, 0, ?_⟩
  refine ⟨⟨?_, rfl⟩, ?_⟩
  · change (if (0 : Nat) = 0 then some c0 else none) ≠ none
    rw [if_pos rfl]
    exact Option.some_ne_none c0
  · simp only [s, Shared.empty]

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

/-- A special cell is used only by an active context. -/
def specialCellOk (c : Ref.Ctx) (_cell : BSpecialCell) (s : BaseSystem) : Prop :=
  Active s c ∧ s.shared.status c = Ref.Status.running

/-- The location-free reference event used for a special-cell use. -/
def specialCellStep (c : Ref.Ctx) (cell : BSpecialCell) : Ref.Step :=
  Ref.Step.fence c .sc

/-- The special-cell rule: a real reference accelerator step or the no-live-context error. -/
def specialCellRule : GroupRule := fun s e t =>
  ∃ c cell, ruleFrom (fun u => specialCellOk c cell u) (some (specialCellStep c cell))
    (fun u => applyStep u (specialCellStep c cell)) ErrorKind.accessWithoutHandle s e t

def specialCellRules (r : GroupRules) : GroupRules :=
  { r with specialCell := specialCellRule }

/-- A successful special-cell step projects onto its reference application and satisfies
    `activeOnlyAt`; an error leaves the state unchanged. -/
def SpecialCellAussage : Prop :=
  ∀ s e t, specialCellRule s e t →
    (∃ c cell, specialCellOk c cell s ∧ e = some (.ref (specialCellStep c cell)) ∧
      t.toRef = Ref.Step.apply s.toRef (specialCellStep c cell) ∧
      Ref.activeOnlyAt s.toRef (specialCellStep c cell) ∧
      RefGuarantees s.toRef (specialCellStep c cell)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem specialCell : SpecialCellAussage := by
  intro s e t hr
  rcases hr with ⟨c, cell, hs | hs⟩
  · left
    refine ⟨c, cell, hs.1, ?_, ?_, ?_, ?_⟩
    · simpa only [Option.map_some] using hs.2.1
    · rw [hs.2.2]
      exact applyStep_toRef s (specialCellStep c cell)
    · rcases hs.1 with ⟨_, hstatus⟩
      simpa only [specialCellStep, Ref.activeOnlyAt, Ref.Step.ctx, BaseSystem.toRef] using hstatus
    · simp only [specialCellStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
        and_self]
  · exact Or.inr ⟨ErrorKind.accessWithoutHandle, hs.2.1, hs.2.2⟩

/-- The special-cell premise is satisfiable at a live running context. -/
theorem specialCell_erfuellbar : ∃ (s : BaseSystem) (c : Ref.Ctx) (cell : BSpecialCell),
    specialCellOk c cell s := by
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := Shared.empty (fun c => c) }
  refine ⟨s, 0, .matrix, ?_⟩
  refine ⟨⟨?_, rfl⟩, ?_⟩
  · change (if (0 : Nat) = 0 then some c0 else none) ≠ none
    rw [if_pos rfl]
    exact Option.some_ne_none c0
  · simp only [s, Shared.empty]

end Gabbro.Core.Base.Impl.Group
