module

public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.LocksProofs

/-
  The spawn/join part of group BConcurrency. Both map to existing `Ref` steps (`Ref.Step.spawn`
  and `Ref.Step.join`), so their success steps are visible to `Ref` and are checked against every
  `Ref` property. A child receives its own domain; the error steps use `accessWithoutHandle`
  because PERFECT-MODEL §3.5 has no spawn/join-specific error kind.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- All `Ref` properties that a visible `Ref` step must satisfy. -/
def refStepGood (st : Ref.State) (step : Ref.Step) : Prop :=
  Ref.memorySafeAt st step ∧ Ref.toctouFreeAt st step ∧ Ref.leakFreeAt st step ∧
  Ref.noDownFlowAt st step ∧ Ref.cryptoHygienicAt st step ∧ Ref.confinementAt st step ∧
  Ref.erasureAt st step

/-- A parent context and a fresh child context are required to spawn. -/
def spawnPre (s : BaseSystem) (c c' : Ref.Ctx) : Prop :=
  s.contexts c ≠ none ∧ s.contexts c' = none

/-- The system after spawning: the child gets a configuration and its own domain. -/
def spawnSucc (s : BaseSystem) (c c' : Ref.Ctx) (cfg' : BaseConfig) : BaseSystem :=
  { s with contexts := Ref.upd s.contexts c' (some cfg'), domain := Ref.upd s.domain c' c' }

/-- Successful spawn with the visible `Ref.Step.spawn`. -/
def spawnSuccess (c c' : Ref.Ctx) (cfg' : BaseConfig) : GroupRule := fun s e t =>
  spawnPre s c c' ∧ e = some (.ref (.spawn c c' c')) ∧ t = spawnSucc s c c' cfg'

/-- Spawn error: the parent is absent or the child id is already occupied. No halt. -/
def spawnError (c c' : Ref.Ctx) : GroupRule := fun s e t =>
  ¬ spawnPre s c c' ∧ e = some (.error .accessWithoutHandle) ∧ t = s

/-- The spawn rule. -/
def spawnRule : GroupRule := fun s e t =>
  ∃ c c' cfg', spawnSuccess c c' cfg' s e t ∨ spawnError c c' s e t

/-- A live parent and a live child, with the child distinct from the parent, are required to join. -/
def joinPre (s : BaseSystem) (c c' : Ref.Ctx) : Prop :=
  s.contexts c ≠ none ∧ s.contexts c' ≠ none ∧ c' ≠ c

/-- The system after joining: the child context is reclaimed. -/
def joinSucc (s : BaseSystem) (c' : Ref.Ctx) : BaseSystem :=
  { s with contexts := Ref.upd s.contexts c' none }

/-- Successful join with the visible `Ref.Step.join`. -/
def joinSuccess (c c' : Ref.Ctx) : GroupRule := fun s e t =>
  joinPre s c c' ∧ e = some (.ref (.join c c')) ∧ t = joinSucc s c'

/-- Join error: the child is absent or is the joining context itself. No halt. -/
def joinError (c c' : Ref.Ctx) : GroupRule := fun s e t =>
  ¬ joinPre s c c' ∧ e = some (.error .accessWithoutHandle) ∧ t = s

/-- The join rule. -/
def joinRule : GroupRule := fun s e t =>
  ∃ c c', joinSuccess c c' s e t ∨ joinError c c' s e t

/-- `spawnSucc` commutes with `toRef`: the `Ref` step sets exactly the child's domain. -/
theorem spawnToRefLemma (s : BaseSystem) (c c' : Ref.Ctx) (cfg' : BaseConfig) :
    (spawnSucc s c c' cfg').toRef = Ref.Step.apply s.toRef (.spawn c c' c') := by
  ext <;> simp only [BaseSystem.toRef, spawnSucc, Ref.Step.apply, Ref.upd]

/-- `joinSucc` commutes with `toRef`: the `Ref` join step leaves the state unchanged. -/
theorem joinToRefLemma (s : BaseSystem) (c' : Ref.Ctx) :
    (joinSucc s c').toRef = Ref.Step.apply s.toRef (.join 0 c') := by
  rfl

/-- A `Ref` spawn step satisfies every `Ref` property: each property is `True` on `spawn`. -/
theorem spawnRefGood (st : Ref.State) (c c' d : Nat) : refStepGood st (.spawn c c' d) := by
  unfold refStepGood
  simp only [Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt,
    Ref.cryptoHygienicAt, Ref.confinementAt, Ref.erasureAt, true_and, and_true]

/-- A `Ref` join step satisfies every `Ref` property: each property is `True` on `join`. -/
theorem joinRefGood (st : Ref.State) (c c' : Nat) : refStepGood st (.join c c') := by
  unfold refStepGood
  simp only [Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt,
    Ref.cryptoHygienicAt, Ref.confinementAt, Ref.erasureAt, true_and, and_true]

/-- A successful spawn emits a good `Ref` spawn step and commutes with `toRef`. -/
def SpawnToRefAussage : Prop :=
  ∀ (s : BaseSystem) (c c' : Ref.Ctx) (cfg' : BaseConfig) (e : Option BaseEvent) (t : BaseSystem),
    spawnSuccess c c' cfg' s e t →
      t.toRef = Ref.Step.apply s.toRef (.spawn c c' c') ∧
      e = some (.ref (.spawn c c' c')) ∧ refStepGood s.toRef (.spawn c c' c')

/-- The spawn error occurs exactly when the success precondition fails. -/
def SpawnErrorIffAussage : Prop :=
  ∀ (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem),
    spawnRule s e t →
      ((∃ c c', spawnError c c' s e t) ↔ ¬ (∃ c c' cfg', spawnSuccess c c' cfg' s e t))

/-- A spawn changes only the child's context and domain; `Shared` is untouched. -/
def SpawnFrameAussage : Prop :=
  ∀ (s : BaseSystem) (c c' : Ref.Ctx) (cfg' : BaseConfig) (e : Option BaseEvent) (t : BaseSystem),
    (spawnSuccess c c' cfg' s e t →
      t.shared = s.shared ∧ t.domain = Ref.upd s.domain c' c' ∧
        (∀ x, x ≠ c' → t.contexts x = s.contexts x)) ∧
    (spawnError c c' s e t → t = s)

/-- The spawn bundle. -/
def SpawnAussage : Prop :=
  SpawnToRefAussage ∧ SpawnErrorIffAussage ∧ SpawnFrameAussage

theorem spawn_toRef : SpawnToRefAussage := by
  intro s c c' cfg' e t h
  unfold spawnSuccess at h
  rcases h with ⟨_, rfl, rfl⟩
  exact ⟨spawnToRefLemma s c c' cfg', rfl, spawnRefGood s.toRef c c' c'⟩

theorem spawn_error_iff : SpawnErrorIffAussage := by
  intro s e t h
  constructor
  · rintro ⟨c, c', herr⟩
    unfold spawnError at herr
    rcases herr with ⟨_, heq, _⟩
    intro hsucc
    rcases hsucc with ⟨c₁, c₁', cfg, hs⟩
    unfold spawnSuccess at hs
    rcases hs with ⟨_, heq', _⟩
    rw [heq] at heq'
    cases heq'
  · intro hno
    rcases h with ⟨c, c', cfg, hs | he⟩
    · exfalso
      exact hno ⟨c, c', cfg, hs⟩
    · exact ⟨c, c', he⟩

theorem spawn_frame : SpawnFrameAussage := by
  intro s c c' cfg' e t
  constructor
  · intro hs
    unfold spawnSuccess at hs
    rcases hs with ⟨_, _, rfl⟩
    constructor
    · rfl
    · constructor
      · rfl
      · intro x hx
        simp only [spawnSucc, Ref.upd, if_neg hx]
  · intro he
    unfold spawnError at he
    rcases he with ⟨_, _, rfl⟩
    rfl

theorem spawn_aussage : SpawnAussage := by
  exact ⟨spawn_toRef, spawn_error_iff, spawn_frame⟩

/-- A successful join emits a good `Ref` join step and commutes with `toRef`. -/
def JoinToRefAussage : Prop :=
  ∀ (s : BaseSystem) (c c' : Ref.Ctx) (e : Option BaseEvent) (t : BaseSystem),
    joinSuccess c c' s e t →
      t.toRef = Ref.Step.apply s.toRef (.join c c') ∧
      e = some (.ref (.join c c')) ∧ refStepGood s.toRef (.join c c')

/-- The join error occurs exactly when the success precondition fails. -/
def JoinErrorIffAussage : Prop :=
  ∀ (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem),
    joinRule s e t →
      ((∃ c c', joinError c c' s e t) ↔ ¬ (∃ c c', joinSuccess c c' s e t))

/-- A join changes only the child's context; `Shared` and domains are untouched. -/
def JoinFrameAussage : Prop :=
  ∀ (s : BaseSystem) (c c' : Ref.Ctx) (e : Option BaseEvent) (t : BaseSystem),
    (joinSuccess c c' s e t →
      t.shared = s.shared ∧ t.domain = s.domain ∧
        (∀ x, x ≠ c' → t.contexts x = s.contexts x)) ∧
    (joinError c c' s e t → t = s)

/-- The join bundle. -/
def JoinAussage : Prop :=
  JoinToRefAussage ∧ JoinErrorIffAussage ∧ JoinFrameAussage

theorem join_toRef : JoinToRefAussage := by
  intro s c c' e t h
  unfold joinSuccess at h
  rcases h with ⟨_, rfl, rfl⟩
  constructor
  · rw [joinToRefLemma s c']
    rfl
  · exact ⟨rfl, joinRefGood s.toRef c c'⟩

theorem join_error_iff : JoinErrorIffAussage := by
  intro s e t h
  constructor
  · rintro ⟨c, c', herr⟩
    unfold joinError at herr
    rcases herr with ⟨_, heq, _⟩
    intro hsucc
    rcases hsucc with ⟨c₁, c₁', hs⟩
    unfold joinSuccess at hs
    rcases hs with ⟨_, heq', _⟩
    rw [heq] at heq'
    cases heq'
  · intro hno
    rcases h with ⟨c, c', hs | he⟩
    · exfalso
      exact hno ⟨c, c', hs⟩
    · exact ⟨c, c', he⟩

theorem join_frame : JoinFrameAussage := by
  intro s c c' e t
  constructor
  · intro hs
    unfold joinSuccess at hs
    rcases hs with ⟨_, _, rfl⟩
    constructor
    · rfl
    · constructor
      · rfl
      · intro x hx
        simp only [joinSucc, Ref.upd, if_neg hx]
  · intro he
    unfold joinError at he
    rcases he with ⟨_, _, rfl⟩
    rfl

theorem join_aussage : JoinAussage := by
  exact ⟨join_toRef, join_error_iff, join_frame⟩

end Gabbro.Core.Base.Impl
