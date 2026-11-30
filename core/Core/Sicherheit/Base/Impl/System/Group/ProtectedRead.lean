module

public import Core.Sicherheit.Base.Impl.System.Group.ClockRead
public import Core.Sicherheit.Base.Impl.System.Group.CommonRef

/-
  `protected … else fault` (Inventory.Further.fault.block) is modelled as a `Ref.Step.access` read
  through a live handle. Its success side must satisfy `memorySafeAt`, `toctouFreeAt` and
  `cryptoHygienicAt`; its fault (else) side is the `accessWithoutHandle` error, an event `Ref` has no
  step for. The answer authorising the read, when present, must be the newest answer.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

/-- The read event recorded by a protected access. -/
def protectedReadEv (c : Ref.Ctx) (loc : Ref.Loc) (value : Nat) : Ref.Event :=
  { ctx := c, kind := .read, loc := loc, order := .acq, value := value, rf := none }

/-- The `Ref` step emitted by a successful protected read; no duration is charged. -/
def protectedReadStep (s : BaseSystem) (c : Ref.Ctx) (via : Ref.Cap)
    (loc : Ref.Loc) (authBy : Option Ref.Msg) : Ref.Step :=
  .access c via (protectedReadEv c loc (s.shared.word loc)) authBy 0

/-- Precondition of a protected read: a usable handle, an in-extent non-key cell, a newest answer and
    no access to a key cell as data. -/
def protectedReadOk (s : BaseSystem) (c : Ref.Ctx) (via : Ref.Cap)
    (loc : Ref.Loc) (authBy : Option Ref.Msg) : Prop :=
  Ref.Usable s.toRef c via ∧
  (∃ cell, s.shared.cells via.loc = some cell ∧ via.loc ≤ loc ∧ loc < via.loc + cell.size) ∧
  (∀ m, authBy = some m → Ref.NewestAnswer s.toRef m) ∧
  (∀ cell, s.toRef.cells via.loc = some cell → cell.kind ≠ .key)

/-- The `protectedRead` rule: a `Ref.access` read or the fault error. -/
def protectedReadRule : GroupRule := fun s e t =>
  (∃ c via loc authBy, protectedReadOk s c via loc authBy ∧
      e = some (.ref (protectedReadStep s c via loc authBy)) ∧
      t = applyStep s (protectedReadStep s c via loc authBy)) ∨
  (∃ c via loc authBy, ¬ protectedReadOk s c via loc authBy ∧
      e = some (.error .accessWithoutHandle) ∧ t = s)

/-- Set only the `protectedRead` field. -/
def protectedReadRules (r : GroupRules) : GroupRules :=
  { r with protectedRead := protectedReadRule }

/-- Obligations for `protectedRead`: case split, exact fault condition, `toRef` compatibility and the
    four `Ref` guarantees the success step must meet. -/
def ProtectedReadAussage : Prop :=
  (∀ s e t, protectedReadRule s e t →
      (∃ c via loc authBy, protectedReadOk s c via loc authBy ∧
          e = some (.ref (protectedReadStep s c via loc authBy)) ∧
          t = applyStep s (protectedReadStep s c via loc authBy)) ∨
      (∃ c via loc authBy, ¬ protectedReadOk s c via loc authBy ∧
          e = some (.error .accessWithoutHandle) ∧ t = s)) ∧
  (∀ s t, protectedReadRule s (some (.error .accessWithoutHandle)) t ↔
      t = s ∧ ∃ c via loc authBy, ¬ protectedReadOk s c via loc authBy) ∧
  (∀ s e t, protectedReadRule s e t →
      (∃ step, BaseEvent.toRefOpt e = some step ∧ t.toRef = Ref.Step.apply s.toRef step ∧
        Ref.memorySafeAt s.toRef step ∧ Ref.toctouFreeAt s.toRef step ∧
        Ref.leakFreeAt s.toRef step ∧ Ref.confinementAt s.toRef step ∧
        Ref.cryptoHygienicAt s.toRef step) ∨
      (BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef))

theorem protectedRead : ProtectedReadAussage := by
  refine ⟨?_, ?_, ?_⟩
  · intro s e t h
    exact h
  · intro s t
    constructor
    · intro h
      rcases h with h | h
      · rcases h with ⟨c, via, loc, authBy, hok, he, ht⟩
        cases he
      · rcases h with ⟨c, via, loc, authBy, hnot, he, ht⟩
        exact ⟨ht, ⟨c, via, loc, authBy, hnot⟩⟩
    · intro h
      rcases h.2 with ⟨c, via, loc, authBy, hnot⟩
      exact Or.inr ⟨c, via, loc, authBy, hnot, rfl, h.1⟩
  · intro s e t h
    rcases h with h | h
    · rcases h with ⟨c, via, loc, authBy, hok, he, ht⟩
      rcases hok with ⟨husable, hcell, hnewest, hkey⟩
      left
      refine ⟨protectedReadStep s c via loc authBy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [he]
        rfl
      · rw [ht]
        exact applyStep_toRef s (protectedReadStep s c via loc authBy)
      · unfold protectedReadStep protectedReadEv Ref.memorySafeAt
        constructor
        · exact husable
        · rcases hcell with ⟨cell, hcells, hlo, hhi⟩
          refine ⟨cell, ?_, hlo, hhi, ?_⟩
          · unfold BaseSystem.toRef
            exact hcells
          · simp only [Ref.AccessKind.writes, Bool.false_eq_true, false_implies]
      · unfold protectedReadStep Ref.toctouFreeAt
        cases hauth : authBy with
        | none => exact True.intro
        | some m => exact hnewest m hauth
      · unfold protectedReadStep
        simp only [Ref.leakFreeAt]
      · unfold protectedReadStep
        simp only [Ref.confinementAt]
      · unfold protectedReadStep
        simp only [Ref.cryptoHygienicAt]
        intro cell hcell'
        exact hkey cell hcell'
    · rcases h with ⟨c, via, loc, authBy, hnot, he, ht⟩
      right
      refine ⟨?_, ?_⟩
      · rw [he]
        rfl
      · rw [ht]

end Gabbro.Core.Base.Impl.Group
