module

public import Core.Sicherheit.Base.Impl.System.Group.CommonRef
public import Core.Sicherheit.Base.Impl.Satisfiable
public import Core.Sicherheit.Ref.Properties2

/-
  `redundantCompare` (Inventory.Further.m6f) is the constant-time comparison of two cell values. It is
  a real `Ref.Step.ctEq` at a declared, value-independent duration. Its error side is the
  no-live-cell/no-live-context error, which `Ref` has no step for. The premises of the step imply the
  constant-time guarantee `Ref.ctEqDurAt` and the common trace guarantees.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

open Gabbro.Core.Ref

/-- The declared duration of a comparison; it does not depend on the compared values. -/
def ctEqFixedDur : Nat := 0

/-- A redundant comparison needs a live context and two live cells to compare. -/
def redundantCompareOk (c : Ref.Ctx) (a b : Ref.Loc) (s : BaseSystem) : Prop :=
  s.contexts c ≠ none ∧ (∃ cell, s.shared.cells a = some cell ∧ cell.state = .live) ∧
  (∃ cell, s.shared.cells b = some cell ∧ cell.state = .live)

/-- The reference step of a comparison. -/
def redundantCompareStep (c : Ref.Ctx) (a b : Ref.Loc) : Ref.Step :=
  Ref.Step.ctEq c a b ctEqFixedDur

/-- The `redundantCompare` rule: a real `ctEq` step or the no-live-context/cell error. -/
def redundantCompareRule : GroupRule := fun s e t =>
  ∃ c a b, ruleFrom (fun u => redundantCompareOk c a b u)
    (some (redundantCompareStep c a b))
    (fun u => applyStep u (redundantCompareStep c a b))
    ErrorKind.accessWithoutHandle s e t

/-- Set only the `redundantCompare` field. -/
def redundantCompareRules (r : GroupRules) : GroupRules :=
  { r with redundantCompare := redundantCompareRule }

/-- A successful comparison emits exactly the fixed-duration `ctEq` step, projects to its `Ref`
    application and satisfies the constant-time and common trace guarantees; an error changes
    nothing. -/
def RedundantCompareAussage : Prop :=
  ∀ s e t, redundantCompareRule s e t →
    (∃ c a b, redundantCompareOk c a b s ∧
      e = some (.ref (redundantCompareStep c a b)) ∧
      t.toRef = Ref.Step.apply s.toRef (redundantCompareStep c a b) ∧
      Ref.ctEqDurAt ctEqFixedDur s.toRef (redundantCompareStep c a b) ∧
      RefGuarantees s.toRef (redundantCompareStep c a b)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem redundantCompare : RedundantCompareAussage := by
  intro s e t hr
  rcases hr with ⟨c, a, b, hs | hs⟩
  · rcases hs with ⟨hok, he, ht⟩
    left
    refine ⟨c, a, b, hok, ?_, ?_, ?_, ?_⟩
    · simpa only [Option.map_some] using he
    · rw [ht]
      exact applyStep_toRef s (redundantCompareStep c a b)
    · simp only [redundantCompareStep, Ref.ctEqDurAt]
    · simp only [redundantCompareStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
        and_self, and_true, BaseSystem.toRef]
      exact ⟨hok.2.1, hok.2.2⟩
  · rcases hs with ⟨_, he, ht⟩
    exact Or.inr ⟨ErrorKind.accessWithoutHandle, he, ht⟩

/-- The premises of the comparison step are jointly satisfiable: one live context and two cells. -/
theorem redundantCompare_erfuellbar :
    ∃ (s : BaseSystem) (c a b : Nat), redundantCompareOk c a b s := by
  let cell : Ref.Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live }
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := { (Shared.empty (fun c => c)) with
        cells := fun b => if b = 10 ∨ b = 20 then some cell else none } }
  refine ⟨s, 0, 10, 20, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change (if (0 : Nat) = 0 then some c0 else if 0 = 1 then some c0 else none) ≠ none
    rw [if_pos rfl]
    exact Option.some_ne_none c0
  · exact ⟨cell, rfl, rfl⟩
  · exact ⟨cell, rfl, rfl⟩

end Gabbro.Core.Base.Impl.Group
